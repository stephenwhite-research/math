import Erdos1033.HalfDensityMaximizerBridge
import Erdos1033.MasterProfileToContradiction
import Erdos1033.StepKKTToMasterSelectedBridge
import Erdos1033.ExtremalPriceCeilingAndBottomLaws

/-! Weighted finite bottom-class averaging and cut variations.
The cap tests on an enlarged carrier include tight triangles which were not
occupied before openings. Occupied marks and enlarged-carrier marks are distinct. -/

set_option autoImplicit false
set_option Elab.async false

noncomputable section
namespace Erdos1033.HalfSupportToNonLeaf4VariationalBridge
open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT
open StepGraphonMaximizationToKKT UnconditionalAdmissibleKKT
open SimplexMassMaximizerRowCost HalfDensityMaximizerBridge
open StepKKTToMasterSelectedBridge

local notation "R" => Real1033
variable {n : Nat}

private theorem sum_const_mean (μ : Mass n) (a : R) :
    mean μ (fun _ => a) = a * fsum μ := by
  unfold mean; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

private theorem swap_mean {k : Nat} (μ : Mass n) (ν : Mass k) (f : Fin n → Fin k → R) :
    mean μ (fun i => mean ν (f i)) = mean ν (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr (fun i => (fsum_scale (μ i) (fun j => ν j * f i j)).symm), fsum_swap]
  apply fsum_congr; intro j; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

private theorem lin_mean (μ : Mass n) (a b : R) (f g : Mass n) :
    mean μ (fun i => a*f i + b*g i) = a*mean μ f + b*mean μ g := by
  unfold mean
  rw [fsum_congr (g := fun i => a*(μ i*f i)+b*(μ i*g i)) (fun _ => by grind only),
    fsum_add, fsum_scale, fsum_scale]

private theorem weighted_le {μ f g : Mass n} (nn : ∀ i, 0 ≤ μ i)
    (le : ∀ i, f i ≤ g i) : mean μ f ≤ mean μ g :=
  fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (le i) (nn i)

private theorem sum_one_mean {μ : Mass n} (one : fsum μ=1) (a : R) :
    mean μ (fun _ => a)=a := by rw [sum_const_mean,one,Semiring.mul_one]

/-- Average the coordinates in `L` in their original mass proportions; fix every other coordinate. -/
def restrictedMass (μ : Mass n) (L : Fin n → Prop) : Mass n := fun i =>
  if L i then μ i else 0

def classAverage (μ : Mass n) (L : Fin n → Prop) (f : Mass n) : R :=
  mean (restrictedMass μ L) f / fsum (restrictedMass μ L)

def averageOn (μ : Mass n) (L : Fin n → Prop) (f : Mass n) : Mass n := fun i =>
  if L i then classAverage μ L f else f i

private theorem class_mass_pos {μ : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (ne : ∃ i, L i) : 0 < fsum (restrictedMass μ L) := by
  obtain ⟨i,hi⟩ := ne
  apply (fsum_pos_iff (fun j => show 0 ≤ restrictedMass μ L j by
    by_cases h : L j <;> simp only [restrictedMass,h,ite_false,ite_true]
    · exact Std.le_of_lt (hp j)
    · exact Std.le_refl _)).mpr
  exact ⟨i,by simpa only [restrictedMass,hi,ite_true] using hp i⟩

private theorem avg_mul {μ : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (ne : ∃ i, L i) (f : Mass n) :
    classAverage μ L f * fsum (restrictedMass μ L) = mean (restrictedMass μ L) f :=
  Field.div_mul_cancel (Ne.symm (Std.ne_of_lt (class_mass_pos hp ne)))

private theorem avg_const_on {μ : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (ne : ∃ i, L i) {f : Mass n} {a : R} (h : ∀ i, L i → f i=a) : classAverage μ L f=a := by
  have e : mean (restrictedMass μ L) f = mean (restrictedMass μ L) (fun _ => a) := by
    apply fsum_congr; intro i; by_cases hi : L i
    · rw [h i hi]
    · simp only [restrictedMass,hi,ite_false,Semiring.zero_mul]
  unfold classAverage; rw [e,sum_const_mean,Field.div_eq_mul_inv,Semiring.mul_assoc,
    Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt (class_mass_pos hp ne))),Semiring.mul_one]

private theorem avg_mono_on {μ f g : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (ne : ∃ i, L i) (h : ∀ i, L i → f i ≤ g i) : classAverage μ L f ≤ classAverage μ L g := by
  have p := Field.IsOrdered.inv_pos_iff.mpr (class_mass_pos hp ne)
  unfold classAverage; rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  apply OrderedRing.mul_le_mul_of_nonneg_right _ (Std.le_of_lt p)
  apply fsum_mono; intro i; by_cases hi : L i
  · simp only [restrictedMass,hi,ite_true]
    exact OrderedRing.mul_le_mul_of_nonneg_left (h i hi) (Std.le_of_lt (hp i))
  · simp only [restrictedMass,hi,ite_false,Semiring.zero_mul]; exact Std.le_refl _

private theorem avg_strict {μ f g : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (h : ∀ i, L i → f i ≤ g i) {j : Fin n} (lj : L j) (lt : f j < g j) :
    classAverage μ L f < classAverage μ L g := by
  have nn i : 0 ≤ restrictedMass μ L i*(g i-f i) := by
    by_cases hi : L i
    · simp only [restrictedMass,hi,ite_true]
      exact OrderedRing.mul_nonneg (Std.le_of_lt (hp i)) (by have := h i hi; grind only)
    · simp only [restrictedMass,hi,ite_false,Semiring.zero_mul]; exact Std.le_refl _
  have pos := (fsum_pos_iff nn).mpr ⟨j,by
    simp only [restrictedMass,lj,ite_true]
    exact OrderedRing.mul_pos (hp j) (by grind only)⟩
  have e : fsum (fun i => restrictedMass μ L i*(g i-f i)) =
      mean (restrictedMass μ L) g - mean (restrictedMass μ L) f := by
    unfold mean; rw [← fsum_sub]; exact fsum_congr fun _ => by grind only
  rw [e] at pos; unfold classAverage; rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  exact OrderedRing.mul_lt_mul_of_pos_right (by grind only)
    (Field.IsOrdered.inv_pos_iff.mpr (class_mass_pos hp ⟨j,lj⟩))

private theorem combine (μ : Mass n) (L : Fin n → Prop) (f : Mass n) :
    mean μ f = mean (restrictedMass μ L) f + mean (restrictedMass μ (fun j => ¬L j)) f := by
  unfold mean; rw [← fsum_add]; apply fsum_congr; intro i; by_cases h : L i <;>
    simp only [restrictedMass,h,not_true_eq_false,not_false_eq_true,ite_true,ite_false,
      Semiring.zero_mul,AddCommMonoid.zero_add,AddCommMonoid.add_zero]

theorem mean_averageOn {μ : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (ne : ∃ i, L i) (f : Mass n) : mean μ (averageOn μ L f) = mean μ f := by
  rw [combine μ L (averageOn μ L f),combine μ L f]
  congr 1
  · rw [← avg_mul hp ne f,← sum_const_mean]; apply fsum_congr; intro i; by_cases h : L i <;>
      simp only [averageOn,restrictedMass,h,ite_true,ite_false,Semiring.zero_mul]
  · apply fsum_congr; intro i; by_cases h : L i <;>
      simp only [averageOn,restrictedMass,h,not_true_eq_false,ite_true,ite_false,Semiring.zero_mul]

private theorem avg_through_mean (μ ν : Mass n) (L : Fin n → Prop) (f : Fin n → Mass n) :
    classAverage μ L (fun i => mean ν (f i)) =
      mean ν (fun j => classAverage μ L (fun i => f i j)) := by
  unfold classAverage
  rw [swap_mean,Field.div_eq_mul_inv]
  unfold mean
  rw [← CommSemiring.mul_comm (fsum (restrictedMass μ L))⁻¹,← fsum_scale]
  exact fsum_congr fun _ => by dsimp only; rw [Field.div_eq_mul_inv]; grind only

private theorem average_through_mean (μ ν : Mass n) (L : Fin n → Prop) (f : Fin n → Mass n)
    (i : Fin n) : averageOn μ L (fun a => mean ν (f a)) i =
      mean ν (fun j => averageOn μ L (fun a => f a j) i) := by
  by_cases h : L i <;> simp only [averageOn,h,ite_true,ite_false]
  exact avg_through_mean μ ν L f

/-- Average in both endpoints, including the bottom square. -/
def twinKernel (μ : Mass n) (L : Fin n → Prop) (W : Kernel n R) : Kernel n R := fun i j =>
  averageOn μ L (fun a => averageOn μ L (W a) j) i

theorem twinKernel_symm {μ : Mass n} {L : Fin n → Prop} {W : Kernel n R}
    (h : Symmetric W) : Symmetric (twinKernel μ L W) := by
  intro i j
  by_cases li : L i <;> by_cases lj : L j <;>
    simp only [twinKernel,averageOn,li,lj,ite_true,ite_false]
  · exact congrArg (classAverage μ L) (funext fun a => h a j)
  · exact congrArg (classAverage μ L) (funext fun b => h i b)
  · exact h i j

theorem twinKernel_row {μ : Mass n} {L : Fin n → Prop} {W : Kernel n R}
    {i j : Fin n} (hi : L i) (hj : L j) : twinKernel μ L W i=twinKernel μ L W j := by
  funext k; simp only [twinKernel,averageOn,hi,hj,ite_true]

theorem twinKernel_degree {μ : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (ne : ∃ i, L i) (W : Kernel n R) {m : R} (h : ∀ i, L i → degree μ W i=m) :
    degree μ (twinKernel μ L W) = degree μ W := by
  funext i
  change mean μ (fun j => averageOn μ L (fun a => averageOn μ L (W a) j) i)=_
  rw [← average_through_mean,show (fun a => mean μ (averageOn μ L (W a)))=degree μ W from
    funext fun a => mean_averageOn hp ne (W a)]
  by_cases hi : L i
  · simp only [averageOn,hi,ite_true,avg_const_on hp ne h,h i hi]
  · simp only [averageOn,hi,ite_false]

private theorem average_bounds {μ f : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (ne : ∃ i, L i) (h : ∀ i, 0≤f i ∧ f i≤1) (i : Fin n) :
    0 ≤ averageOn μ L f i ∧ averageOn μ L f i ≤ 1 := by
  by_cases hi : L i
  · simp only [averageOn,hi,ite_true]
    have a := avg_mono_on hp ne (f := fun _ => 0) (g := f) fun j _ => (h j).1
    have b := avg_mono_on hp ne (f := f) (g := fun _ => 1) fun j _ => (h j).2
    rw [avg_const_on hp ne (fun _ _ => rfl)] at a b
    exact ⟨a,b⟩
  · simpa only [averageOn,hi,ite_false] using h i

theorem twinKernel_box {μ : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (ne : ∃ i, L i) {W : Kernel n R} (box : Box W) : Box (twinKernel μ L W) := fun i j =>
  average_bounds hp ne (fun a => average_bounds hp ne (box a) j) i

private theorem average_pos {μ f : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (nn : ∀ i, 0≤f i) {j : Fin n} (pos : 0<f j) : 0<averageOn μ L f j := by
  by_cases h : L j
  · have z := avg_strict hp (f := fun _ => 0) (g := f) (fun i _ => nn i) h pos
    rw [avg_const_on hp ⟨j,h⟩ (fun _ _ => rfl)] at z
    simpa only [averageOn,h,ite_true] using z
  · simpa only [averageOn,h,ite_false] using pos

private theorem average_lt_one {μ f : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (ub : ∀ i, f i≤1) {j : Fin n} (lt : f j<1) : averageOn μ L f j<1 := by
  by_cases h : L j
  · have z := avg_strict hp (f := f) (g := fun _ => 1) (fun i _ => ub i) h lt
    rw [avg_const_on hp ⟨j,h⟩ (fun _ _ => rfl)] at z
    simpa only [averageOn,h,ite_true] using z
  · simpa only [averageOn,h,ite_false] using lt

theorem twinKernel_positive {μ : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (ne : ∃ i, L i) {W : Kernel n R} (box : Box W) {i j : Fin n} (p : 0<W i j) :
    0<twinKernel μ L W i j :=
  average_pos hp (fun a => (average_bounds hp ne (box a) j).1)
    (average_pos hp (fun k => (box i k).1) p)

theorem twinKernel_nonfull {μ : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (ne : ∃ i, L i) {W : Kernel n R} (box : Box W) {i j : Fin n} (p : W i j<1) :
    twinKernel μ L W i j<1 :=
  average_lt_one hp (fun a => (average_bounds hp ne (box a) j).2)
    (average_lt_one hp (fun k => (box i k).2) p)

theorem twinKernel_off {μ : Mass n} {L : Fin n → Prop} {W : Kernel n R}
    {i j : Fin n} (hi : ¬L i) (hj : ¬L j) : twinKernel μ L W i j=W i j := by
  simp only [twinKernel,averageOn,hi,hj,ite_false]

/-- On a probability space, two rows whose degrees sum to more than one
have a common positive neighbor. This argument also covers repeated vertices. -/
theorem edge_sum_cap {μ : Mass n} (hp : ∀ i, 0<μ i) (one : fsum μ=1)
    {W : Kernel n R} {β m : R} (f : FeasibleStep n μ β W)
    (lower : ∀ i, m≤degree μ W i) (room : m+1≤β) {i j : Fin n} (edge : 0<W i j) :
    degree μ W i + degree μ W j ≤ β-m := by
  by_cases common : ∃ k, 0<W i k ∧ 0<W j k
  · obtain ⟨k,ik,jk⟩ := common
    have cap := f.2.2 (i,j,k) ⟨edge,jk,by rw [f.1 k i]; exact ik⟩
    have := lower k; unfold slots at cap; grind only
  · have pt k : 1*W i k+1*W j k ≤ 1 := by
      by_cases p : 0<W i k
      · have z := Std.not_lt.mp (fun h => common ⟨k,p,h⟩)
        have := (f.2.1 i k).2; grind only
      · have z := Std.not_lt.mp p; have := (f.2.1 j k).2; grind only
    have z := weighted_le (fun a => Std.le_of_lt (hp a)) pt
    rw [lin_mean,sum_one_mean one] at z; unfold degree; grind only

theorem twinKernel_jointMax {μ : Mass n} (hp : ∀ i, 0<μ i) {W : Kernel n R} {β m D : R}
    (best : JointMax β (μ,W)) (lo : ∀ i, m≤degree μ W i) (hi : ∀ i, degree μ W i≤D)
    (ne : ∃ i, degree μ W i=m) (room : m+1≤β) (two : 2*m+D≤β) :
    let L := fun i => degree μ W i=m
    let V := twinKernel μ L W
    JointMax β (μ,V) ∧ degree μ V=degree μ W ∧ density μ V=density μ W := by
  let L := fun i => degree μ W i=m
  let V := twinKernel μ L W
  have d : degree μ V=degree μ W := twinKernel_degree hp ne W (fun _ h => h)
  have ρ : density μ V=density μ W := congrArg (mean μ) d
  have cap : Capped μ V β := by
    rintro ⟨i,j,k⟩ ⟨ij,jk,ki⟩
    change 0<V i j at ij; change 0<V j k at jk; change 0<V k i at ki
    change degree μ V i+degree μ V j+degree μ V k≤β
    rw [d]
    have off {x y : Fin n} (nx : ¬L x) (ny : ¬L y) (xy : 0<V x y) : 0<W x y :=
      (twinKernel_off (μ:=μ) (W:=W) nx ny) ▸ xy
    have pair {x y : Fin n} (nx : ¬L x) (ny : ¬L y) (xy : 0<V x y) :
        degree μ W x+degree μ W y≤β-m :=
      edge_sum_cap hp best.1.1.2 best.1.2 lo room (off nx ny xy)
    by_cases li : L i <;> by_cases lj : L j <;> by_cases lk : L k
    all_goals first
      | exact best.1.2.2.2 (i,j,k) ⟨off li lj ij,off lj lk jk,off lk li ki⟩
      | (have e := pair lj lk jk; change degree μ W i=m at li; grind only)
      | (have e := pair lk li ki; change degree μ W j=m at lj; grind only)
      | (have e := pair li lj ij; change degree μ W k=m at lk; grind only)
      | (have a := hi i; have b := hi j; have c := hi k; dsimp only [L] at *; grind only)
  exact ⟨⟨⟨best.1.1,twinKernel_symm best.1.2.1,twinKernel_box hp ne best.1.2.2.1,cap⟩,
    fun Z hZ => Std.le_trans (best.2 Z hZ) (Std.le_of_eq ρ.symm)⟩,d,ρ⟩

def cutPairs (d : Mass n) (m D : R) (k : Fin n → Bool) : Mask n := fun i j =>
  d i+d j ≤ m+D ∨ k i ≠ k j

def cutZeros (W : Kernel n R) (d : Mass n) (m D : R) (k : Fin n → Bool) : Mask n :=
  fun i j => W i j=0 ∧ cutPairs d m D k i j

private theorem all_cut_pairs {μ : Mass n} {W : Kernel n R} {m D : R} {k : Fin n → Bool}
    (hi : ∀ i, degree μ W i≤D)
    (cut : ∀ i j, 0<W i j → m+D<degree μ W i+degree μ W j → k i≠k j)
    (i j : Fin n) (p : 0<twinKernel μ (fun a => degree μ W a=m) W i j) :
    cutPairs (degree μ W) m D k i j := by
  by_cases li : degree μ W i=m
  · exact .inl (by have := hi j; grind only)
  by_cases lj : degree μ W j=m
  · exact .inl (by have := hi i; grind only)
  by_cases s : degree μ W i+degree μ W j≤m+D
  · exact .inl s
  · exact .inr (cut i j (by rwa [twinKernel_off li lj] at p) (Std.not_le.mp s))

/-- Every global cut survives averaging on the bottom degree level. The two
capacities only use degrees and the original masses, not edge entries. -/
theorem twinKernel_cut_preserved (hn : 0<n) {μ : Mass n} (hp : ∀ i, 0<μ i) (one : fsum μ=1)
    (W : Kernel n R) (β : R) (w u : List (R × Triple n))
    (k : (faceBotProfile hn μ one W β w).Cut) :
    let x := faceBotProfile hn μ one W β w
    let V := twinKernel μ (fun i => degree μ W i=x.m) W
    let y := faceBotProfile hn μ one V β u
    (x.globalCut k → y.globalCut k) ∧ y.capacity₀ k=x.capacity₀ k ∧ y.capacity₁ k=x.capacity₁ k := by
  let m := minDeg hn μ W
  let D := maxDeg hn μ W
  let V := twinKernel μ (fun i => degree μ W i=m) W
  have d : degree μ V=degree μ W := twinKernel_degree (L:=fun i => degree μ W i=m) (m:=m)
    hp ⟨botAnchor hn μ W,rfl⟩ W (fun _ h => h)
  have low : minDeg hn μ V=m := congrArg (fun f : Mass n => f (argMinAux n hn f)) d
  have high : maxDeg hn μ V=D := congrArg (fun f : Mass n => f (argMaxAux hn f)) d
  constructor
  · intro cut i j h
    change 0<V i j ∧ minDeg hn μ V+maxDeg hn μ V<degree μ V i+degree μ V j at h
    rw [low,high,d] at h
    rcases all_cut_pairs (fun a => le_argMax hn (degree μ W) a)
      (fun a b edge s => cut a b ⟨edge,s⟩) i j h.1 with le | dif
    · exact (Std.not_le_of_gt h.2 le).elim
    · exact dif
  · have eq (b : Bool) : mean μ (fun i => if minDeg hn μ V<degree μ V i ∧ k.val i=b then 0 else 1)=
        mean μ (fun i => if m<degree μ W i ∧ k.val i=b then 0 else 1) := by rw [low,d]
    exact ⟨eq true,eq false⟩

/-- Collapse a class onto a single representative after averaging. The positive
support is then allowed to change; the original bare support was never relabelled in place. -/
def collapseMap (L : Fin n → Prop) (b : Fin n) (i : Fin n) : Fin n := if L i then b else i

def pushMass {r : Nat} (μ : Mass n) (p : Fin n → Fin r) : Mass r := fun j =>
  fsum fun i => if p i=j then μ i else 0

theorem pushMass_mean {r : Nat} (μ : Mass n) (p : Fin n → Fin r) (f : Mass r) :
    mean (pushMass μ p) f = mean μ (fun i => f (p i)) := by
  unfold mean pushMass
  calc
    _ = fsum (fun j => fsum fun i => if p i=j then μ i * f (p i) else 0) := by
      apply fsum_congr; intro j; rw [CommSemiring.mul_comm,← fsum_scale]; apply fsum_congr; intro i
      by_cases e : p i=j <;> simp only [e,ite_true,ite_false,Semiring.mul_zero] <;> grind only
    _ = _ := by rw [fsum_swap]; exact fsum_congr fun i => fsum_indicator (p i) _

private theorem collapse_col {μ : Mass n} {W : Kernel n R} {L : Fin n → Prop}
    (sym : Symmetric W) {b : Fin n} (lb : L b) (i j : Fin n) :
    twinKernel μ L W i (collapseMap L b j)=twinKernel μ L W i j := by
  by_cases lj : L j
  · simp only [collapseMap,lj,ite_true]
    rw [twinKernel_symm sym i b,twinKernel_symm sym i j,twinKernel_row lb lj]
  · simp only [collapseMap,lj,ite_false]

private theorem collapse_pos_mem {μ : Mass n} {L : Fin n → Prop} {b i : Fin n}
    (pos : 0<pushMass μ (collapseMap L b) i) (li : L i) : i=b := by
  apply byContradiction; intro dif
  have never j : collapseMap L b j≠i := by
    by_cases lj : L j
    · simpa only [collapseMap,lj,ite_true] using Ne.symm dif
    · simp only [collapseMap,lj,ite_false]; intro e; exact lj (e ▸ li)
  simp only [pushMass,never,ite_false,fsum_const,Semiring.mul_zero] at pos
  exact Std.lt_irrefl pos

def BottomTwins (hn : 0<n) (μ : Mass n) (W : Kernel n R) (w : List (R × Triple n)) : Prop :=
  ∀ i, degree μ W i=minDeg hn μ W →
    W i=W (botAnchor hn μ W) ∧ price μ w i=price μ w (botAnchor hn μ W)

structure MomentRows (μ : Mass n) (W : Kernel n R) (β s : R) (p : Mass n) : Prop where
  total : mean μ p=3*s
  paid : mean μ (fun i => p i*degree μ W i)=β*s
  rows : ∀ i, rowCost μ W p i=density μ W-β*s

private theorem cross_test (μ p v : Mass n) (W : Kernel n R) (sym : Symmetric W) :
    mean μ (fun i => p i*mean μ (fun j => W i j*v j)) =
      mean μ (fun j => v j*mean μ (fun i => W j i*p i)) := by
  have e (i) : p i*mean μ (fun j => W i j*v j)=mean μ (fun j => p i*(W i j*v j)) := by
    unfold mean; rw [←fsum_scale]; exact fsum_congr fun _ => by grind only
  rw [funext e,swap_mean]
  apply fsum_congr; intro j; apply congrArg (μ j*·)
  dsimp only; unfold mean; rw [←fsum_scale]; apply fsum_congr; intro i
  dsimp only; rw [sym i j]; grind only

private theorem kernel_price (μ p : Mass n) (W : Kernel n R) (i : Fin n) :
    mean μ (fun j => W i j*p j)=degree μ W i-rowCost μ W p i := by
  unfold degree rowCost mean; rw [←fsum_sub]; exact fsum_congr fun _ => by grind only

/-- Symmetry compares two different multipliers on one kernel; it does not
equate their pointwise prices or transport their marked triples. -/
theorem marked_mass_unique {μ p v : Mass n} {W : Kernel n R} {β s t : R}
    (sym : Symmetric W) (ne : β≠3*density μ W)
    (a : MomentRows μ W β s p) (b : MomentRows μ W β t v) : s=t := by
  have eval {p v : Mass n} {s t : R} (a : MomentRows μ W β s p) (b : MomentRows μ W β t v) :
      mean μ (fun i => p i*mean μ (fun j => W i j*v j))=β*s-(density μ W-β*t)*(3*s) := by
    have pt i : p i*mean μ (fun j => W i j*v j)=1*(p i*degree μ W i)+(-(density μ W-β*t))*p i := by
      rw [kernel_price,b.rows]; grind only
    rw [funext pt,lin_mean,a.paid,a.total]; grind only
  have c := cross_test μ p v W sym
  rw [eval a b,eval b a] at c
  have e : (β-3*density μ W)*(s-t)=0 := by grind only
  have inv := Field.inv_mul_cancel (a := β-3*density μ W) (by intro eq; apply ne; grind only)
  have z := congrArg (fun u : R => (β-3*density μ W)⁻¹*u) e
  change (β-3*density μ W)⁻¹*((β-3*density μ W)*(s-t))=_ at z
  rw [←Semiring.mul_assoc,inv] at z; grind only

theorem twinKernel_pull_rows {μ p : Mass n} (hp : ∀ i, 0<μ i) {W : Kernel n R}
    (box : Box W) {L : Fin n → Prop} (ne : ∃ i, L i) {m q : R}
    (d : ∀ i, L i → degree μ W i=m) (const : ∀ i, L i → p i=q)
    (frac : ∀ i j, 0<twinKernel μ L W i j → twinKernel μ L W i j<1 → p i+p j=1) :
    rowCost μ (twinKernel μ L W) p=rowCost μ W p := by
  let V := twinKernel μ L W
  have deg : degree μ V=degree μ W := twinKernel_degree hp ne W d
  funext i
  let a := if L i then p i else 1-q
  have pt j : V i j*(1-p j)-W i j*(1-p j)=a*V i j+(-a)*W i j := by
    by_cases same : V i j=W i j
    · rw [same]; grind only
    have vbox := twinKernel_box hp ne box i j
    change 0≤V i j ∧ V i j≤1 at vbox
    have vf : 0<V i j ∧ V i j<1 := by
      constructor
      · apply Std.lt_of_le_of_ne vbox.1; intro z
        have np : ¬0<W i j := fun pos => (Std.ne_of_lt (twinKernel_positive hp ne box pos)) z
        have w0 := (box i j).1; apply same; grind only
      · apply Std.lt_of_le_of_ne vbox.2; intro z
        have nf : ¬W i j<1 := fun lt => (Std.ne_of_lt (twinKernel_nonfull hp ne box lt)) z
        have w1 := (box i j).2; apply same; grind only
    by_cases li : L i
    · have eq := frac i j vf.1 vf.2
      simp only [a,li,ite_true]; grind only
    · have lj : L j := by apply byContradiction; intro nj; exact same (twinKernel_off li nj)
      simp only [a,li,ite_false,const j lj]; grind only
  have diff : rowCost μ V p i-rowCost μ W p i=mean μ (fun j => a*V i j+(-a)*W i j) := by
    unfold rowCost mean; rw [←fsum_sub]
    exact fsum_congr fun j => by have h := congrArg (μ j*·) (pt j); grind only
  rw [lin_mean] at diff
  have eq : mean μ (V i)=mean μ (W i) := congrFun deg i
  rw [eq] at diff; change rowCost μ V p i=rowCost μ W p i; grind only

/-- Keep a specific support embedding and its specific multiplier, instead
of choosing them again when a downstream statement mentions their profile. -/
structure SupportData {N : Nat} (β B : R) (Y : Step N) where
  size : Nat
  e : Fin size → Fin N
  inj : ∀ a b, e a=e b → a=b
  onto : ∀ i, 0<Y.1 i ↔ ∃ k, e k=i
  best : JointMax β (fun k => Y.1 (e k),fun k l => Y.2 (e k) (e l))
  w : List (R × Triple size)
  pos : ∀ k, 0<Y.1 (e k)
  half : density (fun k => Y.1 (e k)) (fun k l => Y.2 (e k) (e l))=1/2
  low : ∃ k, degree (fun k => Y.1 (e k)) (fun k l => Y.2 (e k) (e l)) k≤β/3
  face : let μ := fun k => Y.1 (e k)
         let W := fun k l => Y.2 (e k) (e l)
         FaceKKT μ best.1.1.2 W β (AdmissibleZero μ W β) w
  rows : ∀ k, let μ := fun k => Y.1 (e k)
              let W := fun k l => Y.2 (e k) (e l)
              rowCost μ W (price μ w) k=1/2-β*totalMarkedMass w
  charge : 0<(1/2-B/3)/B ∧ (1/2-B/3)/B≤totalMarkedMass w ∧ totalMarkedMass w≤1/6

namespace SupportData
variable {N : Nat} {β B : R} {Y : Step N}
abbrev mass (s : SupportData β B Y) : Mass s.size := fun i => Y.1 (s.e i)
abbrev kernel (s : SupportData β B Y) : Kernel s.size R := fun i j => Y.2 (s.e i) (s.e j)
theorem hn (s : SupportData β B Y) : 0<s.size := pos_of_fsum_one s.best.1.1.2
abbrev profile (s : SupportData β B Y) := faceBotProfile s.hn s.mass s.best.1.1.2 s.kernel β s.w

theorem equivalence : HalfSupport β B Y ↔ Nonempty (SupportData β B Y) := by
  constructor
  · rintro ⟨n,e,inj,sur,b,w,hp,d,l,f,r,c⟩; exact ⟨⟨n,e,inj,sur,b,w,hp,d,l,f,r,c⟩⟩
  · rintro ⟨s⟩; exact ⟨s.size,s.e,s.inj,s.onto,s.best,s.w,s.pos,s.half,s.low,s.face,s.rows,s.charge⟩

theorem moments (s : SupportData β B Y) :
    MomentRows s.mass s.kernel β (totalMarkedMass s.w) (price s.mass s.w) :=
  ⟨s.face.balance,s.face.paid,fun i => by rw [s.half]; exact s.rows i⟩
end SupportData

namespace WeakVariation
open Real1033Compactness

/-- Opening these zeros may create new tight triangles, but never a triangle above the cap. -/
structure Carrier (μ : Mass n) (W : Kernel n R) (β : R) (A : Mask n) : Prop where
  symm : Mirrored A
  zeros : ∀ i j, A i j → W i j=0
  cap : ∀ t, TriangleOn (Allowed W A) t → slots t (degree μ W) ≤ β

def TightOn (μ : Mass n) (W : Kernel n R) (β : R) (A : Mask n) (t : Triple n) : Prop :=
  TriangleOn (Allowed W A) t ∧ slots t (degree μ W)=β

private theorem mulLimit {f g : Nat → R} {a b : R} (hf : Tendsto f a) (hg : Tendsto g b) :
    Tendsto (fun m => f m*g m) (a*b) := by
  have small : Tendsto (fun m => (f m-a)*(g m-b)) 0 := by
    intro ε he
    obtain ⟨N,hN⟩ := hf 1 OrderedRing.zero_lt_one
    obtain ⟨M,hM⟩ := hg ε he
    refine ⟨N+M,fun m hm => ?_⟩
    have h := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt (hN m (by omega)))
      (absR_nonneg (g m-b))
    rw [show (f m-a)*(g m-b)-0=(f m-a)*(g m-b) by grind only,absR_mul]
    rw [Semiring.one_mul] at h
    exact Std.lt_of_le_of_lt h (hM m (by omega))
  have cv := tendsto_add (tendsto_add small (tendsto_const_mul b hf)) (tendsto_const_mul a hg)
  have cv' := tendsto_sub cv (tendsto_const (a*b))
  have eqn : (0+b*a+a*b)-(a*b) = a*b := by grind only
  rw [eqn] at cv'
  exact tendsto_congr (fun _ => by grind only) cv'

private theorem mean_const (μ : Mass n) (one : fsum μ=1) (b : R) : mean μ (fun _ => b)=b := by
  unfold mean
  rw [fsum_congr (g := fun i => b*μ i) (fun _ => by grind only),fsum_scale,one,Semiring.mul_one]

private theorem mean_bounds {μ : Mass n} (s : Simplex μ) {f : Mass n}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ mean μ f ∧ mean μ f ≤ 1 := by
  refine ⟨fsum_nonneg (fun i => OrderedRing.mul_nonneg (s.1 i) (hf i).1),?_⟩
  rw [← s.2]
  exact fsum_mono fun i => by simpa only [Semiring.mul_one] using
    OrderedRing.mul_le_mul_of_nonneg_left (hf i).2 (s.1 i)

private theorem density_bounds {X : Step n} {β : R} (h : FeasibleSimplexStep n β X) :
    0 ≤ density X.1 X.2 ∧ density X.1 X.2 ≤ 1 :=
  mean_bounds h.1 fun i => mean_bounds h.1 (h.2.2.1 i)

private theorem linR (μ f g : Mass n) (a b : R) :
    mean μ (fun i => a*f i+b*g i) = a*mean μ f+b*mean μ g := by
  unfold mean
  rw [fsum_congr (g := fun i => a*(μ i*f i)+b*(μ i*g i)) (fun _ => by grind only),
    fsum_add,fsum_scale,fsum_scale]

private theorem linL (u v f : Mass n) (a b : R) :
    mean (fun i => a*u i+b*v i) f = a*mean u f+b*mean v f := by
  unfold mean
  rw [fsum_congr (g := fun i => a*(u i*f i)+b*(v i*f i)) (fun _ => by grind only),
    fsum_add,fsum_scale,fsum_scale]

private theorem affineR (μ f g : Mass n) (t : R) :
    mean μ (fun i => f i+t*g i) = mean μ f+t*mean μ g := by
  simpa only [Semiring.one_mul] using linR μ f g 1 t

private def tiny (k : Nat) : R := ((k+1 : Nat) : R)⁻¹
private theorem tiny_pos (k : Nat) : 0 < tiny k :=
  Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.pos_natCast_of_pos _ (Nat.zero_lt_succ k))
private theorem tiny_lim : Tendsto tiny 0 := by
  intro ε he
  obtain ⟨N,hN⟩ := archimedean ε⁻¹
  refine ⟨N,fun k hk => absR_lt_iff.mpr ⟨by have := tiny_pos k; grind only,?_⟩⟩
  have lt : (N:R) < ((k+1:Nat):R) :=
    Real1033.rat_lt.mpr (Rat.natCast_lt_natCast.mpr (Nat.lt_succ_of_le hk))
  have dn : (0:R) < ((k+1:Nat):R) := OrderedRing.pos_natCast_of_pos _ (Nat.zero_lt_succ k)
  have inv := Field.inv_mul_cancel (a := ((k+1:Nat):R)) (Ne.symm (Std.ne_of_lt dn))
  have can := Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt he))
  have gap := OrderedRing.mul_lt_mul_of_pos_left (Std.lt_trans hN lt) he
  apply Std.not_le.mp; intro bad
  have := OrderedRing.mul_le_mul_of_nonneg_right bad (Std.le_of_lt dn)
  unfold tiny at this; grind only

private def Tail (P : Nat → Prop) := ∃ N, ∀ k ≥ N, P k
private theorem tAll {P : Nat → Prop} (h : ∀ k, P k) : Tail P := ⟨0,fun k _ => h k⟩
private theorem tBoth {P Q : Nat → Prop} (a : Tail P) (b : Tail Q) : Tail (fun k => P k ∧ Q k) := by
  obtain ⟨N,h⟩ := a; obtain ⟨M,g⟩ := b
  exact ⟨N+M,fun k hk => ⟨h k (by omega),g k (by omega)⟩⟩
private theorem tMap {P Q : Nat → Prop} (h : Tail P) (f : ∀ k, P k → Q k) : Tail Q := by
  obtain ⟨N,hN⟩ := h; exact ⟨N,fun k hk => f k (hN k hk)⟩
private theorem tFin {m : Nat} {P : Nat → Fin m → Prop} (h : ∀ i, Tail (fun k => P k i)) :
    Tail (fun k => ∀ i, P k i) := by
  have aux (l : List (Fin m)) : Tail (fun k => ∀ i ∈ l, P k i) := by
    induction l with
    | nil => exact tAll (by simp)
    | cons i l ih => exact tMap (tBoth (h i) ih) fun _ hh j hj =>
        (List.mem_cons.mp hj).elim (fun e => e ▸ hh.1) (hh.2 j)
  exact tMap (aux (List.finRange m)) fun _ hh i => hh i (List.mem_finRange _)
private theorem ltTail {u : Nat → R} {a b : R} (cv : Tendsto u a) (lt : a<b) :
    Tail (fun k => u k<b) := by
  obtain ⟨N,hN⟩ := cv (b-a) (by grind only)
  exact ⟨N,fun k hk => by have := (absR_lt_iff.mp (hN k hk)).2; grind only⟩
private theorem posTail {u : Nat → R} {a : R} (cv : Tendsto u a) (p : 0<a) :
    Tail (fun k => 0<u k) := by
  obtain ⟨N,hN⟩ := cv a p
  exact ⟨N,fun k hk => by have := (absR_lt_iff.mp (hN k hk)).1; grind only⟩
private theorem affLim (a b : R) : Tendsto (fun k => a+tiny k*b) a := by
  have h := tendsto_add (tendsto_const a) (mulLimit tiny_lim (tendsto_const b))
  simpa only [Semiring.zero_mul,AddCommMonoid.add_zero] using h

private theorem faceLower {W H : Kernel n R} {A : Mask n}
    (b : BoxDirection W A H) (i j : Fin n) (z : W i j=0) :
    0 ≤ H i j := by
  by_cases a : A i j
  · exact b.lower i j a
  · rw [b.frozen i j (fun e => e.elim (fun p => by rw [z] at p; exact Std.lt_irrefl p) a)]
    exact Std.le_refl _

private theorem slotsRay (μ v : Mass n) (W H : Kernel n R) (t : R) (q : Triple n) :
    slots q (degree (massRay μ v t) (perturb W H t)) =
    slots q (degree μ W)+t*(slots q (degSlope μ v W H)+t*slots q (degree v H)) := by
  simp only [slots,degree_ray]; grind only

private theorem strict_stationarity {μ v : Mass n} {W H : Kernel n R} {β : R} {A : Mask n}
    (best : JointMax β (μ,W)) (zero : fsum v=0) (fixed : ∀ i, μ i=0 → v i=0)
    (s : Carrier μ W β A) (b : BoxDirection W A H)
    (strict : ∀ t, TightOn μ W β A t → slots t (degSlope μ v W H)<0) : rhoSlope μ v W H ≤ 0 := by
  let X := fun k : Nat => (massRay μ v (tiny k),perturb W H (tiny k))
  have base := best.1
  have cv : JointLimit X (μ,W) := ⟨fun i => affLim _ _,fun i j => affLim _ _⟩
  have mpos : Tail fun k => ∀ i, 0 ≤ (X k).1 i := by
    apply tFin; intro i
    by_cases p : 0<μ i
    · exact tMap (posTail (cv.1 i) p) fun _ => Std.le_of_lt
    · have h := base.1.1 i
      have z : μ i=0 := by change 0 ≤ μ i at h; grind only
      exact tAll fun k => by change 0 ≤ μ i+tiny k*v i; rw [fixed i z,z]; grind only
  have boxes : Tail fun k => Box (X k).2 := by
    apply tFin; intro i; apply tFin; intro j
    have bd : 0 ≤ W i j ∧ W i j ≤ 1 := base.2.2.1 i j
    apply tBoth
    · by_cases p : 0<W i j
      · exact tMap (posTail (cv.2 i j) p) fun _ => Std.le_of_lt
      · have z : W i j=0 := by grind only
        exact tAll fun k => by
          change 0 ≤ W i j+tiny k*H i j
          have := OrderedRing.mul_nonneg (Std.le_of_lt (tiny_pos k)) (faceLower b i j z); grind only
    · by_cases p : W i j<1
      · exact tMap (ltTail (cv.2 i j) p) fun _ => Std.le_of_lt
      · exact tAll fun k => by
          change W i j+tiny k*H i j ≤ 1
          have := OrderedRing.mul_le_mul_of_nonneg_left (b.upper i j (by grind only))
            (Std.le_of_lt (tiny_pos k)); grind only
  have caps (q : Triple n) : Tail fun k => Occupied (X k).2 q →
      slots q (degree (X k).1 (X k).2) ≤ β := by
    by_cases app : TriangleOn (Allowed W A) q
    · have old := s.cap q app
      by_cases eq : slots q (degree μ W)=β
      · exact tMap (ltTail (affLim (slots q (degSlope μ v W H)) (slots q (degree v H)))
          (strict q ⟨app,eq⟩)) fun k neg _ => by
            change slots q (degree (massRay μ v _) (perturb W H _)) ≤ β
            rw [slotsRay,eq]
            have := OrderedRing.mul_lt_mul_of_pos_left neg (tiny_pos k); grind only
      · have lt := Std.lt_of_le_of_ne old eq
        exact tMap (ltTail (tendsto_add (tendsto_add (degree_limit cv q.1)
          (degree_limit cv q.2.1)) (degree_limit cv q.2.2)) lt) fun _ h _ => Std.le_of_lt h
    · exact tAll fun k occ => by
        have edge i j (p : 0 < (X k).2 i j) : Allowed W A i j := by
          apply byContradiction; intro no
          have np : ¬0<W i j := fun z => no (.inl z)
          change 0<W i j+tiny k*H i j at p
          rw [b.frozen i j no] at p; grind only
        exact (app ⟨edge _ _ occ.1,edge _ _ occ.2.1,edge _ _ occ.2.2⟩).elim
  have ct := tFin (fun i => tFin (fun j => tFin (fun k => caps (i,j,k))))
  obtain ⟨N,hN⟩ := tBoth mpos (tBoth boxes ct)
  have feas (k) (hk : N≤k) : FeasibleSimplexStep n β (X k) := by
    obtain ⟨nn,box,cap⟩ := hN k hk
    refine ⟨⟨nn,?_⟩,fun i j => ?_,box,fun ⟨i,j,k'⟩ => cap i j k'⟩
    · change fsum (fun i => μ i+tiny k*v i)=1
      rw [fsum_add,fsum_scale,zero]; have one : fsum μ=1 := base.1.2; grind only
    · change W i j+tiny k*H i j=W j i+tiny k*H j i
      rw [show W i j=W j i from base.2.1 i j,b.symm i j]
  have lim := (directional_derivatives μ v W H best.1.2.1
    (fun k => Ne.symm (Std.ne_of_lt (tiny_pos k))) tiny_lim).2
  have inc : StrictlyIncreasing (fun k => N+k) := fun _ _ ij => Nat.add_lt_add_left ij N
  apply tendsto_le_const (tendsto_subseq lim inc)
  intro k
  have le := best.2 _ (feas (N+k) (by omega))
  change density (massRay μ v _) (perturb W H _) ≤ density μ W at le
  have nonpos := OrderedRing.mul_le_mul_of_nonneg_right (show density (X (N+k)).1 (X (N+k)).2 -
      density μ W ≤ 0 from by change density (massRay μ v _) (perturb W H _)-_ ≤ 0; grind only)
    (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (tiny_pos (N+k))))
  simpa only [Field.div_eq_mul_inv,Semiring.zero_mul] using nonpos

/-- Weak linearized cap inequalities need not give a feasible straight ray.
Subtracting a small multiple of `W` makes every tight cap strict without
destroying a strictly positive objective slope. -/
theorem stationarity {μ v : Mass n} {W H : Kernel n R} {β : R} {A : Mask n}
    (bp : 0<β) (best : JointMax β (μ,W)) (hp : ∀ i, 0<μ i) (zero : fsum v=0)
    (s : Carrier μ W β A) (b : BoxDirection W A H)
    (caps : ∀ t, TightOn μ W β A t → slots t (degSlope μ v W H) ≤ 0) : rhoSlope μ v W H ≤ 0 := by
  apply Std.not_lt.mp; intro improve
  let a := rhoSlope μ v W H/2
  have ha : 0<a := by dsimp [a]; grind only
  let J := perturb H W (-a)
  have newBox : BoxDirection W A J := by
    refine ⟨fun i j => ?_,fun i j e => ?_,fun i j e => ?_,fun i j no => ?_⟩
    · unfold J perturb; rw [b.symm i j,show W i j=W j i from best.1.2.1 i j]
    · unfold J perturb; rw [s.zeros i j e]; have := b.lower i j e; grind only
    · unfold J perturb; rw [e]; have := b.upper i j e; grind only
    · have np : ¬0<W i j := fun p => no (.inl p)
      have nn : 0≤W i j := (best.1.2.2.1 i j).1
      unfold J perturb; rw [b.frozen i j no,show W i j=0 by grind only]; grind only
  have strict (t) (ht : TightOn μ W β A t) : slots t (degSlope μ v W J)<0 := by
    have d i : degree μ J i = degree μ H i+(-a)*degree μ W i := affineR μ (H i) (W i) (-a)
    have eq : slots t (degSlope μ v W J) = slots t (degSlope μ v W H)-a*slots t (degree μ W) := by
      simp only [slots,degSlope,d]; grind only
    rw [eq,ht.2]; have := OrderedRing.mul_pos ha bp; have := caps t ht; grind only
  have bad := strict_stationarity best zero (fun i e => ((Std.ne_of_lt (hp i)) e.symm).elim) s newBox strict
  have le := (density_bounds best.1).2
  change density μ W≤1 at le
  have loss := OrderedRing.mul_le_mul_of_nonneg_left le (Std.le_of_lt ha)
  have dj : rhoSlope μ v W J = rhoSlope μ v W H-a*density μ W := by
    unfold rhoSlope J; rw [density_perturb]; grind only
  rw [dj] at bad; dsimp only [a] at loss bad; grind only

private def delta (a i : Fin n) : R := if a=i then 1 else 0
private def transfer (a b : Fin n) : Mass n := fun i => delta a i-delta b i
private theorem delta_eval (a : Fin n) (f : Mass n) : mean (delta a) f=f a := fsum_indicator_mul a f
private theorem transfer_eval (a b : Fin n) (f : Mass n) : mean (transfer a b) f=f a-f b := by
  have lin := linL (delta a) (delta b) f 1 (-1)
  rw [delta_eval,delta_eval] at lin
  have eq : transfer a b = (fun i => 1*delta a i+(-1)*delta b i) :=
    funext fun _ => by unfold transfer; grind only
  rw [eq,lin]; grind only
private theorem mean_one (μ : Mass n) : mean μ (fun _ => 1)=fsum μ := by
  unfold mean; simp only [Semiring.mul_one]
private theorem transfer_zero (a b : Fin n) : fsum (transfer a b)=0 := by
  have h := transfer_eval a b (fun _ => 1); rw [mean_one] at h; grind only

private theorem index_of_mem {T : Type} {l : List T} {a : T} (h : a ∈ l) :
    ∃ i : Fin l.length, l.get i=a := by
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem h; exact ⟨⟨i,hi⟩,e⟩

private theorem atoms_tab {T : Type} {d : Nat} (y : Mass d) (r : Fin d → T) (f : T → R) :
    atoms ((List.finRange d).map fun i => (y i,r i)) f=fsum (fun i => y i*f (r i)) := by
  unfold fsum; generalize List.finRange d=l
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (fun z => y i*f (r i)+z) ih

private def takeLeft {T U : Type} (l : List (R × (T ⊕ U))) : List (R × T) :=
  l.filterMap fun (a, t) => match t with
    | .inl x => some (a,x)
    | .inr _ => none

private theorem left_atoms {T U : Type} (l : List (R × (T ⊕ U))) (f : T → R) :
    atoms (takeLeft l) f=atoms l (Sum.elim f (fun _ => 0)) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨a,t|u⟩ := z
    · exact congrArg (fun q => a*f t+q) ih
    · change atoms (takeLeft l) f=a*0+atoms l (Sum.elim f (fun _ => 0))
      rw [ih,Semiring.mul_zero,AddCommMonoid.zero_add]

private theorem left_support {T U : Type} (l : List (R × (T ⊕ U))) :
    ∀ z ∈ takeLeft l, (z.1,Sum.inl z.2) ∈ l := by
  induction l with
  | nil => simp [takeLeft]
  | cons z l ih =>
    obtain ⟨a,t|u⟩ := z
    · intro w hw; rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ hw)
    · exact fun w hw => List.mem_cons_of_mem _ (ih w hw)

private theorem atoms_le {T : Type} (l : List (R × T)) {f g : T → R}
    (h : ∀ z ∈ l, 0≤z.1 ∧ f z.2 ≤ g z.2) : atoms l f ≤ atoms l g := by
  induction l with
  | nil => exact Std.le_refl _
  | cons z l ih =>
    have a := h z (by simp)
    exact OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left a.2 a.1)
      (ih fun w hw => h w (by simp [hw]))

/-- Farkas with one-sided generating columns. Its extra `-xᵢ ≤ 0` rows
disappear when projecting the multiplier list onto the actual cap rows. -/
private theorem conicDual {T : Type} {d : Nat} (ts : List T) (B : T → Mass d) (c : Mass d)
    (no : ∀ x : Mass d, (∀ i, 0≤x i) → (∀ t ∈ ts, mean (B t) x ≤ 0) → mean c x ≤ 0) :
    ∃ w : List (R × T), (∀ z ∈ w, 0≤z.1 ∧ z.2∈ts) ∧ ∀ i, c i ≤ atoms w (fun t => B t i) := by
  let l : List (T ⊕ Fin d) := ts.map Sum.inl ++ (List.finRange d).map Sum.inr
  let row : T ⊕ Fin d → Mass d := Sum.elim B (fun i k => -(delta i k))
  let M := fun (i : Fin l.length) => row (l.get i)
  obtain ⟨y,hy,eq⟩ := (farkas M c).mp (by
    rintro ⟨x,hx,pos⟩
    apply (Std.not_lt_of_ge (no x ?_ ?_)) pos
    · intro i
      obtain ⟨k,e⟩ := index_of_mem (l := l) (a := Sum.inr i) (by simp [l])
      have h := hx k; change mean (row (l.get k)) x≤0 at h
      rw [e] at h; change mean (fun j => -(delta i j)) x≤0 at h
      have rule := linL (delta i) (delta i) x (-1) 0
      have ar : (fun j => -(delta i j))=(fun j => (-1:R)*delta i j+0*delta i j) :=
        funext fun _ => by grind only
      rw [ar,rule,delta_eval] at h; grind only
    · intro t ht
      obtain ⟨k,e⟩ := index_of_mem (l := l) (a := Sum.inl t) (by simp [l,ht])
      have h := hx k; change mean (row (l.get k)) x≤0 at h; rw [e] at h; exact h)
  let u := (List.finRange l.length).map fun i => (y i,l.get i)
  have supp (z) (hz : z∈u) : 0≤z.1 ∧ z.2 ∈ l := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; exact ⟨hy i,List.get_mem ..⟩
  refine ⟨takeLeft u,fun z hz => ?_,fun i => ?_⟩
  · have h := supp _ (left_support u z hz)
    exact ⟨h.1,by simpa [l] using h.2⟩
  · rw [left_atoms]
    have le := atoms_le u (f := fun z => row z i) (g := Sum.elim (fun t => B t i) (fun _ => 0))
      (by rintro ⟨a,t|j⟩ hz
          · exact ⟨(supp _ hz).1,Std.le_refl _⟩
          · refine ⟨(supp _ hz).1,?_⟩; change -delta j i ≤ 0
            unfold delta; split <;> grind only)
    rw [atoms_tab] at le
    exact (eq i) ▸ le

private abbrev Dir (n : Nat) := Mass n × Kernel n R
private def dirsPair (n : Nat) : List (Pair n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (i,·)
private theorem pairs_mem (p : Pair n) : p∈dirsPair n :=
  List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,rfl⟩⟩

private def spike (i j k l : Fin n) : R := delta i k*delta j l+delta j k*delta i l

private def generators (n : Nat) : List (Dir n) :=
  (dirsPair n).map (fun p => (transfer p.1 p.2,fun _ _ => 0)) ++
  (dirsPair n).map (fun p => (fun _ => 0,spike p.1 p.2)) ++
  (dirsPair n).map (fun p => (fun _ => 0,fun k l => -spike p.1 p.2 k l))

private def blendV {d : Nat} (x : Mass d) (D : Fin d → Dir n) : Mass n :=
  fun i => fsum fun k => x k*(D k).1 i
private def blendH {d : Nat} (x : Mass d) (D : Fin d → Dir n) : Kernel n R :=
  fun i j => fsum fun k => x k*(D k).2 i j

private theorem meanSum {d : Nat} (μ : Mass n) (x : Mass d) (D : Fin d → Mass n) :
    mean μ (fun i => fsum fun k => x k*D k i) = fsum (fun k => x k*mean μ (D k)) := by
  unfold mean
  rw [fsum_congr (g := fun i => fsum fun k => μ i*(x k*D k i)) (fun _ => (fsum_scale ..).symm),
    fsum_swap]
  apply fsum_congr; intro k; rw [← fsum_scale]; apply fsum_congr; intro i; grind only

private theorem blendPay {d : Nat} (x : Mass d) (D : Fin d → Dir n) (f : Mass n) :
    mean (blendV x D) f = fsum fun k => x k*mean (D k).1 f := by
  have flip (a b : Mass n) : mean a b=mean b a := fsum_congr fun _ => by grind only
  rw [flip,show mean f (blendV x D)=_ from meanSum f x (fun k => (D k).1)]
  exact fsum_congr fun k => congrArg (x k*·) (flip _ _)

private theorem blendCap {d : Nat} (μ : Mass n) (W : Kernel n R) (x : Mass d) (D : Fin d → Dir n)
    (q : Triple n) : slots q (degSlope μ (blendV x D) W (blendH x D)) =
    mean (fun k => slots q (degSlope μ (D k).1 W (D k).2)) x := by
  have s (i) : degSlope μ (blendV x D) W (blendH x D) i =
      fsum fun k => x k*degSlope μ (D k).1 W (D k).2 i := by
    unfold degSlope degree
    rw [blendPay,show mean μ (blendH x D i)=fsum (fun k => x k*mean μ ((D k).2 i))
      from meanSum μ x (fun k => (D k).2 i),← fsum_add]
    exact fsum_congr fun _ => by grind only
  simp only [slots,s,← fsum_add]; apply fsum_congr; intro k; grind only

private theorem blendCost {d : Nat} (μ : Mass n) (W : Kernel n R) (x : Mass d) (D : Fin d → Dir n) :
    rhoSlope μ (blendV x D) W (blendH x D)/2=mean (fun k => rhoSlope μ (D k).1 W (D k).2/2) x := by
  have deg i : degree μ (blendH x D) i=fsum fun k => x k*degree μ (D k).2 i :=
    meanSum μ x (fun k => (D k).2 i)
  have dens : density μ (blendH x D)=fsum fun k => x k*density μ (D k).2 := by
    unfold density; rw [funext deg]; exact meanSum .. 
  unfold rhoSlope
  rw [blendPay,dens]
  symm
  rw [show mean (fun k => (2*mean (D k).1 (degree μ W)+density μ (D k).2)/2) x =
      fsum (fun k => x k*mean (D k).1 (degree μ W)+(2:R)⁻¹*(x k*density μ (D k).2)) from
      fsum_congr fun _ => by grind only,fsum_add,fsum_scale]; grind only

private theorem genDual {μ : Mass n} {W : Kernel n R} {β : R} {A : Mask n}
    (best : JointMax β (μ,W)) (hp : ∀ i, 0<μ i) (s : Carrier μ W β A) (bp : 0<β) :
    ∃ w : List (R × Triple n), (∀ z ∈ w, 0≤z.1 ∧ TightOn μ W β A z.2) ∧
      ∀ D ∈ generators n, fsum D.1=0 → BoxDirection W A D.2 →
        rhoSlope μ D.1 W D.2/2 ≤ atoms w (fun t => slots t (degSlope μ D.1 W D.2)) := by
  let l := (generators n).filter (fun D => decide (fsum D.1=0 ∧ BoxDirection W A D.2))
  let ts := ((List.finRange n).flatMap (fun i => (dirsPair n).map (i,·))).filter
    (fun q => decide (TightOn μ W β A q))
  have mem (q : Triple n) : q∈ts ↔ TightOn μ W β A q := by
    have h : q∈(List.finRange n).flatMap (fun i => (dirsPair n).map (i,·)) :=
      List.mem_flatMap.mpr ⟨q.1,List.mem_finRange _,List.mem_map.mpr ⟨q.2,pairs_mem _,rfl⟩⟩
    simp only [ts,List.mem_filter,decide_eq_true_eq]; exact ⟨And.right,fun a => ⟨h,a⟩⟩
  let D := fun k : Fin l.length => l.get k
  have ok k : fsum (D k).1=0 ∧ BoxDirection W A (D k).2 := by
    have h : D k∈l := List.get_mem ..; exact of_decide_eq_true (List.mem_filter.mp h).2
  obtain ⟨w,hs,eq⟩ := conicDual ts (fun q k => slots q (degSlope μ (D k).1 W (D k).2))
    (fun k => rhoSlope μ (D k).1 W (D k).2/2) (by
      intro x nn caps
      have zero : fsum (blendV x D)=0 := by
        rw [← mean_one,blendPay]
        simp only [mean_one,fun k => (ok k).1,Semiring.mul_zero,fsum_const]
      have box : BoxDirection W A (blendH x D) := by
        refine ⟨fun i j => fsum_congr (fun k => congrArg (x k*·) ((ok k).2.symm i j)),
          fun i j a => fsum_nonneg (fun k => OrderedRing.mul_nonneg (nn k) ((ok k).2.lower i j a)),
          fun i j a => ?_,fun i j a => ?_⟩
        · have h := fsum_mono (g := fun _ : Fin l.length => (0:R)) (fun k => by
            simpa only [Semiring.mul_zero] using
              OrderedRing.mul_le_mul_of_nonneg_left ((ok k).2.upper i j a) (nn k))
          unfold blendH; simpa only [fsum_const,Semiring.mul_zero] using h
        · unfold blendH; simp only [fun k => (ok k).2.frozen i j a,Semiring.mul_zero,fsum_const]
      have h := stationarity bp best hp zero s box (fun q hq => by
        rw [blendCap]; exact caps q ((mem q).mpr hq))
      rw [← blendCost]; grind only)
  refine ⟨w,fun z hz => ⟨(hs z hz).1,(mem _).mp (hs z hz).2⟩,?_⟩
  intro v hv zero box
  obtain ⟨k,hk⟩ := index_of_mem (l := l) (a := v) (by simp [l,hv,zero,box])
  have e : D k=v := hk
  simpa only [e] using eq k

private theorem zeroMean (μ : Mass n) : mean μ (fun _ => 0)=0 := by
  unfold mean; simp only [Semiring.mul_zero,fsum_const]
private theorem zeroLeft (f : Mass n) : mean (fun _ => 0) f=0 := by
  unfold mean; simp only [Semiring.zero_mul,fsum_const,Semiring.mul_zero]

private theorem paidRow (μ p : Mass n) (W : Kernel n R) (i : Fin n) :
    mean μ (fun j => p j*W i j)=degree μ W i-rowCost μ W p i := by
  unfold degree rowCost mean
  rw [← fsum_sub]; exact fsum_congr fun _ => by grind only

private theorem transferResidual {μ : Mass n} {W : Kernel n R} (sym : Symmetric W)
    (p : Mass n) (i j : Fin n) :
    let v := transfer i j
    let H : Kernel n R := fun _ _ => 0
    rhoSlope μ v W H/2 - mean μ (fun k => p k*degSlope μ v W H k) =
      rowCost μ W p i-rowCost μ W p j := by
  dsimp only
  have d0 (k : Fin n) : degree μ (fun _ _ => 0) k=0 := zeroMean μ
  have cost : rhoSlope μ (transfer i j) W (fun _ _ => 0) = 2*(degree μ W i-degree μ W j) := by
    unfold rhoSlope density; rw [transfer_eval,funext d0,zeroMean]; grind only
  have dp k : p k*degSlope μ (transfer i j) W (fun _ _ => 0) k =
      1*(p k*W i k)+(-1)*(p k*W j k) := by
    unfold degSlope; rw [d0,show degree (transfer i j) W k=W k i-W k j from transfer_eval i j (W k),
      sym k i,sym k j]; grind only
  rw [cost,funext dp,linR,paidRow,paidRow]; grind only

private theorem weightedDelta (μ p : Mass n) (i : Fin n) : mean μ (fun k => delta i k*p k)=μ i*p i := by
  unfold mean
  rw [fsum_congr (g := fun k => delta i k*(μ k*p k)) (fun _ => by grind only)]
  exact fsum_indicator_mul i _

private theorem spikePaid (μ p : Mass n) (i j : Fin n) :
    mean μ (fun k => p k*degree μ (spike i j) k) = μ i*μ j*(p i+p j) := by
  have de (k : Fin n) : mean μ (delta k)=μ k := by
    simpa only [Semiring.mul_one] using weightedDelta μ (fun _ => 1) k
  have point k : p k*degree μ (spike i j) k =
      μ j*(delta i k*p k)+μ i*(delta j k*p k) := by
    unfold degree spike; rw [linR,de,de]; grind only
  rw [funext point,linR,weightedDelta,weightedDelta]; grind only

private theorem spikeResidual (μ p : Mass n) (W : Kernel n R) (i j : Fin n) (a : R) :
    let H := fun k l => a*spike i j k l
    rhoSlope μ (fun _ => 0) W H/2 - mean μ (fun k => p k*degSlope μ (fun _ => 0) W H k) =
      a*(μ i*μ j)*(1-p i-p j) := by
  dsimp only
  have d0 (k : Fin n) : degree (fun _ => 0) W k=0 := zeroLeft _
  have den := spikePaid μ (fun _ => 1) i j
  simp only [Semiring.one_mul] at den
  have cost := (scale_kernel μ (spike i j) a).2
  change density μ (spike i j)=_ at den
  have point k : p k*degSlope μ (fun _ => 0) W (fun k l => a*spike i j k l) k =
      a*(p k*degree μ (spike i j) k)+0*(p k*degree μ (spike i j) k) := by
    unfold degSlope; rw [d0,(scale_kernel μ (spike i j) a).1]; grind only
  unfold rhoSlope; rw [zeroLeft,cost,den,funext point,linR,spikePaid]; grind only

private theorem spikeBox {μ : Mass n} {W : Kernel n R} {A : Mask n} {β : R}
    (sym : Symmetric W) (s : Carrier μ W β A) (i j : Fin n) (a : R)
    (allow : Allowed W A i j) (lo : W i j=0 → 0≤a) (hi : W i j=1 → a≤0) :
    BoxDirection W A (fun k l => a*spike i j k l) := by
  let hit := fun k l => (k=i ∧ l=j) ∨ (k=j ∧ l=i)
  have off k l (h : ¬hit k l) : spike i j k l=0 := by
    unfold hit at h; unfold spike delta; split <;> split <;> split <;> split <;> grind only
  have nn (k l) : 0≤spike i j k l := by
    have d (v u : Fin n) : 0≤delta v u := by unfold delta; split <;> grind only
    have := OrderedRing.mul_nonneg (d i k) (d j l)
    have := OrderedRing.mul_nonneg (d j k) (d i l); unfold spike; grind only
  have w k l (h : hit k l) : W k l=W i j := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact sym _ _
  refine ⟨fun k l => by unfold spike; grind only,fun k l e => ?_,fun k l e => ?_,fun k l e => ?_⟩
  · by_cases h : hit k l
    · exact OrderedRing.mul_nonneg (lo ((w _ _ h).symm.trans (s.zeros _ _ e))) (nn _ _)
    · rw [off _ _ h,Semiring.mul_zero]; exact Std.le_refl _
  · by_cases h : hit k l
    · simpa only [Semiring.zero_mul] using OrderedRing.mul_le_mul_of_nonneg_right
        (hi ((w _ _ h).symm.trans e)) (nn _ _)
    · rw [off _ _ h,Semiring.mul_zero]; exact Std.le_refl _
  · rw [off,Semiring.mul_zero]; rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact e allow
    · exact e (allow.elim (fun p => .inl (sym _ _ ▸ p)) (fun m => .inr (s.symm _ _ m)))

theorem multipliers {μ : Mass n} {W : Kernel n R} {β : R} {A : Mask n}
    (best : JointMax β (μ,W)) (hp : ∀ i, 0<μ i) (s : Carrier μ W β A) (bp : 0<β) :
    ∃ w : List (R × Triple n), (∀ z ∈ w, 0≤z.1 ∧ TightOn μ W β A z.2) ∧
      PairSigns W A (price μ w) ∧ ∀ i j, rowCost μ W (price μ w) i=rowCost μ W (price μ w) j := by
  obtain ⟨w,hs,eq⟩ := genDual best hp s bp
  let p := price μ w
  have residual (v : Mass n) (H : Kernel n R) (mem : (v,H)∈generators n) (z : fsum v=0)
      (b : BoxDirection W A H) :
      rhoSlope μ v W H/2-mean μ (fun k => p k*degSlope μ v W H k) ≤ 0 := by
    have h := eq (v,H) mem z b
    change rhoSlope μ v W H/2 ≤ atoms w _ at h
    rw [← marginal_test μ hp] at h; unfold p; grind only
  have edge (i j : Fin n) (a : R) (sign : a=1 ∨ a= -1) (allow : Allowed W A i j)
      (lo : W i j=0 → 0≤a) (hi : W i j=1 → a≤0) : a*(μ i*μ j)*(1-p i-p j) ≤ 0 := by
    rw [← spikeResidual μ p W i j a]
    apply residual _ _ _ (by rw [fsum_const,Semiring.mul_zero]) (spikeBox best.1.2.1 s i j a allow lo hi)
    rcases sign with rfl | rfl
    · simp only [Semiring.one_mul,generators,List.mem_append]
      exact .inl (.inr (List.mem_map.mpr ⟨(i,j),pairs_mem _,rfl⟩))
    · have eqn : (fun k l => (-1:R)*spike i j k l)=(fun k l => -spike i j k l) :=
        funext fun _ => funext fun _ => by grind only
      rw [eqn]; exact List.mem_append_right _ (List.mem_map.mpr ⟨(i,j),pairs_mem _,rfl⟩)
  have transferLe (i j : Fin n) : rowCost μ W p i ≤ rowCost μ W p j := by
    have h := residual (transfer i j) (fun _ _ => 0)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(i,j),pairs_mem _,rfl⟩)))
      (transfer_zero i j) ⟨fun _ _ => rfl,fun _ _ _ => Std.le_refl _,fun _ _ _ => Std.le_refl _,
        fun _ _ _ => rfl⟩
    rw [transferResidual best.1.2.1 p] at h; grind only
  refine ⟨w,hs,⟨?_,?_⟩,fun i j => Std.le_antisymm (transferLe i j) (transferLe j i)⟩
  · intro i j pos; change p i+p j ≤ 1
    have h := edge i j (-1) (.inr rfl) (.inl pos)
      (fun z => ((Std.ne_of_lt pos) z.symm).elim) (fun _ => by grind only)
    apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_pos (OrderedRing.mul_pos (hp i) (hp j)) (show 0<p i+p j-1 by grind only)
    grind only
  · intro i j av nf; change 1 ≤ p i+p j
    have h := edge i j 1 (.inl rfl) av (fun _ => by grind only) (fun e => ((Std.ne_of_lt nf) e).elim)
    apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_pos (OrderedRing.mul_pos (hp i) (hp j)) (show 0<1-p i-p j by grind only)
    grind only

/-- One price supplies both the new pair signs and all the mass equations. No
occupied-triangle assertion is made for a multiplier of a newly opened zero. -/
theorem kkt {μ : Mass n} {W : Kernel n R} {β : R} {A : Mask n}
    (best : JointMax β (μ,W)) (hp : ∀ i, 0<μ i) (s : Carrier μ W β A) (bp : 0<β) :
    ∃ w : List (R × Triple n), (∀ z ∈ w, 0≤z.1 ∧ TightOn μ W β A z.2) ∧
      PairSigns W A (price μ w) ∧
      (∀ i, rowCost μ W (price μ w) i=density μ W-β*totalMarkedMass w) ∧
      mean μ (fun i => price μ w i*degree μ W i)=β*totalMarkedMass w := by
  obtain ⟨w,hs,signs,rows⟩ := multipliers best hp s bp
  have paid : mean μ (fun i => price μ w i*degree μ W i)=β*totalMarkedMass w := by
    rw [marginal_test μ hp]
    have eval (l : List (R × Triple n)) (ht : ∀ z ∈ l, slots z.2 (degree μ W)=β) :
        atoms l (fun t => slots t (degree μ W))=β*totalMarkedMass l := by
      induction l with
      | nil => change 0=β*0; grind only
      | cons z l ih =>
        change z.1*slots z.2 (degree μ W)+atoms l (fun t => slots t (degree μ W)) =
          β*(z.1*1+totalMarkedMass l)
        rw [ht z (by simp),ih (fun u hu => ht u (by simp [hu]))]; grind only
    exact eval w fun z hz => (hs z hz).2.2
  refine ⟨w,hs,signs,fun i => ?_,paid⟩
  have common : rowCost μ W (price μ w)=(fun _ => rowCost μ W (price μ w) i) :=
    funext fun j => rows j i
  have avg : mean μ (rowCost μ W (price μ w))=density μ W-β*totalMarkedMass w := by
    have swp : mean μ (fun i => mean μ (fun j => W i j*(1-price μ w j)))=
        mean μ (fun j => mean μ (fun i => W i j*(1-price μ w j))) := by
      unfold mean
      rw [fsum_congr (fun i => (fsum_scale (μ i) _).symm),fsum_swap]
      apply fsum_congr; intro j; rw [←fsum_scale]; exact fsum_congr fun _ => by grind only
    rw [show mean μ (rowCost μ W (price μ w))=_ from swp]
    have eq j : mean μ (fun i => W i j*(1-price μ w j))=
        1*degree μ W j+(-1)*(price μ w j*degree μ W j) := by
      rw [show (fun i => W i j*(1-price μ w j))=(fun i => (1-price μ w j)*W j i+0*W j i)
        from funext fun i => by rw [show W i j=W j i from best.1.2.1 i j]; grind only,linR]
      unfold degree; grind only
    rw [funext eq,linR,paid]; unfold density; grind only
  rwa [common,mean_const μ best.1.1.2] at avg

end WeakVariation

private theorem allowed_cut {W : Kernel n R} {d : Mass n} {m D : R} {k : Fin n → Bool}
    (box : Box W) (h : ∀ i j, 0<W i j → cutPairs d m D k i j) (i j : Fin n) :
    Allowed W (cutZeros W d m D k) i j ↔ cutPairs d m D k i j := by
  constructor
  · rintro (p | z); exact h i j p; exact z.2
  · intro a; by_cases p : 0<W i j
    · exact .inl p
    · exact .inr ⟨Std.le_antisymm (Std.not_lt.mp p) (box i j).1,a⟩

theorem cutZeros_carrier {μ : Mass n} {W : Kernel n R} {β m D : R} (k : Fin n → Bool)
    (sym : Symmetric W) (box : Box W) (hi : ∀ i, degree μ W i≤D)
    (ep : m+2*D=β) (cut : ∀ i j, 0<W i j → cutPairs (degree μ W) m D k i j) :
    WeakVariation.Carrier μ W β (cutZeros W (degree μ W) m D k) := by
  constructor
  · rintro i j ⟨z,le|dif⟩
    · exact ⟨(sym j i).trans z,.inl (by grind only)⟩
    · exact ⟨(sym j i).trans z,.inr dif.symm⟩
  · exact fun _ _ z => z.1
  · rintro ⟨i,j,l⟩ ⟨ij,jl,li⟩
    have a := (allowed_cut box cut i j).1 ij
    have b := (allowed_cut box cut j l).1 jl
    have c := (allowed_cut box cut l i).1 li
    change degree μ W i+degree μ W j+degree μ W l≤β
    rcases a with a | a; · have := hi l; grind only
    rcases b with b | b; · have := hi i; grind only
    rcases c with c | c; · have := hi j; grind only
    cases h₁ : k i <;> cases h₂ : k j <;> cases h₃ : k l
    all_goals first | exact (a (h₁.trans h₂.symm)).elim | exact (b (h₂.trans h₃.symm)).elim
                    | exact (c (h₃.trans h₁.symm)).elim

private def fiber (L : Fin n → Prop) (i a : Fin n) : Prop := a=i ∨ L i ∧ L a

private theorem avg_upper {μ f : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    {i : Fin n} {c : R} (h : ∀ a, fiber L i a → f a≤c) : averageOn μ L f i≤c := by
  by_cases li : L i
  · simp only [averageOn,li,ite_true]
    have le := avg_mono_on hp ⟨i,li⟩ (g:=fun _ => c) (fun a ha => h a (.inr ⟨li,ha⟩))
    rwa [avg_const_on hp ⟨i,li⟩ (fun _ _ => rfl)] at le
  · simpa only [averageOn,li,ite_false] using h i (.inl rfl)

private theorem avg_lower {μ f : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    {i : Fin n} {c : R} (h : ∀ a, fiber L i a → c≤f a) : c≤averageOn μ L f i := by
  by_cases li : L i
  · simp only [averageOn,li,ite_true]
    have le := avg_mono_on hp ⟨i,li⟩ (f:=fun _ => c) (fun a ha => h a (.inr ⟨li,ha⟩))
    rwa [avg_const_on hp ⟨i,li⟩ (fun _ _ => rfl)] at le
  · simpa only [averageOn,li,ite_false] using h i (.inl rfl)

private theorem avg_scale (μ : Mass n) (L : Fin n → Prop) (c : R) (f : Mass n) :
    classAverage μ L (fun i => c*f i)=c*classAverage μ L f := by
  unfold classAverage
  have lin := lin_mean (restrictedMass μ L) c 0 f f
  simp only [Semiring.zero_mul,AddCommMonoid.add_zero] at lin
  rw [lin,Field.div_eq_mul_inv,Field.div_eq_mul_inv,Semiring.mul_assoc]

private theorem avg_factor {μ : Mass n} (hp : ∀ i, 0<μ i) {L : Fin n → Prop}
    (g f : Mass n) (constant : ∀ i j, L i → L j → g i=g j) :
    mean μ (fun i => g i*averageOn μ L f i)=mean μ (fun i => g i*f i) := by
  by_cases ne : ∃ i, L i
  · rw [←mean_averageOn hp ne (fun i => g i*f i)]
    apply fsum_congr; intro i; apply congrArg (μ i*·); dsimp only
    by_cases li : L i
    · simp only [averageOn,li,ite_true]
      rw [←avg_scale]
      unfold classAverage; apply congrArg (· / _); apply fsum_congr; intro j
      by_cases lj : L j
      · rw [constant i j li lj]
      · simp only [restrictedMass,lj,ite_false,Semiring.zero_mul]
    · simp only [averageOn,li,ite_false]
  · have off i : ¬L i := fun li => ne ⟨i,li⟩
    simp only [averageOn,off,ite_false]

theorem freshCutKKT {μ : Mass n} {W : Kernel n R} {m D β : R} {b : Fin n} {k : Fin n → Bool}
    (hp : ∀ i, 0<μ i) (best : JointMax β (μ,W)) (bp : 0<β)
    (lo : ∀ i, m≤degree μ W i) (hi : ∀ i, degree μ W i≤D) (lb : degree μ W b=m)
    (room : m+1≤β) (two : 2*m+D≤β) (ep : m+2*D=β)
    (cut : ∀ i j, 0<W i j → m+D<degree μ W i+degree μ W j → k i≠k j)
    {p₀ : Mass n} {s : R} (old : MomentRows μ W β s p₀) (sep : β≠3*density μ W) :
    let L := fun i => degree μ W i=m
    let V := twinKernel μ L W
    ∃ (v : Mass n) (q : R), (∀ i, L i → v i=q) ∧ (∀ i, 0≤v i ∧ v i≤q) ∧
      PairSigns V (cutZeros V (degree μ W) m D k) v ∧ MomentRows μ V β s v ∧ MomentRows μ W β s v ∧
      ∃ w : List (R × Triple n), totalMarkedMass w=s ∧
        (∀ z ∈ w, 0≤z.1 ∧ WeakVariation.TightOn μ V β (cutZeros V (degree μ W) m D k) z.2) ∧
        ∀ f : Mass n, (∀ i j, L i → L j → f i=f j) →
          mean μ (fun i => v i*f i)=atoms w (fun t => slots t f) := by
  let d := degree μ W
  let L := fun i => d i=m
  let V := twinKernel μ L W
  have ne : ∃ i, L i := ⟨b,lb⟩
  obtain ⟨bestV,deg,rho⟩ := twinKernel_jointMax hp best lo hi ne room two
  change JointMax β (μ,V) at bestV; change degree μ V=d at deg
  have box := bestV.1.2.2.1
  have sym : Symmetric V := bestV.1.2.1
  have posCut (i j) (h : 0<V i j) : cutPairs d m D k i j := all_cut_pairs hi cut i j h
  have car := cutZeros_carrier k bestV.1.2.1 box (fun i => by rw [deg]; exact hi i) ep
    (fun i j h => by rw [deg]; exact posCut i j h)
  rw [deg] at car
  obtain ⟨w,hs,signs,rows,paid⟩ := WeakVariation.kkt bestV hp car bp
  let p := price μ w
  let v := averageOn μ L p
  let q := classAverage μ L p
  have qc (i) (li : L i) : v i=q := by simp only [v,q,averageOn,li,ite_true]
  have eqRow {i a} (ha : fiber L i a) : V a=V i := by
    rcases ha with rfl | ⟨li,la⟩
    · rfl
    · exact twinKernel_row la li
  have eqEdge {i j a z} (ha : fiber L i a) (hz : fiber L j z) : V a z=V i j := by
    rw [eqRow ha,sym i z,eqRow hz,sym j i]
  have prop {i j a z} (h : cutPairs d m D k i j) (ha : fiber L i a) (hz : fiber L j z) :
      cutPairs d m D k a z := by
    rcases ha with rfl|⟨_,la⟩
    · rcases hz with rfl|⟨_,lz⟩
      · exact h
      · exact .inl (by change d z=m at lz; have := hi a; dsimp only [d] at *; grind only)
    · exact .inl (by change d a=m at la; have := hi z; dsimp only [d] at *; grind only)
  have sg : PairSigns V (cutZeros V d m D k) v := by
    constructor
    · intro i j ij
      have up (a) (ha : fiber L i a) : v j ≤ 1-p a := by
        apply avg_upper hp; intro z hz
        have h := signs.occupied a z (by rw [eqEdge ha hz]; exact ij)
        change p a+p z≤1 at h; grind only
      have le : v i≤1-v j := avg_upper hp (fun a ha => by have h := up a ha; grind only)
      grind only
    · intro i j ij nf
      have ij' := (allowed_cut box posCut i j).mp ij
      have low (a) (ha : fiber L i a) : 1-p a ≤ v j := by
        apply avg_lower hp; intro z hz
        have h := signs.nonfull a z ((allowed_cut box posCut a z).2 (prop ij' ha hz))
          (by rw [eqEdge ha hz]; exact nf)
        change 1≤p a+p z at h; grind only
      have le : 1-v j≤v i := avg_lower hp (fun a ha => by have h := low a ha; grind only)
      grind only
  have nn i : 0≤v i := avg_lower hp fun a _ => price_nonnegative μ hp w (fun z hz => (hs z hz).1) a
  have ceiling i : v i≤q := by
    apply Std.not_lt.mp; intro bad
    have domination j : V i j≤V b j := by
      by_cases pos : 0<V i j
      · have comp := sg.occupied i j pos
        have maximal : V b j=1 := by
          apply Std.le_antisymm (box b j).2; apply Std.not_lt.mp; intro nf
          have opened : Allowed V (cutZeros V d m D k) b j := (allowed_cut box posCut b j).2
            (.inl (by change d b=m at lb; have := hi j; dsimp only [d] at *; grind only))
          have eq := sg.nonfull b j opened nf; rw [qc b lb] at eq; grind only
        rw [maximal]; exact (box i j).2
      · exact Std.le_trans (Std.not_lt.mp pos) (box b j).1
    have le : degree μ V i≤degree μ V b := weighted_le (fun j => Std.le_of_lt (hp j)) domination
    rw [deg] at le
    have li : L i := Std.le_antisymm (Std.le_trans le (Std.le_of_eq lb)) (lo i)
    exact (Std.ne_of_lt bad) (qc i li).symm
  have product (g : Mass n) (c : ∀ i j, L i → L j → g i=g j) :
      mean μ (fun i => g i*v i)=mean μ (fun i => g i*p i) := avg_factor hp g p c
  have momentV : MomentRows μ V β (totalMarkedMass w) v := by
    constructor
    · exact (mean_averageOn hp ne p).trans (mean_price μ hp w)
    · rw [show (fun i => v i*degree μ V i)=(fun i => degree μ V i*v i) from
        funext fun _ => CommSemiring.mul_comm ..,product _ (by
          intro i j li lj; rw [deg]; exact li.trans lj.symm)]
      exact (congrArg (mean μ) (funext fun _ => CommSemiring.mul_comm ..)).trans paid
    · intro i
      have h := product (V i) (fun a z la lz => by
        exact (sym i a).trans ((congrFun (eqRow (i:=z) (a:=a) (.inr ⟨lz,la⟩)) i).trans (sym z i)))
      have hv := kernel_price μ v V i
      have hw := kernel_price μ p V i
      rw [h] at hv
      have eq := rows i; change rowCost μ V p i=_ at eq; grind only
  have rowBack := twinKernel_pull_rows hp best.1.2.2.1 ne (m:=m) (fun _ h => h) qc
    (fun _ _ pos nf => sg.fractional pos nf)
  have momentW : MomentRows μ W β (totalMarkedMass w) v := by
    refine ⟨momentV.total,?_,fun i => ?_⟩
    · have h := momentV.paid; rwa [deg] at h
    · have h := momentV.rows i
      change rowCost μ V v=rowCost μ W v at rowBack
      change density μ V=density μ W at rho
      rwa [rowBack,rho] at h
  have mass := marked_mass_unique best.1.2.1 sep momentW old
  rw [mass] at momentV momentW
  refine ⟨v,q,qc,fun i => ⟨nn i,ceiling i⟩,sg,momentV,momentW,w,mass,hs,fun f c => ?_⟩
  calc
    _ = mean μ (fun i => f i*v i) := congrArg (mean μ) (funext fun _ => CommSemiring.mul_comm ..)
    _ = mean μ (fun i => f i*p i) := product f c
    _ = mean μ (fun i => p i*f i) := congrArg (mean μ) (funext fun _ => CommSemiring.mul_comm ..)
    _ = _ := marginal_test μ hp w f

def indic (L : Fin n → Prop) : Mass n := fun i => if L i then 1 else 0

private theorem has_top_slot {d : Mass n} {k : Fin n → Bool} {m D : R}
    (hi : ∀ i, d i≤D) {i j l : Fin n} (tight : d i+d j+d l=m+2*D)
    (a : cutPairs d m D k i j) (b : cutPairs d m D k j l) (c : cutPairs d m D k l i) :
    d i=D ∨ d j=D ∨ d l=D := by
  rcases a with s | a; · exact .inr (.inr (by have := hi l; grind only))
  rcases b with s | b; · exact .inl (by have := hi i; grind only)
  rcases c with s | c; · exact .inr (.inl (by have := hi j; grind only))
  cases h₁ : k i <;> cases h₂ : k j <;> cases h₃ : k l
  all_goals first | exact (a (h₁.trans h₂.symm)).elim | exact (b (h₂.trans h₃.symm)).elim
                  | exact (c (h₃.trans h₁.symm)).elim

private theorem slots_balance {d : Mass n} {k : Fin n → Bool} {m D : R} (md : m<D)
    (hi : ∀ i, d i≤D) {t : Triple n} (h : TriangleOn (cutPairs d m D k) t)
    (eq : slots t d=m+2*D) :
    slots t (indic (fun i => d i=D))=1+slots t (indic (fun i => d i=m)) := by
  obtain ⟨i,j,l⟩ := t
  obtain ⟨a,b,c⟩ := h
  change d i+d j+d l=m+2*D at eq
  have top := has_top_slot hi eq a b c
  let H := indic (fun i => d i=D)
  let L := indic (fun i => d i=m)
  have H1 i (h : d i=D) : H i=1 := ite_eq_left h
  have H0 i (h : d i≠D) : H i=0 := ite_eq_right h
  have L1 i (h : d i=m) : L i=1 := ite_eq_left h
  have L0 i (h : d i≠m) : L i=0 := ite_eq_right h
  have ordered (x y z) (tx : d x=D) (sum : d y+d z=m+D) :
      H x+H y+H z=1+(L x+L y+L z) := by
    have bx : d x≠m := fun h => (Std.ne_of_lt md) (h.symm.trans tx)
    by_cases by' : d y=m
    · have tz : d z=D := by grind only
      have bz : d z≠m := fun h => (Std.ne_of_lt md) (h.symm.trans tz)
      have ty : d y≠D := fun h => (Std.ne_of_lt md) (by'.symm.trans h)
      rw [H1 x tx,H0 y ty,H1 z tz,L0 x bx,L1 y by',L0 z bz]; grind only
    by_cases bz : d z=m
    · have ty : d y=D := by grind only
      have tz : d z≠D := fun h => (Std.ne_of_lt md) (bz.symm.trans h)
      rw [H1 x tx,H1 y ty,H0 z tz,L0 x bx,L0 y by',L1 z bz]; grind only
    · have ty : d y≠D := fun h => bz (by grind only)
      have tz : d z≠D := fun h => by' (by grind only)
      rw [H1 x tx,H0 y ty,H0 z tz,L0 x bx,L0 y by',L0 z bz]; grind only
  change H i+H j+H l=1+(L i+L j+L l)
  rcases top with h|h|h
  · exact ordered i j l h (by grind only)
  · have u := ordered j l i h (by grind only); grind only
  · have u := ordered l i j h (by grind only); grind only

private theorem slot_integral {w : List (R × Triple n)} {f g : Triple n → R}
    (h : ∀ z ∈ w, f z.2=1+g z.2) : atoms w f=totalMarkedMass w+atoms w g := by
  induction w with
  | nil => change 0=0+0; grind only
  | cons z w ih =>
    change z.1*f z.2+atoms w f=(z.1*1+totalMarkedMass w)+(z.1*g z.2+atoms w g)
    rw [h z (by simp),ih (fun u hu => h u (by simp [hu]))]; grind only

theorem endpointTopPayment {μ d v : Mass n} {W : Kernel n R} {m D β q : R} {k : Fin n → Bool}
    {w : List (R × Triple n)} (md : m<D) (ep : m+2*D=β) (hi : ∀ i, d i≤D)
    (box : Box W) (deg : degree μ W=d) (cut : ∀ i j, 0<W i j → cutPairs d m D k i j)
    (qc : ∀ i, d i=m → v i=q) (hs : ∀ z ∈ w, WeakVariation.TightOn μ W β (cutZeros W d m D k) z.2)
    (marg : ∀ f : Mass n, (∀ i j, d i=m → d j=m → f i=f j) →
      mean μ (fun i => v i*f i)=atoms w (fun t => slots t f)) :
    mean μ (fun i => v i*indic (fun j => d j=D) i)=totalMarkedMass w+q*mean μ (indic (fun j => d j=m)) := by
  let bot := indic (fun i => d i=m)
  let top := indic (fun i => d i=D)
  have p := slot_integral (g:=fun t => slots t bot) (f:=fun t => slots t top) (w:=w) (by
    rintro ⟨a,i,j,l⟩ hz
    obtain ⟨⟨ij,jl,li⟩,eq⟩ := hs _ hz
    apply slots_balance md hi (k:=k)
    · exact ⟨(allowed_cut box cut i j).mp ij,(allowed_cut box cut j l).mp jl,(allowed_cut box cut l i).mp li⟩
    · rw [←deg,ep]; exact eq)
  have paid := marg top (fun i j li lj => by simp only [top,indic,li,lj])
  have low := marg bot (fun i j li lj => by simp only [bot,indic,li,lj])
  have e i : v i*bot i=q*bot i+0*bot i := by
    by_cases h : d i=m
    · rw [qc i h]; grind only
    · simp only [bot,indic,h,ite_false,Semiring.mul_zero,AddCommMonoid.zero_add]
  rw [←low,←paid] at p
  rw [funext e,lin_mean,Semiring.zero_mul,AddCommMonoid.add_zero] at p
  exact p

private theorem bool_split (a b side : Bool) (diff : a≠b) :
    (if a=side then (1:R) else 0)+(if b=side then 1 else 0)=1 := by
  cases a <;> cases b <;> cases side <;> first | exact (diff rfl).elim | (simp <;> grind only)

def shoreTop (d : Mass n) (D : R) (k : Fin n → Bool) (s : Bool) :=
  indic (fun i => d i=D ∧ k i=s)

def shoreExterior (d : Mass n) (m : R) (k : Fin n → Bool) (s : Bool) :=
  indic (fun i => m<d i ∧ k i=s)

/-- In every tight carrier triangle the count of exterior slots on one shore
plus the count of top slots on that same shore is two. -/
theorem shoreSlotBalance {d : Mass n} {m D : R} {k : Fin n → Bool} (side : Bool)
    (md : m<D) (lo : ∀ i, m≤d i) (hi : ∀ i, d i≤D) {t : Triple n}
    (car : TriangleOn (cutPairs d m D k) t) (eq : slots t d=m+2*D) :
    slots t (fun i => shoreTop d D k side i+shoreExterior d m k side i)=2 := by
  obtain ⟨i,j,l⟩ := t
  obtain ⟨ij,jl,li⟩ := car
  change d i+d j+d l=m+2*D at eq
  let F := fun i => shoreTop d D k side i+shoreExterior d m k side i
  let c := fun i => if k i=side then (1:R) else 0
  have bot (a) (h : d a=m) : F a=0 := by
    have nottop : d a≠D := by grind only
    have notex : ¬m<d a := by grind only
    simp only [F,shoreTop,shoreExterior,indic,nottop,notex,false_and,ite_false,AddCommMonoid.zero_add]
  have top (a) (h : d a=D) : F a=2*c a := by
    have ex : m<d a := by grind only
    simp only [F,shoreTop,shoreExterior,indic,h,md,true_and,c]; grind only
  have mid (a) (h : m<d a ∧ d a<D) : F a=c a := by
    simp only [F,shoreTop,shoreExterior,indic,Std.ne_of_lt h.2,h.1,false_and,true_and,ite_false,
      AddCommMonoid.zero_add,c]
  have opp {a b} (atop : d a=D) (be : m<d b) (p : cutPairs d m D k a b) : c a+c b=1 := by
    rcases p with le | dif
    · grind only
    · exact bool_split _ _ side dif
  have flip {a b} (p : cutPairs d m D k a b) : cutPairs d m D k b a := by
    rcases p with le | dif; exact .inl (by grind only); exact .inr (Ne.symm dif)
  have ordered (a b e) (ta : d a=D) (sum : d b+d e=m+D)
      (ab : cutPairs d m D k a b) (ae : cutPairs d m D k a e) : F a+F b+F e=2 := by
    by_cases bb : d b=m
    · have te : d e=D := by grind only
      have h := opp ta (by rw [te]; exact md) ae
      rw [top a ta,bot b bb,top e te]; grind only
    by_cases be : d e=m
    · have tb : d b=D := by grind only
      have h := opp ta (by rw [tb]; exact md) ab
      rw [top a ta,top b tb,bot e be]; grind only
    have hb : m<d b ∧ d b<D := by have a := lo b; have z := lo e; grind only
    have he : m<d e ∧ d e<D := by have a := lo b; have z := lo e; grind only
    have t1 := opp ta hb.1 ab; have t2 := opp ta he.1 ae
    rw [top a ta,mid b hb,mid e he]; grind only
  change F i+F j+F l=2
  rcases has_top_slot hi eq ij jl li with h|h|h
  · exact ordered i j l h (by grind only) ij (flip li)
  · have u := ordered j l i h (by grind only) jl (flip ij); grind only
  · have u := ordered l i j h (by grind only) li (flip jl); grind only

private theorem list_test_two {w : List (R × Triple n)} {f : Triple n → R}
    (h : ∀ z ∈ w, f z.2=2) : atoms w f=2*totalMarkedMass w := by
  induction w with
  | nil => change 0=2*0; grind only
  | cons z w ih =>
    change z.1*f z.2+atoms w f=2*(z.1*1+totalMarkedMass w)
    rw [h z (by simp),ih (fun u hu => h u (by simp [hu]))]; grind only

theorem endpointShorePayment {μ d v : Mass n} {m D : R} {k : Fin n → Bool}
    {w : List (R × Triple n)} (side : Bool) (md : m<D) (lo : ∀ i, m≤d i) (hi : ∀ i, d i≤D)
    (hs : ∀ z ∈ w, TriangleOn (cutPairs d m D k) z.2 ∧ slots z.2 d=m+2*D)
    (test : ∀ f : Mass n, (∀ i j, d i=m → d j=m → f i=f j) →
      mean μ (fun i => v i*f i)=atoms w (fun t => slots t f)) :
    mean μ (fun i => v i*shoreTop d D k side i)+mean μ (fun i => v i*shoreExterior d m k side i)=
      2*totalMarkedMass w := by
  let f := fun i => shoreTop d D k side i+shoreExterior d m k side i
  have z i (bi : d i=m) : f i=0 := by
    have nt : d i≠D := by grind only
    have ne : ¬m<d i := by grind only
    simp only [f,shoreTop,shoreExterior,indic,nt,ne,false_and,ite_false,AddCommMonoid.zero_add]
  have e := (test f (fun i j bi bj => (z i bi).trans (z j bj).symm)).trans
    (list_test_two (fun u hu => shoreSlotBalance side md lo hi (hs u hu).1 (hs u hu).2))
  have lin := lin_mean μ 1 1 (fun i => v i*shoreTop d D k side i) (fun i => v i*shoreExterior d m k side i)
  simp only [Semiring.one_mul] at lin
  rw [←lin,←e]; apply fsum_congr; intro i; apply congrArg (μ i*·); dsimp only [f]; grind only

private theorem list_test_zero {w : List (R × Triple n)} {f : Triple n → R}
    (z : ∀ a ∈ w, f a.2=0) : atoms w f=0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change a.1*f a.2+atoms w f=0
    rw [z a (by simp),ih (fun u hu => z u (by simp [hu]))]; grind only

private theorem bottom_top_arith {a b c m D β : R} (eq : a+b+c=β) (ep : m+2*D=β)
    (ha : a≤D) (hb : b≤D) (hc : c≤D) :
    (a=m → b=D ∧ c=D) ∧ (b=m → c=D ∧ a=D) ∧ (c=m → a=D ∧ b=D) := by
  exact ⟨fun _ => ⟨by grind only,by grind only⟩,fun _ => ⟨by grind only,by grind only⟩,
    fun _ => ⟨by grind only,by grind only⟩⟩

private theorem bottom_mark_gives_tops {μ d v : Mass n} {W : Kernel n R} {m D β q : R}
    {k : Fin n → Bool} {b : Fin n} {w : List (R × Triple n)}
    (hp : ∀ i, 0<μ i) (hi : ∀ i, d i≤D) (box : Box W) (deg : degree μ W=d)
    (cut : ∀ i j, 0<W i j → cutPairs d m D k i j) (ep : m+2*D=β) (gap : m<D)
    (lb : d b=m) (qp : 0<q) (qc : ∀ i, d i=m → v i=q)
    (table : ∀ z ∈ w, WeakVariation.TightOn μ W β (cutZeros W d m D k) z.2)
    (marg : mean μ (fun i => v i*indic (fun j => d j=m) i)=atoms w (fun t => slots t (indic (fun j => d j=m)))) :
    ∃ i j, d i=D ∧ d j=D ∧ k i≠k j := by
  apply byContradiction; intro no
  have zero := list_test_zero (w:=w) (f:=fun t => slots t (indic (fun j => d j=m))) (by
    rintro ⟨a,i,j,l⟩ hz
    obtain ⟨⟨ij,jl,li⟩,tight⟩ := table _ hz
    change degree μ W i+degree μ W j+degree μ W l=β at tight; rw [deg] at tight
    have a1 := (allowed_cut box cut i j).mp ij
    have a2 := (allowed_cut box cut j l).mp jl
    have a3 := (allowed_cut box cut l i).mp li
    have op {x y} (top : d x=D) (top' : d y=D) (e : cutPairs d m D k x y) : False := by
      rcases e with le | dif
      · grind only
      · exact no ⟨x,y,top,top',dif⟩
    obtain ⟨aa,bb,cc⟩ := bottom_top_arith tight ep (hi i) (hi j) (hi l)
    have bi : d i≠m := fun h => op (aa h).1 (aa h).2 a2
    have bj : d j≠m := fun h => op (bb h).1 (bb h).2 a3
    have bl : d l≠m := fun h => op (cc h).1 (cc h).2 a1
    simp only [slots,indic,bi,bj,bl,ite_false,AddCommMonoid.zero_add])
  have nn i : 0≤μ i*(v i*indic (fun j => d j=m) i) := by
    by_cases h : d i=m
    · simp only [indic,h,ite_true,Semiring.mul_one,qc i h]
      exact Std.le_of_lt (OrderedRing.mul_pos (hp i) qp)
    · simp only [indic,h,ite_false,Semiring.mul_zero]; exact Std.le_refl _
  have positive := (fsum_pos_iff nn).2 ⟨b,by
    simp only [indic,lb,qc b lb,ite_true,Semiring.mul_one]; exact OrderedRing.mul_pos (hp b) qp⟩
  exact (Std.ne_of_lt positive) (marg.trans zero).symm

private theorem mean_plus (μ : Mass n) (f g : Mass n) :
    mean μ (fun i => f i+g i)=mean μ f+mean μ g := by
  simpa only [Semiring.one_mul] using lin_mean μ 1 1 f g

private theorem mean_scale (μ : Mass n) (a : R) (f : Mass n) :
    mean μ (fun i => a*f i)=a*mean μ f := by
  simpa only [Semiring.zero_mul,AddCommMonoid.add_zero] using lin_mean μ a 0 f f

private theorem mid_of_top {x y m D p r : R} (md : m<D) (lx : m≤x) (ly : m≤y)
    (hx : x≤D) (hy : y≤D) (sum : x+y=m+D) (pair : p+r≤1) :
    p*(@ite R (m<x ∧ x<D) (propDecidable _) 1 0)+r*(@ite R (m<y ∧ y<D) (propDecidable _) 1 0) ≤
      1-((@ite R (x=m) (propDecidable _) 1 0)+(@ite R (y=m) (propDecidable _) 1 0)) := by
  by_cases bx : x=m
  · have ty : y=D := by grind only
    have notmid : ¬(m<x ∧ x<D) := by grind only
    have notmid' : ¬(m<y ∧ y<D) := by grind only
    have by' : y≠m := by grind only
    rw [ite_eq_right notmid,ite_eq_right notmid',ite_eq_left bx,ite_eq_right by']; grind only
  by_cases by' : y=m
  · have tx : x=D := by grind only
    have notmid : ¬(m<x ∧ x<D) := by grind only
    have notmid' : ¬(m<y ∧ y<D) := by grind only
    rw [ite_eq_right notmid,ite_eq_right notmid',ite_eq_right bx,ite_eq_left by']; grind only
  have mx : m<x ∧ x<D := by grind only
  have my : m<y ∧ y<D := by grind only
  rw [ite_eq_left mx,ite_eq_left my,ite_eq_right bx,ite_eq_right by']; grind only

private theorem list_dominance {w : List (R × Triple n)} {f g : Triple n → R}
    (h : ∀ z ∈ w, 0≤z.1 ∧ f z.2≤1-g z.2) : atoms w f≤totalMarkedMass w-atoms w g := by
  induction w with
  | nil => change 0≤0-0; grind only
  | cons z w ih =>
    obtain ⟨nn,le⟩ := h z (by simp)
    have zle := OrderedRing.mul_le_mul_of_nonneg_left le nn
    have tail := ih (fun u hu => h u (by simp [hu]))
    change z.1*f z.2+atoms w f≤(z.1*1+totalMarkedMass w)-(z.1*g z.2+atoms w g)
    grind only

/-- The intermediate mass inequality uses an occupied multiplier, not the
weak-carrier multiplier. Its intermediate-pair price sum is bounded by the
occupied sign and only its own bottom payment is subtracted here. -/
theorem occupiedMiddleBound {μ : Mass n} {W : Kernel n R} {m D β : R} {k : Fin n → Bool}
    {one : fsum μ=1} {A : Mask n} {w : List (R × Triple n)} (hp : ∀ i, 0<μ i)
    (face : FaceKKT μ one W β A w) (md : m<D) (ep : m+2*D=β)
    (lo : ∀ i, m≤degree μ W i) (hi : ∀ i, degree μ W i≤D)
    (cut : ∀ i j, 0<W i j → cutPairs (degree μ W) m D k i j) :
    let d := degree μ W
    let p := price μ w
    let b := mean μ (fun i => p i*indic (fun j => d j=m) i)
    4*(totalMarkedMass w-b)≤mean μ (indic (fun i => m<d i ∧ d i<D)) := by
  let d := degree μ W
  let p := price μ w
  let L := indic (fun i => d i=m)
  let H := indic (fun i => d i=D)
  let I := indic (fun i => m<d i ∧ d i<D)
  let pay := fun (f : Mass n) => mean μ (fun i => p i*f i)
  let s := totalMarkedMass w
  have cc {t : Triple n} (o : Occupied W t) : TriangleOn (cutPairs d m D k) t :=
    ⟨cut _ _ o.1,cut _ _ o.2.1,cut _ _ o.2.2⟩
  have top : pay H=s+pay L := by
    change mean μ (fun i => price μ w i*H i)=s+mean μ (fun i => price μ w i*L i)
    rw [marginal_test μ hp,marginal_test μ hp]
    exact slot_integral (fun z hz => slots_balance md hi (cc (face.support z hz).2.1)
      ((face.support z hz).2.2.trans ep.symm))
  have part (i) : p i*I i=(p i-p i*H i)-p i*L i := by
    unfold I H L indic
    by_cases b : d i=m
    · have nt : d i≠D := fun h => (Std.ne_of_lt md) (b.symm.trans h)
      rw [ite_eq_right (by grind only : ¬(m<d i ∧ d i<D)),ite_eq_right nt,ite_eq_left b]; grind only
    by_cases t : d i=D
    · rw [ite_eq_right (by grind only : ¬(m<d i ∧ d i<D)),ite_eq_left t,ite_eq_right b]; grind only
    · have mid : m<d i ∧ d i<D := ⟨Std.lt_of_le_of_ne (lo i) (Ne.symm b),Std.lt_of_le_of_ne (hi i) t⟩
      rw [ite_eq_left mid,ite_eq_right t,ite_eq_right b]; grind only
  have midPaid : pay I=2*(s-pay L) := by
    have diff (f g : Mass n) : mean μ (fun i => f i-g i)=mean μ f-mean μ g := by
      have e i : f i-g i=1*f i+(-1)*g i := by grind only
      rw [funext e,lin_mean]; grind only
    have eq := congrArg (mean μ) (funext part); rw [diff,diff,face.balance] at eq
    change pay I=(3*s-pay H)-pay L at eq; grind only
  have sq : pay (fun i => p i*I i)≤s-pay L := by
    change (mean μ (fun i => price μ w i*(p i*I i)))≤s-mean μ (fun i => price μ w i*L i)
    rw [marginal_test μ hp,marginal_test μ hp]
    apply list_dominance
    rintro ⟨c,i,j,l⟩ hz
    obtain ⟨nn,⟨ij,jl,li⟩,ti⟩ := face.support _ hz
    change d i+d j+d l=β at ti
    have e : d i+d j+d l=m+2*D := ti.trans ep.symm
    have t := has_top_slot hi e (cut i j ij) (cut j l jl) (cut l i li)
    have atTop {a} (h : d a=D) : I a=0 ∧ L a=0 := by
      have z : ¬(m<d a ∧ d a<D) := by grind only
      have z' : d a≠m := by grind only
      simp only [I,L,indic,z,z',ite_false, and_self]
    have mid {a b} (sum : d a+d b=m+D) (pos : 0<W a b) :
        p a*I a+p b*I b≤1-(L a+L b) :=
      mid_of_top md (lo a) (lo b) (hi a) (hi b) sum (face.signs.occupied a b pos)
    refine ⟨nn,?_⟩
    change p i*I i+p j*I j+p l*I l≤1-(L i+L j+L l)
    rcases t with h|h|h
    · obtain ⟨u,v⟩ := atTop h; have p' := mid (a:=j) (b:=l) (by grind only) jl; grind only
    · obtain ⟨u,v⟩ := atTop h; have p' := mid (a:=l) (b:=i) (by grind only) li; grind only
    · obtain ⟨u,v⟩ := atTop h; have p' := mid (a:=i) (b:=j) (by grind only) ij; grind only
  have mono := weighted_le (fun i => Std.le_of_lt (hp i)) (f:=fun i => 4*(p i*I i))
    (g:=fun i => 1*I i+4*(p i*(p i*I i))) (fun i => by
      by_cases h : m<d i ∧ d i<D
      · have nonneg := OrderedRing.sq_nonneg (a:=1-2*p i)
        have e : I i=1 := ite_eq_left h
        rw [e]; grind only
      · simp only [I,indic,h,ite_false,Semiring.mul_zero,AddCommMonoid.zero_add]; exact Std.le_refl _)
  rw [mean_scale,lin_mean] at mono
  change 4*pay I≤1*mean μ I+4*pay (fun i => p i*I i) at mono
  change 4*(s-pay L)≤mean μ I; grind only

/-- Every top has a common bottom neighbor with a top of the opposite color.
The lower cut sign then fills exactly one of these two rows on every column of
positive price deficit. These are statements on the actual finite measure. -/
theorem topShoreBalances {μ d v : Mass n} {W : Kernel n R} {m D β s q : R}
    {k : Fin n → Bool} {b : Fin n} (hp : ∀ i, 0<μ i) (one : fsum μ=1)
    (box : Box W) (deg : degree μ W=d) (lo : ∀ i, m≤d i) (hi : ∀ i, d i≤D) (lb : d b=m)
    (cut : ∀ i j, 0<W i j → cutPairs d m D k i j)
    (tops : ∃ i j, d i=D ∧ d j=D ∧ k i≠k j) (large : 1/2<D) (half : density μ W=1/2)
    (qc : ∀ i, d i=m → v i=q) (bounds : ∀ i, 0≤v i ∧ v i≤q)
    (sg : PairSigns W (cutZeros W d m D k) v) (mr : MomentRows μ W β s v) :
    (∀ i, d i=D → ∃ z, d z=m ∧ 0<W i z) ∧
    (∀ i, d i=D → v i≤1-q) ∧ (1-q)*(D-1/2)=(3/2-β)*s ∧
    2*(D-1/2)≤mean μ (indic (fun i => d i=m)) ∧
    1/2-β*s-q*m=mean μ (fun i => MasterGlue.posPart (1-q-v i)) := by
  obtain ⟨a,z,da,dz,opp⟩ := tops
  have forbidden {i j} (di : d i=D) (high : m<d j) (same : k i=k j) : W i j=0 := by
    apply Std.le_antisymm _ (box i j).1; apply Std.not_lt.mp; intro pos
    rcases cut i j pos with small | diff
    · grind only
    · exact diff same
  have shared {i j} (di : d i=D) (dj : d j=D) (side : k i≠k j) :
      ∃ l, d l=m ∧ 0<W i l ∧ 0<W j l := by
    apply byContradiction; intro no
    have le l : W i l+W j l≤1 := by
      by_cases ip : 0<W i l
      · by_cases jp : 0<W j l
        · by_cases bot : d l=m
          · exact (no ⟨l,bot,ip,jp⟩).elim
          · have lt := Std.lt_of_le_of_ne (lo l) (Ne.symm bot)
            by_cases same : k i=k l
            · have h := forbidden di lt same; grind only
            · have matchj : k j=k l := by cases h₁ : k i <;> cases h₂ : k j <;> cases h₃ : k l <;>
                                            first | rfl | exact (side (h₁.trans h₂.symm)).elim
                                                        | exact (same (h₁.trans h₃.symm)).elim
              have h := forbidden dj lt matchj; grind only
        · have h := Std.not_lt.mp jp; have := (box i l).2; grind only
      · have h := Std.not_lt.mp ip; have := (box j l).2; grind only
    have h := weighted_le (fun l => Std.le_of_lt (hp l)) le
    rw [mean_plus,sum_one_mean one] at h
    change degree μ W i+degree μ W j≤1 at h; rw [deg,di,dj] at h; grind only
  have meets (i) (di : d i=D) : ∃ l, d l=m ∧ 0<W i l := by
    by_cases ka : k i=k a
    · obtain ⟨l,hl,e,_⟩ := shared di dz (fun h => opp (ka.symm.trans h))
      exact ⟨l,hl,e⟩
    · obtain ⟨l,hl,e,_⟩ := shared di da ka; exact ⟨l,hl,e⟩
  have cheap (i) (di : d i=D) : v i≤1-q := by
    obtain ⟨l,hl,pos⟩ := meets i di; have e := sg.occupied i l pos; rw [qc l hl] at e; grind only
  have other {i j} (di : d i=D) (diff : k i≠k j) (low : v j<q) : W i j=1 := by
    apply Std.le_antisymm (box i j).2; apply Std.not_lt.mp; intro nf
    have f := sg.nonfull i j ((allowed_cut box cut i j).2 (.inr diff)) nf
    have := cheap i di; grind only
  have pair (i) (hi : m<d i) : W a i+W z i≤1 ∧ (v i<q → W a i+W z i=1) := by
    by_cases e : k a=k i
    · have f := forbidden da hi e; have ub := (box z i).2
      refine ⟨by grind only,fun h => ?_⟩
      have g := other dz (fun h => opp (e.trans h.symm)) h; grind only
    · have f : k z=k i := by cases h₁ : k a <;> cases h₂ : k z <;> cases h₃ : k i <;>
                               first | rfl | exact (opp (h₁.trans h₂.symm)).elim
                                           | exact (e (h₁.trans h₃.symm)).elim
      have g := forbidden dz hi f; have ub := (box a i).2
      refine ⟨by grind only,fun h => ?_⟩; have t := other da e h; grind only
  have codeg := weighted_le (fun i => Std.le_of_lt (hp i)) (f:=fun i => W a i+W z i)
    (g:=fun i => 1+indic (fun j => d j=m) i) (fun i => by
      by_cases bot : d i=m
      · have h := (box a i).2; have h' := (box z i).2; simp only [indic,bot,ite_true]; grind only
      · have h := (pair i (Std.lt_of_le_of_ne (lo i) (Ne.symm bot))).1
        simpa only [indic,bot,ite_false,AddCommMonoid.add_zero] using h)
  rw [mean_plus,mean_plus,sum_one_mean one] at codeg
  change degree μ W a+degree μ W z≤_ at codeg; rw [deg,da,dz] at codeg
  let C := fun i => q-v i
  have sums i : W a i*C i+W z i*C i=C i := by
    by_cases eq : v i=q
    · simp only [C,eq]; grind only
    · have low := Std.lt_of_le_of_ne (bounds i).2 eq
      have bot : d i≠m := fun h => eq (qc i h)
      have h := (pair i (Std.lt_of_le_of_ne (lo i) (Ne.symm bot))).2 low
      have h' := congrArg (· * C i) h; change (W a i+W z i)*C i=1*C i at h'; grind only
  have payday i : mean μ (fun j => W i j*C j)=1/2-β*s-(1-q)*d i := by
    have e j : W i j*C j=(q-1)*W i j+1*(W i j*(1-v j)) := by dsimp only [C]; grind only
    rw [funext e,lin_mean]
    have rr := mr.rows i; rw [half] at rr
    change (q-1)*degree μ W i+1*rowCost μ W v i=_; rw [deg,rr]; grind only
  have cost : mean μ C=q-3*s := by
    have e i : C i=q*(1:R)+(-1)*v i := by dsimp only [C]; grind only
    rw [funext e,lin_mean,sum_one_mean one,mr.total]; grind only
  have balance := congrArg (mean μ) (funext sums)
  rw [mean_plus,payday,payday,da,dz,cost] at balance
  have bottom i : W b i*(1-q-v i)=MasterGlue.posPart (1-q-v i) :=
    (MasterGlue.s2_star_pointwise (v i) q (W b i) (box b i)
      (fun p => by have h := sg.occupied b i p; rwa [qc b lb] at h) (fun nf => by
        have le : d b+d i≤m+D := by rw [lb]; have := hi i; grind only
        have h := sg.nonfull b i ((allowed_cut box cut b i).2 (.inl le)) nf; rwa [qc b lb] at h)).2.2
  have bcost := congrArg (mean μ) (funext bottom)
  have exp i : W b i*(1-q-v i)=1*(W b i*(1-v i))+(-q)*W b i := by grind only
  rw [funext exp,lin_mean] at bcost
  change 1*rowCost μ W v b+(-q)*degree μ W b=_ at bcost
  rw [mr.rows,half,deg,lb] at bcost
  exact ⟨meets,cheap,by grind only,by grind only,by grind only⟩

private theorem pointwise_eq {μ f g : Mass n} (hp : ∀ i, 0<μ i) (le : ∀ i, f i≤g i)
    (eq : mean μ f=mean μ g) (i : Fin n) : f i=g i := by
  have nn j : 0≤μ j*(g j-f j) := OrderedRing.mul_nonneg (Std.le_of_lt (hp j)) (by have := le j; grind only)
  have zero : fsum (fun j => μ j*(g j-f j))=0 := by
    have e : fsum (fun j => μ j*(g j-f j))=mean μ g-mean μ f := by
      unfold mean; rw [←fsum_sub]; exact fsum_congr fun _ => by grind only
    rw [e,eq]; grind only
  have z := (fsum_eq_zero_iff nn).mp zero i
  apply Std.le_antisymm (le i); apply Std.not_lt.mp; intro lt
  have p := OrderedRing.mul_pos (hp i) (by grind only : 0<g i-f i); grind only

/-- Compare two different multipliers by the exact payments on the same
saturated shore. No equality of their pointwise prices is assumed. -/
theorem saturatedBottomCompare {μ d v p : Mass n} {W : Kernel n R} {m D β s q : R}
    {k : Fin n → Bool} (side : Bool) (hp : ∀ i, 0<μ i) (box : Box W) (deg : degree μ W=d)
    (lo : ∀ i, m≤d i)
    (bottomRow : ∀ i j, d i=m → d j=m → W i=W j) (sym : Symmetric W)
    (cut : ∀ i j, 0<W i j → cutPairs d m D k i j)
    (tops : ∃ i j, d i=D ∧ d j=D ∧ k i≠k j)
    (meets : ∀ i, d i=D → ∃ j, d j=m ∧ 0<W i j)
    (cheap : ∀ i, d i=D → v i≤1-q) (qc : ∀ i, d i=m → v i=q) (ceiling : ∀ i, v i≤q)
    (sg : PairSigns W (cutZeros W d m D k) v) (os : ∀ i j, 0<W i j → p i+p j≤1)
    (mv : MomentRows μ W β s v) (mp : MomentRows μ W β s p)
    (small : mean μ (fun i => indic (fun j => d j=m) i+shoreExterior d m k side i)=D)
    (big : D<mean μ (fun i => indic (fun j => d j=m) i+shoreExterior d m k (!side) i))
    (sv : mean μ (fun i => v i*shoreTop d D k side i)+mean μ (fun i => v i*shoreExterior d m k side i)=2*s)
    (sp : mean μ (fun i => p i*shoreTop d D k side i)+mean μ (fun i => p i*shoreExterior d m k side i)=2*s) :
    mean μ (fun i => p i*indic (fun j => d j=m) i)≤q*mean μ (indic (fun j => d j=m)) := by
  let L := indic (fun i => d i=m)
  let E := shoreExterior d m k side
  let H := shoreTop d D k side
  let T := fun i => L i+E i
  let pay := fun (f g : Mass n) => mean μ (fun i => f i*g i)
  have ext i (bot : d i=m) (side' : Bool) : shoreExterior d m k side' i=0 := by
    have h : ¬m<d i := by grind only
    simp only [shoreExterior,indic,h,false_and,ite_false]
  obtain ⟨a,z,da,dz,opp⟩ := tops
  have has : ∃ h, d h=D ∧ k h≠side := by
    by_cases h : k a=side
    · exact ⟨z,dz,fun hz => opp (h.trans hz.symm)⟩
    · exact ⟨a,da,h⟩
  obtain ⟨h,dh,sideH⟩ := has
  have dom i : W h i≤T i := by
    by_cases bot : d i=m
    · simpa only [T,L,indic,bot,ext i bot,ite_true,AddCommMonoid.add_zero,E] using (box h i).2
    · have lt := Std.lt_of_le_of_ne (lo i) (Ne.symm bot)
      by_cases ok : k i=side
      · simpa only [T,L,E,shoreExterior,indic,bot,lt,ok,ite_false,ite_true,true_and,AddCommMonoid.zero_add]
          using (box h i).2
      · have same : k h=k i := by cases h₁ : k h <;> cases h₂ : k i <;> cases h₃ : side <;>
                                  first | rfl | exact (sideH (h₁.trans h₃.symm)).elim
                                              | exact (ok (h₂.trans h₃.symm)).elim
        have zero : W h i≤0 := by
          apply Std.not_lt.mp; intro e; rcases cut h i e with sum | diff
          · grind only
          · exact diff same
        simpa only [T,L,E,shoreExterior,indic,bot,ok,lt,true_and,ite_false,AddCommMonoid.zero_add] using zero
  have full : W h=T := funext (pointwise_eq hp dom (((congrFun deg h).trans dh).trans small.symm))
  have roweq (f : Mass n) (mom : MomentRows μ W β s f) :
      pay f L+pay f E=D-(density μ W-β*s) := by
    have eq := kernel_price μ f W h; rw [mom.rows,deg,dh,full] at eq
    have e i : T i*f i=f i*L i+f i*E i := by dsimp only [T]; grind only
    have split := (congrArg (mean μ) (funext e)).trans (mean_plus μ _ _)
    exact split.symm.trans eq
  have vbot : pay v L=q*mean μ L := by
    have e i : v i*L i=q*L i := by
      by_cases li : d i=m
      · rw [qc i li]
      · simp only [L,indic,li,ite_false,Semiring.mul_zero]
    exact (congrArg (mean μ) (funext e)).trans (mean_scale μ q L)
  have priced i (di : d i=D) (si : k i=side) : v i=1-q := by
    apply Std.le_antisymm (cheap i di); apply Std.not_lt.mp; intro bad
    have entire (j) (allow : cutPairs d m D k i j) : W i j=1 := by
      apply Std.le_antisymm (box i j).2; apply Std.not_lt.mp; intro nf
      have lower := sg.nonfull i j ((allowed_cut box cut i j).2 allow) nf
      have := ceiling j; grind only
    have le j : L j+shoreExterior d m k (!side) j≤W i j := by
      by_cases bot : d j=m
      · have e := entire j (.inl (by rw [di,bot]; grind only))
        rw [ext j bot]; simp only [L,indic,bot,ite_true,AddCommMonoid.add_zero,e]; exact Std.le_refl _
      · have lt := Std.lt_of_le_of_ne (lo j) (Ne.symm bot)
        by_cases ok : k j=(!side)
        · have dif : k i≠k j := by rw [si,ok]; cases side <;> decide
          have e := entire j (.inr dif)
          simp only [L,shoreExterior,indic,bot,lt,ok,true_and,ite_false,ite_true,AddCommMonoid.zero_add,e]
          exact Std.le_refl _
        · simpa only [L,shoreExterior,indic,bot,lt,ok,true_and,ite_false,AddCommMonoid.zero_add] using (box i j).1
    have h' := weighted_le (fun j => Std.le_of_lt (hp j)) le
    change (mean μ (fun j => L j+shoreExterior d m k (!side) j))≤degree μ W i at h'
    rw [deg,di] at h'; exact (Std.not_lt_of_ge h') big
  have rv := roweq v mv; have rp := roweq p mp
  change pay v H+pay v E=2*s at sv; change pay p H+pay p E=2*s at sp
  change pay p L≤q*mean μ L
  apply Std.not_lt.mp; intro over
  have cheaper i (di : d i=D) : p i≤1-q := by
    obtain ⟨u,bu,hit⟩ := meets i di
    have le j : p j*L j≤(1-p i)*L j := by
      by_cases lj : d j=m
      · have e : W i j=W i u := (sym i j).trans ((congrFun (bottomRow j u lj bu) i).trans (sym u i))
        have pair := os i j (e ▸ hit)
        simp only [L,indic,lj,ite_true,Semiring.mul_one]; grind only
      · simp only [L,indic,lj,ite_false,Semiring.mul_zero]; exact Std.le_refl _
    have ol := weighted_le (fun j => Std.le_of_lt (hp j)) le
    rw [mean_scale] at ol
    have nonneg : 0≤mean μ L := fsum_nonneg fun j => OrderedRing.mul_nonneg (Std.le_of_lt (hp j))
      (by dsimp only [L,indic]; split <;> grind only)
    apply Std.not_lt.mp; intro bad
    have h := OrderedRing.mul_le_mul_of_nonneg_right (by grind only : 1-p i≤q) nonneg
    change pay p L≤(1-p i)*mean μ L at ol; grind only
  have ph : pay p H≤pay v H := weighted_le (fun i => Std.le_of_lt (hp i)) (fun i => by
    by_cases hit : d i=D ∧ k i=side
    · have e : H i=1 := ite_eq_left hit
      rw [e,Semiring.mul_one,Semiring.mul_one,priced i hit.1 hit.2]; exact cheaper i hit.1
    · simp only [H,shoreTop,indic,hit,ite_false,Semiring.mul_zero]; exact Std.le_refl _)
  grind only

namespace SupportData

theorem averagingRoom {N : Nat} {β B : R} {Y : Step N} (s : SupportData β B Y)
    (cap : β≤183/125) :
    s.profile.m+1≤β ∧ 2*s.profile.m+s.profile.D≤β ∧ β≠3*density s.mass s.kernel := by
  have pos := Std.lt_of_lt_of_le s.charge.1 s.charge.2.1
  have h := faceKKT_opposite_unconditional s.hn s.pos s.best.1.1.2 s.best.1.2 s.face pos
    (Std.le_of_eq s.half.symm) (by grind only)
  have t := faceKKT_twoBottom_unconditional s.hn s.pos s.best.1.1.2 s.best.1.2 s.face pos
    (Std.le_of_eq s.half.symm) cap
  change minDeg s.hn s.mass s.kernel+1≤β ∧
    2*minDeg s.hn s.mass s.kernel+maxDeg s.hn s.mass s.kernel≤β ∧ _
  exact ⟨by grind only,Std.le_of_lt t,by rw [s.half]; grind only⟩

/-- Fresh prices, top pairs, the balance and the bottom gap, for every global
cut of the fixed support. Neither bottom twins nor shore saturation are inputs. -/
theorem freshEndpoint {N : Nat} {β B y : R} {Y : Step N} (s : SupportData β B Y)
    (ctx : MasterGlue.MasterContext s.profile y) (endp : MasterGlue.Endpoint s.profile)
    (k : s.profile.Cut) (cut : s.profile.globalCut k) :
    let x := s.profile
    let L := fun i => x.degree i=x.m
    let V := twinKernel s.mass L s.kernel
    ∃ (v : Mass s.size) (q : R) (w : List (R × Triple s.size)), 0<q ∧ q<1 ∧
      (∀ i, L i → v i=q) ∧ (∀ i, 0≤v i ∧ v i≤q) ∧ PairSigns V (cutZeros V x.degree x.m x.D k.val) v ∧
      MomentRows s.mass V β x.s v ∧ MomentRows s.mass s.kernel β x.s v ∧
      totalMarkedMass w=x.s ∧ (∀ z ∈ w, 0≤z.1 ∧ WeakVariation.TightOn s.mass V β
        (cutZeros V x.degree x.m x.D k.val) z.2) ∧
      (∀ f : Mass s.size, (∀ i j, L i → L j → f i=f j) →
        mean s.mass (fun i => v i*f i)=atoms w (fun t => slots t f)) ∧
      (∃ i j, x.degree i=x.D ∧ x.degree j=x.D ∧ k.val i≠k.val j) ∧
      (∀ i, x.degree i=x.D → ∃ j, L j ∧ 0<V i j) ∧
      (∀ i, x.degree i=x.D → v i≤1-q) ∧ (1-q)*(x.D-1/2)=(3/2-β)*x.s ∧
      2*(x.D-1/2)≤mean s.mass (indic L) ∧ x.c-q*x.m=mean s.mass (fun i => MasterGlue.posPart (1-q-v i)) := by
  let x := s.profile
  let d := degree s.mass s.kernel
  let L := fun i => d i=x.m
  let V := twinKernel s.mass L s.kernel
  let b := botAnchor s.hn s.mass s.kernel
  have lb : L b := rfl
  have hi i : d i≤x.D := le_argMax s.hn d i
  have lo i : x.m≤d i := argMin_le s.hn d i
  have ep : x.m+2*x.D=β := by
    have h := endp.2; change β-x.m-x.D=x.D at h; grind only
  have gap : x.m<x.D := by have a := endp.1; have e := endp.2; exact e ▸ a
  have cut' (i j) (pos : 0<s.kernel i j) (high : x.m+x.D<d i+d j) : k.val i≠k.val j :=
    cut i j ⟨pos,high⟩
  have beta : 0<β := by have h := ctx.above; change 263/182<β at h; grind only
  obtain ⟨room,two,sep⟩ := s.averagingRoom ctx.masterHi
  obtain ⟨v,q,qc,bounds,sg,mr,old,w,sz,hs,tests⟩ :=
    freshCutKKT s.pos s.best beta lo hi (b:=b) lb room two ep cut' s.moments sep
  have deg : degree s.mass V=d := twinKernel_degree (L:=L) (m:=x.m) s.pos ⟨b,lb⟩ s.kernel (fun _ h => h)
  have ρ : density s.mass V=1/2 := (congrArg (mean s.mass) deg).trans s.half
  have sp : 0<x.s := Std.lt_of_lt_of_le s.charge.1 s.charge.2.1
  have vbox : Box V := twinKernel_box s.pos ⟨b,lb⟩ s.best.1.2.2.1
  have posCut (i j) (p : 0<V i j) : cutPairs d x.m x.D k.val i j := all_cut_pairs hi cut' i j p
  have qp : 0<q := by
    have ub := weighted_le (fun i => Std.le_of_lt (s.pos i)) (fun i => (bounds i).2)
    rw [sum_one_mean s.best.1.1.2,mr.total] at ub
    change 3*x.s≤q at ub; grind only
  have tops := bottom_mark_gives_tops s.pos hi vbox deg posCut ep gap (b:=b) lb qp qc
    (fun z hz => (hs z hz).2) (tests (indic L) (by
      intro i j li lj
      have a : indic L i=1 := ite_eq_left (show L i from li)
      have c : indic L j=1 := ite_eq_left (show L j from lj)
      exact a.trans c.symm))
  have large : 1/2<x.D := (faceKKT_minDeg_lt_half_lt_maxDeg s.hn s.pos s.best.1.1.2 s.best.1.2.2.1
    s.face sp (Std.le_of_eq s.half.symm) (by have h := ctx.masterHi; change β≤183/125 at h; grind only)).2
  obtain ⟨meets,cheap,bal,codeg,gam⟩ := topShoreBalances s.pos s.best.1.1.2 vbox deg lo hi
    (b:=b) lb posCut tops large ρ qc bounds sg mr
  have small : q<1 := by
    have cap := ctx.masterHi; change β≤183/125 at cap
    have pos := OrderedRing.mul_pos (by grind only : 0<3/2-β) sp
    change (1-q)*(x.D-1/2)=(3/2-β)*x.s at bal
    apply Std.not_le.mp; intro ge
    have h := OrderedRing.mul_le_mul_of_nonneg_right (by grind only : 1-q≤0) (by grind only : 0≤x.D-1/2)
    grind only
  exact ⟨v,q,w,qp,small,qc,bounds,sg,mr,old,sz,hs,tests,tops,meets,cheap,bal,codeg,gam⟩

private theorem eligible {m u : R} (le : m≤u) (k s : Bool) :
    (@ite R (u=m) (propDecidable _) 1 0)+(@ite R (m<u ∧ k=(!s)) (propDecidable _) 1 0)=
      (if m<u ∧ k=s then 0 else 1) := by
  by_cases e : u=m
  · have no : ¬m<u := by grind only
    rw [ite_eq_left e,ite_eq_right (fun h => no h.1),ite_eq_right (fun h => no h.1)]; grind only
  · have lt := Std.lt_of_le_of_ne le (Ne.symm e)
    rw [ite_eq_right e]; cases k <;> cases s <;> simp [lt] <;> grind only

/-- The measured middle inequality is obtained from the occupied table
on the averaged kernel and then compared with the genuinely fresh bottom
payment on the specified saturated cut. -/
theorem freshCutBills_from_halfSupport {N : Nat} {β B y : R} {Y : Step N} (s : SupportData β B Y)
    (ctx : MasterGlue.MasterContext s.profile y) (endp : MasterGlue.Endpoint s.profile)
    (k : s.profile.Cut) (cut : s.profile.globalCut k) (saturated : MasterGlue.Saturated s.profile k) :
    let x := s.profile
    ∃ A, NonStrip.FreshCutBills x A (mean s.mass (indic (fun i => x.degree i=x.m)))
      (mean s.mass (indic (fun i => x.degree i=x.D))) := by
  let x := s.profile
  let d := degree s.mass s.kernel
  let L := indic (fun i => d i=x.m)
  let H := indic (fun i => d i=x.D)
  let I := indic (fun i => x.m<d i ∧ d i<x.D)
  let V := twinKernel s.mass (fun i => d i=x.m) s.kernel
  let μ := s.mass
  let b := botAnchor s.hn μ s.kernel
  have lb : d b=x.m := rfl
  have lo i : x.m≤d i := argMin_le s.hn d i
  have hi i : d i≤x.D := le_argMax s.hn d i
  have ep : x.m+2*x.D=β := by have e := endp.2; change β-x.m-x.D=x.D at e; grind only
  have md : x.m<x.D := endp.2 ▸ endp.1
  have cut' (i j) (pos : 0<s.kernel i j) (high : x.m+x.D<d i+d j) : k.val i≠k.val j :=
    cut i j ⟨pos,high⟩
  obtain ⟨room,two,sep⟩ := s.averagingRoom ctx.masterHi
  obtain ⟨best,deg,rho⟩ := twinKernel_jointMax s.pos s.best lo hi ⟨b,lb⟩ room two
  change JointMax β (μ,V) at best; change degree μ V=d at deg
  change density μ V=density μ s.kernel at rho
  have cutV (i j) (p : 0<V i j) : cutPairs d x.m x.D k.val i j := all_cut_pairs hi cut' i j p
  obtain ⟨v,q,w,qp,q1,qc,vb,sg,mv,_,sz,hs,tests,tops,touch,cheap,bal,cod,gam⟩ :=
    s.freshEndpoint ctx endp k cut
  obtain ⟨o,face,rows⟩ := joint_kkt best s.pos
  let p := price μ o
  have mo : MomentRows μ V β (totalMarkedMass o) p := ⟨face.balance,face.paid,rows⟩
  have os := marked_mass_unique best.1.2.1 (by rw [rho]; exact sep) mo mv
  have bo := occupiedMiddleBound s.pos face md ep (fun i => by rw [deg]; exact lo i)
    (fun i => by rw [deg]; exact hi i) (fun i j h => by rw [deg]; exact cutV i j h)
  change 4*(totalMarkedMass o-mean μ (fun i => p i*indic (fun j => degree μ V j=x.m) i))≤
    mean μ (indic (fun j => x.m<degree μ V j ∧ degree μ V j<x.D)) at bo
  rw [deg,os] at bo
  have sizes (t : Bool) : mean μ (fun i => L i+shoreExterior d x.m k.val (!t) i)=
      mean μ (fun i => if x.m<d i ∧ k.val i=t then 0 else 1) :=
    congrArg (mean μ) (funext fun i => by
      dsimp only [L,shoreExterior,indic]
      simpa only using eligible (lo i) (k.val i) t)
  have se : ∃ t : Bool, mean μ (fun i => L i+shoreExterior d x.m k.val t i)=x.D ∧
      x.D<mean μ (fun i => L i+shoreExterior d x.m k.val (!t) i) := by
    have a : mean μ (fun i => L i+shoreExterior d x.m k.val false i)=x.capacity₀ k := sizes true
    have c : mean μ (fun i => L i+shoreExterior d x.m k.val true i)=x.capacity₁ k := sizes false
    rcases saturated with ⟨eq,lt⟩|⟨eq,lt⟩
    · exact ⟨false,a.trans eq,Std.lt_of_lt_of_le lt (Std.le_of_eq c.symm)⟩
    · exact ⟨true,c.trans eq,Std.lt_of_lt_of_le lt (Std.le_of_eq a.symm)⟩
  obtain ⟨side,sm,big⟩ := se
  have wo (z) (hz : z∈o) : TriangleOn (cutPairs d x.m x.D k.val) z.2 ∧ slots z.2 d=x.m+2*x.D := by
    obtain ⟨_,⟨a,c,e⟩,ti⟩ := face.support z hz
    exact ⟨⟨cutV _ _ a,cutV _ _ c,cutV _ _ e⟩,(congrArg (slots z.2) deg).symm.trans (ti.trans ep.symm)⟩
  have wv (z) (hz : z∈w) : TriangleOn (cutPairs d x.m x.D k.val) z.2 ∧ slots z.2 d=x.m+2*x.D := by
    obtain ⟨_,⟨a,c,e⟩,ti⟩ := hs z hz
    have cv := allowed_cut best.1.2.2.1 cutV
    exact ⟨⟨(cv _ _).1 a,(cv _ _).1 c,(cv _ _).1 e⟩,(congrArg (slots z.2) deg).symm.trans (ti.trans ep.symm)⟩
  have sv := endpointShorePayment side md lo hi wv tests
  have spo := endpointShorePayment (v:=p) side md lo hi wo (fun f _ => marginal_test μ s.pos o f)
  rw [os] at mo spo; rw [sz] at sv
  have cmp := saturatedBottomCompare (W:=V) side s.pos best.1.2.2.1 deg lo
    (fun i j li lj => twinKernel_row (L:=fun u => d u=x.m) (μ:=μ) (W:=s.kernel) (i:=i) (j:=j) li lj)
    best.1.2.1 cutV tops touch cheap qc (fun i => (vb i).2)
    sg face.signs.occupied mv mo sm big sv spo
  have part (i) : I i+L i+H i=1 := by
    unfold I L H indic
    by_cases bot : d i=x.m
    · have nt : d i≠x.D := fun h => (Std.ne_of_lt md) (bot.symm.trans h)
      rw [ite_eq_right (by grind only : ¬(x.m<d i ∧ d i<x.D)),ite_eq_left bot,ite_eq_right nt]; grind only
    by_cases top : d i=x.D
    · rw [ite_eq_right (by grind only : ¬(x.m<d i ∧ d i<x.D)),ite_eq_right bot,ite_eq_left top]; grind only
    · rw [ite_eq_left ⟨Std.lt_of_le_of_ne (lo i) (Ne.symm bot),Std.lt_of_le_of_ne (hi i) top⟩,ite_eq_right bot,ite_eq_right top]
      grind only
  have part' := congrArg (mean μ) (funext part)
  rw [mean_plus,mean_plus,sum_one_mean s.best.1.1.2] at part'
  let A := 1-q
  have payH := endpointTopPayment md ep hi best.1.2.2.1 deg cutV qc (fun z hz => (hs z hz).2) tests
  rw [sz] at payH
  have g : 0≤x.c-q*x.m := by
    rw [gam]; apply fsum_nonneg; intro i; apply OrderedRing.mul_nonneg (Std.le_of_lt (s.pos i))
    change 0≤MasterGlue.posPart (1-q-v i); unfold MasterGlue.posPart; split; assumption; exact Std.le_refl _
  have zer (z : x.c-q*x.m=0) : A*mean μ H=x.s+q*mean μ L := by
    let f := fun i => MasterGlue.posPart (1-q-v i)
    have nn (i) : 0≤f i := by unfold f MasterGlue.posPart; split; assumption; exact Std.le_refl _
    have ez : mean μ (fun _ => 0)=mean μ f := by rw [sum_one_mean s.best.1.1.2]; exact z.symm.trans gam
    have pmin i : A≤v i := by
      have h := pointwise_eq s.pos nn ez i
      apply Std.not_lt.mp; intro low
      have pos : 0≤1-q-v i := by change v i<1-q at low; grind only
      change 0=MasterGlue.posPart (1-q-v i) at h; rw [MasterGlue.posPart,ite_eq_left pos] at h
      change v i<1-q at low; grind only
    have e i : v i*H i=A*H i := by
      by_cases hi : d i=x.D
      · rw [Std.le_antisymm (cheap i hi) (pmin i)]
      · simp only [H,indic,hi,ite_false,Semiring.mul_zero]
    exact ((congrArg (mean μ) (funext e)).trans (mean_scale μ A H)).symm.trans payH
  refine ⟨A,?_⟩
  have aq : 1-A=q := by dsimp only [A]; grind only
  change 0<A ∧ A≤1 ∧ A*(x.D-1/2)=(3/2-x.β)*x.s ∧ 2*(x.D-1/2)≤mean μ L ∧
    4*(x.s-(1-A)*mean μ L)≤1-mean μ L-mean μ H ∧ 0≤x.c-(1-A)*x.m ∧
    (x.c-(1-A)*x.m=0 → A*mean μ H=x.s+(1-A)*mean μ L)
  rw [aq]
  change 4*(x.s-mean μ (fun i => p i*L i))≤mean μ I at bo
  change mean μ (fun i => p i*L i)≤q*mean μ L at cmp
  exact ⟨by dsimp only [A]; grind only,by dsimp only [A]; grind only,bal,cod,by grind only,g,zer⟩

/-- The two measured contact tests split one exact moment. The proof uses
the fresh paid degree moment, not a purported equality of degree bands for
arbitrary multipliers. -/
theorem measuredShoreMoment {N : Nat} {β B : R} {Y : Step N} (s : SupportData β B Y)
    (k : s.profile.Cut) (side : Bool) (v : Mass s.size) (q : R)
    (qc : ∀ i, s.profile.degree i=s.profile.m → v i=q)
    (ub : ∀ i, v i≤q) (mr : MomentRows s.mass s.kernel β s.profile.s v)
    (ep : s.profile.m+2*s.profile.D=β) :
    let x := s.profile
    let Z := fun t i => NonStripPart3.shoreWeight x k t q v i
    let C := fun t i => (x.D-x.degree i)*Z t i
    mean s.mass (fun i => C side i+C (!side) i)=q*(x.D-1/2)-(x.D-x.m)*x.s ∧
      0≤mean s.mass (C side) ∧ 0≤mean s.mass (C (!side)) := by
  let x := s.profile
  let d := degree s.mass s.kernel
  let D := x.D
  let Z := fun (t : Bool) i => NonStripPart3.shoreWeight x k t q v i
  let C := fun t i => (D-d i)*Z t i
  have lo i : x.m≤d i := argMin_le s.hn d i
  have hi i : d i≤D := le_argMax s.hn d i
  have cf t i : C t i=(D-d i)*(if k.val i=t ∧ x.m<d i ∧ d i<D then q-v i else 0) := rfl
  have nn t i : 0≤C t i := by
    rw [cf]; apply OrderedRing.mul_nonneg (by have := hi i; grind only)
    split
    · have := ub i; grind only
    · exact Std.le_refl _
  have pair i : C side i+C (!side) i=(D-d i)*(q-v i) := by
    rw [cf,cf]
    by_cases b : d i=x.m
    · have nt : ¬x.m<d i := by grind only
      rw [ite_eq_right (fun h => nt h.2.1),ite_eq_right (fun h => nt h.2.1),qc i b]; grind only
    by_cases top : d i=D
    · rw [top]; grind only
    have mid : x.m<d i ∧ d i<D := ⟨Std.lt_of_le_of_ne (lo i) (Ne.symm b),Std.lt_of_le_of_ne (hi i) top⟩
    cases k.val i <;> cases side <;> simp [mid] <;> grind only
  have exp i : (D-d i)*(q-v i)=(D*q+(-q)*d i)+((-D)*v i+1*(v i*d i)) := by grind only
  have sum := (congrArg (mean s.mass) (funext pair)).trans (congrArg (mean s.mass) (funext exp))
  have pp : mean s.mass (fun i => v i*d i)=β*x.s := mr.paid
  rw [mean_plus s.mass (fun i => D*q+(-q)*d i) (fun i => (-D)*v i+1*(v i*d i)),
    mean_plus s.mass (fun _ => D*q) (fun i => (-q)*d i),sum_one_mean (μ:=s.mass) s.best.1.1.2,
    mean_scale s.mass (-q) d,lin_mean s.mass (-D) 1 v (fun i => v i*d i),mr.total,pp] at sum
  have avg : mean s.mass d=1/2 := s.half
  rw [avg] at sum
  change x.m+2*D=β at ep
  exact ⟨by change mean s.mass (fun i => C side i+C (!side) i)=q*(D-1/2)-(D-x.m)*x.s; grind only,
    fsum_nonneg (fun i => OrderedRing.mul_nonneg (Std.le_of_lt (s.pos i)) (nn side i)),
    fsum_nonneg (fun i => OrderedRing.mul_nonneg (Std.le_of_lt (s.pos i)) (nn (!side) i))⟩

/-- In the active range, rechoose the multiplier after compressing all bottom
cells to one. The new list pays exactly the old total, even if `β ≤ B` was
not part of the original existential support data. -/
theorem twinAverage_halfSupport {N : Nat} {β B : R} {Y : Step N} (s : SupportData β B Y)
    (cap : β≤183/125) :
    ∃ (Z : Step s.size) (u : SupportData β B Z),
      JointMax β Z ∧ degree Z.1 Z.2=degree s.mass s.kernel ∧
      BottomTwins u.hn u.mass u.kernel u.w ∧ totalMarkedMass u.w=totalMarkedMass s.w := by
  let μ := s.mass
  let W := s.kernel
  let b := botAnchor s.hn μ W
  let m := minDeg s.hn μ W
  let D := maxDeg s.hn μ W
  let d := degree μ W
  let L := fun i => d i=m
  let P := collapseMap L b
  let V := twinKernel μ L W
  let ν := pushMass μ P
  have lb : L b := rfl
  have lo (i) : m≤d i := argMin_le s.hn d i
  have hi (i) : d i≤D := le_argMax s.hn d i
  obtain ⟨room,two,sep⟩ := s.averagingRoom cap
  obtain ⟨bestV,deg,rho⟩ := twinKernel_jointMax s.pos s.best lo hi ⟨b,lb⟩ room two
  change JointMax β (μ,V) at bestV; change degree μ V=d at deg
  change density μ V=density μ W at rho
  have col i j : V i (P j)=V i j := collapse_col s.best.1.2.1 lb i j
  have row i j : V (P i) j=V i j := by
    have sym : Symmetric V := bestV.1.2.1
    exact (sym (P i) j).trans ((col j i).trans (sym j i))
  have dp i : d (P i)=d i := by
    by_cases li : L i
    · simp only [P,collapseMap,li,ite_true]; exact lb.trans li.symm
    · simp only [P,collapseMap,li,ite_false]
  have dν : degree ν V=d := by
    funext i; exact (pushMass_mean μ P (V i)).trans ((congrArg (mean μ) (funext (col i))).trans
      (congrFun deg i))
  have rhoν : density ν V=density μ W := by
    unfold density; rw [dν,pushMass_mean]; exact congrArg (mean μ) (funext dp)
  have nn (j) (i) : 0≤(if P i=j then μ i else 0) := by
    split; exact Std.le_of_lt (s.pos i); exact Std.le_refl _
  have hpν i : 0<ν (P i) := (fsum_pos_iff (nn _)).2 ⟨i,by simp only [ite_true]; exact s.pos i⟩
  have prob : Simplex ν := by
    refine ⟨fun j => fsum_nonneg (nn j),?_⟩
    have e := pushMass_mean μ P (fun _ => 1)
    rw [sum_const_mean,sum_const_mean,Semiring.one_mul,Semiring.one_mul] at e
    exact e.trans s.best.1.1.2
  have bestν : JointMax β (ν,V) := by
    refine ⟨⟨prob,bestV.1.2.1,bestV.1.2.2.1,fun t ht => ?_⟩,fun Z hZ =>
      Std.le_trans (s.best.2 Z hZ) (Std.le_of_eq rhoν.symm)⟩
    change slots t (degree ν V)≤β; rw [dν,←deg]; exact bestV.1.2.2.2 t ht
  obtain ⟨r,e,inj,sur,hp,bestU,halfU⟩ := restrict_maximizer (μ:=ν) (W:=V) bestν
  let η := fun i => ν (e i)
  let U := fun i j => V (e i) (e j)
  let J := fun i => ((sur (P i)).1 (hpν i)).choose
  have eJ i : e (J i)=P i := ((sur (P i)).1 (hpν i)).choose_spec
  have measure : pushMass μ J=η := by
    funext j; change (fsum fun i => if J i=j then μ i else 0)=fsum fun i => if P i=e j then μ i else 0
    apply fsum_congr; intro i
    have eq : J i=j ↔ P i=e j := ⟨fun h => (eJ i).symm.trans (congrArg e h),
      fun h => inj _ _ ((eJ i).trans h)⟩
    by_cases h : J i=j
    · simp only [h,eq.mp h,ite_true]
    · have off : P i≠e j := fun z => h (eq.mpr z)
      simp only [h,off,ite_false]
  have via (f : Mass r) : mean η f=mean μ (fun i => f (J i)) := by
    rw [←measure]; exact pushMass_mean μ J f
  have dU i : degree η U i=d (e i) := by
    unfold degree; rw [via]
    have pt j : U i (J j)=V (e i) j := by change V (e i) (e (J j))=_; rw [eJ,col]
    exact (congrArg (mean μ) (funext pt)).trans (congrFun deg _)
  have dJ i : degree η U (J i)=d i := (dU _).trans ((congrArg d (eJ i)).trans (dp i))
  have edgeJ i j : U (J i) (J j)=V i j := by change V (e (J i)) (e (J j))=_; rw [eJ,eJ,col,row]
  have hn : 0<r := pos_of_fsum_one bestU.1.1.2
  let a := botAnchor hn η U
  have least : minDeg hn η U=m := Std.le_antisymm
    (Std.le_trans (argMin_le hn (degree η U) (J b)) (Std.le_of_eq ((dJ b).trans lb)))
    (Std.le_trans (lo (e a)) (Std.le_of_eq (dU a).symm))
  have single {i} (h : degree η U i=minDeg hn η U) : e i=b :=
    collapse_pos_mem (μ:=μ) (L:=L) (hp i) ((dU i).symm.trans (h.trans least))
  obtain ⟨w,face,rows⟩ := joint_kkt bestU hp
  let v := fun i => price η w (J i)
  have equal (i) (li : L i) : v i=price η w (J b) := by
    apply congrArg (price η w); apply inj; rw [eJ,eJ]
    simp only [P,collapseMap,li,lb,ite_true]
  have fv (i j) (pos : 0<V i j) (nf : V i j<1) : v i+v j=1 :=
    face.signs.fractional (i:=J i) (j:=J j)
      (by change 0<U (J i) (J j); rw [edgeJ]; exact pos)
      (by change U (J i) (J j)<1; rw [edgeJ]; exact nf)
  have hrow := twinKernel_pull_rows s.pos s.best.1.2.2.1 (L:=L) ⟨b,lb⟩ (m:=m)
    (fun _ li => li) equal fv
  change rowCost μ V v=rowCost μ W v at hrow
  have mr : MomentRows μ W β (totalMarkedMass w) v := by
    constructor
    · exact (via _).symm.trans face.balance
    · have h := face.paid
      change mean η (fun i => price η w i*degree η U i)=_ at h
      rw [via] at h; simpa only [dJ] using h
    · intro i
      have h := rows (J i)
      change mean η (fun j => U (J i) j*(1-price η w j))=density η U-β*totalMarkedMass w at h
      rw [via] at h
      simp only [edgeJ] at h
      change rowCost μ V v i=density η U-β*totalMarkedMass w at h
      change density η U=density ν V at halfU
      rwa [hrow,halfU,rhoν] at h
  have mass := marked_mass_unique s.best.1.2.1 sep mr s.moments
  have half : density η U=1/2 := halfU.trans (rhoν.trans s.half)
  have small : ∃ i, degree η U i≤β/3 := by
    obtain ⟨i,h⟩ := s.low; exact ⟨J i,by rw [dJ]; exact h⟩
  let u : SupportData β B (ν,V) :=
    ⟨r,e,inj,sur,bestU,w,hp,half,small,face,fun i => (rows i).trans (congrArg (· - β*_) half),
      by rw [mass]; exact s.charge⟩
  refine ⟨(ν,V),u,bestν,dν,?_,mass⟩
  intro i h
  have ea := single (i:=a) rfl
  have ei := single (i:=i) h
  have eq := inj i a (ei.trans ea.symm)
  exact ⟨congrArg U eq,congrArg (price η w) eq⟩

/-- On a twin bottom the wing excess is precisely the exterior positive-part
integral; simply dropping its bottom deduction would change the score. -/
theorem wingExcess {N : Nat} {β B y : R} {Y : Step N} (s : SupportData β B Y)
    (ctx : MasterGlue.MasterContext s.profile y) (tw : BottomTwins s.hn s.mass s.kernel s.w)
    (zero : s.profile.r=0) (cost : 1/2<s.profile.star.q) :
    let x := s.profile
    let p := MarkedToLP.state x
    p.E=mean s.mass (fun i => if degree s.mass s.kernel i=x.m then 0
      else MasterGlue.posPart (x.star.p i-(1-x.star.q))) ∧ 0≤p.E := by
  let x := s.profile
  let p := MarkedToLP.state x
  let L := fun i => degree s.mass s.kernel i=x.m
  let q := x.star.q
  let ℓ := mean s.mass (fun i => if L i then 1 else 0)
  let outer := fun i => if L i then 0 else MasterGlue.posPart (x.star.p i-(1-q))
  have const i (li : L i) : x.star.p i=q := (tw i li).2
  have two := faceKKT_twoBottom_unconditional s.hn s.pos s.best.1.1.2 s.best.1.2 s.face
    (Std.lt_of_lt_of_le s.charge.1 s.charge.2.1) (Std.le_of_eq s.half.symm) ctx.masterHi
  have bottom := faceKKT_bottomPaid_eq_massU_add_massR s.hn s.pos s.face two
  change mean s.mass (fun i => if L i then x.star.p i else 0)=x.u+x.r at bottom
  have eq i : (if L i then x.star.p i else 0)=q*(if L i then 1 else 0)+0*outer i := by
    by_cases h : L i <;> simp only [h,ite_true,ite_false,Semiring.zero_mul,AddCommMonoid.add_zero,
      Semiring.mul_zero,Semiring.mul_one]; exact const i h
  rw [funext eq,lin_mean,zero] at bottom
  have b : p.b=q*ℓ := by change x.u=_; dsimp only [ℓ]; grind only
  have quotient : p.b/p.q=ℓ := by
    change p.b/q=ℓ; rw [b,Field.div_eq_mul_inv,CommSemiring.mul_comm q ℓ,Semiring.mul_assoc,
      Field.mul_inv_cancel (a:=q) (by change 1/2<q at cost; grind only),Semiring.mul_one]
  have pt i : MasterGlue.posPart (x.star.p i-(1-q))=
      (2*q-1)*(if L i then 1 else 0)+1*outer i := by
    by_cases h : L i
    · have hq : 0≤q-(1-q) := by change 1/2<q at cost; grind only
      simp only [const i h,h,outer,MasterGlue.posPart,hq,ite_true]; grind only
    · simp only [h,outer,ite_false,Semiring.mul_zero,Semiring.one_mul,AddCommMonoid.zero_add]
  have excess := ctx.star.excess
  change mean s.mass (fun i => MasterGlue.posPart (x.star.p i-(1-q)))=x.c-q*x.m+3*x.s-(1-q) at excess
  have splitEx := (congrArg (mean s.mass) (funext pt)).symm.trans excess
  rw [lin_mean] at splitEx
  have mp : p.m=x.m := by change 1/2-(3/2-x.β)-(x.D+x.t-1)=x.m; unfold MasterGlue.Profile.t; grind only
  have cp : p.c=x.c := by change 1/2-(3/2-(3/2-x.β))*x.s=1/2-x.β*x.s; grind only
  have E : p.E=mean s.mass outer := by
    unfold Leaf4RawBills.State.E; rw [quotient]
    unfold Leaf4RawBills.State.A Leaf4RawBills.State.Γ Leaf4RawBills.State.T
    rw [mp,cp]; change 3*x.s-(1-q)+(x.c-q*x.m)-(2*q-1)*ℓ=_
    dsimp only [ℓ]; grind only
  refine ⟨E,?_⟩; rw [E]
  apply fsum_nonneg; intro i; apply OrderedRing.mul_nonneg (Std.le_of_lt (s.pos i))
  unfold outer MasterGlue.posPart; split; exact Std.le_refl _; split
  · assumption
  · exact Std.le_refl _


private theorem offTopFloor {μ d v : Mass n} {W : Kernel n R} {m D q : R} {k : Fin n → Bool}
    (hp : ∀ i, 0<μ i) (box : Box W) (deg : degree μ W=d) (hi : ∀ i, d i≤D)
    (cut : ∀ i j, 0<W i j → cutPairs d m D k i j)
    (tops : ∃ a b, d a=D ∧ d b=D ∧ k a≠k b)
    (ub : ∀ i, v i≤q) (sg : PairSigns W (cutZeros W d m D k) v)
    (i : Fin n) (nontop : d i≠D) : 1-q≤v i := by
  apply Std.not_lt.mp; intro cheap
  obtain ⟨a,b,da,db,op⟩ := tops
  obtain ⟨h,dh,side⟩ : ∃ h, d h=D ∧ k h=k i := by
    by_cases same : k a=k i
    · exact ⟨a,da,same⟩
    · refine ⟨b,db,?_⟩
      cases hb : k b <;> cases ha : k a <;> cases h : k i
      all_goals first | rfl | exact (op (ha.trans hb.symm)).elim | exact (same (ha.trans h.symm)).elim
  have le j : W h j≤W i j := by
    by_cases e : 0<W h j
    · have good : cutPairs d m D k i j := by
        rcases cut h j e with sum | dif
        · exact .inl (by have a := hi i; grind only)
        · exact .inr (fun eq => dif (side.trans eq))
      have full : W i j=1 := by
        apply Std.le_antisymm (box i j).2; apply Std.not_lt.mp; intro nf
        have p := sg.nonfull i j ((allowed_cut box cut i j).2 good) nf
        have a := ub j; grind only
      rw [full]; exact (box h j).2
    · exact Std.le_trans (Std.not_lt.mp e) (box i j).1
  have e := weighted_le (fun j => Std.le_of_lt (hp j)) le
  change degree μ W h≤degree μ W i at e; rw [deg,dh] at e
  exact nontop (Std.le_antisymm (hi i) e)

theorem freshContactTotals {N : Nat} {β B y : R} {Y : Step N} (s : SupportData β B Y)
    (ctx : MasterGlue.MasterContext s.profile y) (endp : MasterGlue.Endpoint s.profile)
    (k : s.profile.Cut) (cut : s.profile.globalCut k) (side : Bool) :
    let x := s.profile
    let ℓ := mean s.mass (indic (fun i => x.degree i=x.m))
    let h := mean s.mass (indic (fun i => x.degree i=x.D))
    ∃ (q r : R) (v : Mass s.size), let A := 1-q; let d := 3/2-β
      let Z := fun t => mean s.mass (NonStripPart3.shoreWeight x k t q v)
      let C := fun t i => (x.D-x.degree i)*NonStripPart3.shoreWeight x k t q v i
      0<q ∧ q<1 ∧ (∀ i, 0≤v i ∧ v i≤q) ∧ (∀ i, x.degree i≠x.D → A≤v i) ∧
      x.s=A*r ∧ x.D-1/2=d*r ∧ A*h=x.s+q*ℓ+(x.c-q*x.m) ∧
      2*A*(Z side+Z (!side))=A*(q+(5*q-4)*r)-2*q*(d*(q+(1+q)*r)+(2*q-1)*ℓ) ∧
      mean s.mass (fun i => C side i+C (!side) i)=q*(x.D-1/2)-(x.D-x.m)*x.s ∧
      0≤mean s.mass (C side) ∧ 0≤mean s.mass (C (!side)) ∧ 3*x.s≤2*q-1 := by
  let x := s.profile
  let d := degree s.mass s.kernel
  let μ := s.mass
  let L := indic (fun i => d i=x.m)
  let H := indic (fun i => d i=x.D)
  let V := twinKernel μ (fun i => d i=x.m) s.kernel
  let ℓ := mean μ L
  let h := mean μ H
  have lo i : x.m≤d i := argMin_le s.hn d i
  have hi i : d i≤x.D := le_argMax s.hn d i
  have md : x.m<x.D := endp.2 ▸ endp.1
  have ep : x.m+2*x.D=β := by have e := endp.2; change β-x.m-x.D=x.D at e; grind only
  have cut' (i j) (pos : 0<s.kernel i j) (high : x.m+x.D<d i+d j) : k.val i≠k.val j := cut i j ⟨pos,high⟩
  obtain ⟨v,q,w,qp,q1,qc,vb,sg,_,old,sz,hs,tests,tops,_,cheap,bal,_,gam⟩ := s.freshEndpoint ctx endp k cut
  have lb : d (botAnchor s.hn μ s.kernel)=x.m := rfl
  have deg : degree μ V=d := twinKernel_degree (L:=fun i => d i=x.m) (m:=x.m) s.pos ⟨_,lb⟩ s.kernel
    (fun _ z => z)
  have box : Box V := twinKernel_box s.pos ⟨_,lb⟩ s.best.1.2.2.1
  have cutV (i j) (e : 0<V i j) : cutPairs d x.m x.D k.val i j := all_cut_pairs hi cut' i j e
  have floor := offTopFloor s.pos box deg hi cutV tops (fun i => (vb i).2) sg
  let A := 1-q
  let δ := 3/2-β
  let r := x.s/A
  let Z := fun t i => NonStripPart3.shoreWeight x k t q v i
  let Γ := x.c-q*x.m
  have ap : 0<A := by dsimp only [A]; grind only
  have sr : A*r=x.s := (CommSemiring.mul_comm A r).trans (Field.div_mul_cancel (Ne.symm (Std.ne_of_lt ap)))
  have scale : x.D-1/2=δ*r := by
    have eq : A*(x.D-1/2)=A*(δ*r) := by change A*(x.D-1/2)=δ*x.s at bal; rw [←sr] at bal; grind only
    have both := congrArg (A⁻¹*·) eq
    change A⁻¹*(A*(x.D-1/2))=A⁻¹*(A*(δ*r)) at both
    rwa [←Semiring.mul_assoc,←Semiring.mul_assoc,Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt ap)),
      Semiring.one_mul,Semiring.one_mul] at both
  have paid := endpointTopPayment md ep hi box deg cutV qc (fun z hz => (hs z hz).2) tests
  rw [sz] at paid
  change mean μ (fun i => v i*H i)=x.s+q*ℓ at paid
  have geq i : MasterGlue.posPart (A-v i)=A*H i+(-1)*(v i*H i) := by
    by_cases t : d i=x.D
    · have pos : 0≤A-v i := by have h := cheap i t; change v i≤A at h; grind only
      have e : H i=1 := ite_eq_left t
      rw [MasterGlue.posPart,ite_eq_left pos,e]; grind only
    · have e : H i=0 := ite_eq_right t
      have f : A≤v i := floor i t
      rw [e]; unfold MasterGlue.posPart; split <;> grind only
  have massH : A*h=x.s+q*ℓ+Γ := by
    change Γ=mean μ (fun i => MasterGlue.posPart (A-v i)) at gam
    have e := gam.trans (congrArg (mean μ) (funext geq)); rw [lin_mean,paid] at e
    change Γ=A*h+(-1)*(x.s+q*ℓ) at e; grind only
  have cZ t i : Z t i=(if k.val i=t ∧ x.m<d i ∧ d i<x.D then q-v i else 0) := rfl
  have zeq i : Z side i+Z (!side) i=(q-v i)+((-q)*H i+1*(v i*H i)) := by
    rw [cZ,cZ]
    by_cases b : d i=x.m
    · have nt : d i≠x.D := fun z => (Std.ne_of_lt md) (b.symm.trans z)
      have f : H i=0 := ite_eq_right nt
      have neg : ¬x.m<d i := by grind only
      rw [ite_eq_right (fun z => neg z.2.1),ite_eq_right (fun z => neg z.2.1),qc i b,f]; grind only
    by_cases t : d i=x.D
    · have f : H i=1 := ite_eq_left t
      have neg : ¬d i<x.D := by grind only
      rw [ite_eq_right (fun z => neg z.2.2),ite_eq_right (fun z => neg z.2.2),f]; grind only
    have f : H i=0 := ite_eq_right t
    have mid : x.m<d i ∧ d i<x.D := ⟨Std.lt_of_le_of_ne (lo i) (Ne.symm b),Std.lt_of_le_of_ne (hi i) t⟩
    rw [f]; cases k.val i <;> cases side <;> simp [mid] <;> grind only
  have qmin : mean μ (fun i => q-v i)=q-3*x.s := by
    have eq i : q-v i=q*(1:R)+(-1)*v i := by grind only
    rw [funext eq,lin_mean,sum_one_mean (μ:=μ) s.best.1.1.2,old.total]; grind only
  have ztot := congrArg (mean μ) (funext zeq)
  rw [mean_plus μ (Z side) (Z (!side)),mean_plus μ (fun i => q-v i) _,qmin,lin_mean,paid] at ztot
  change mean μ (Z side)+mean μ (Z (!side))=q-3*x.s+((-q)*h+1*(x.s+q*ℓ)) at ztot
  have formula : 2*A*(mean μ (Z side)+mean μ (Z (!side)))=
      A*(q+(5*q-4)*r)-2*q*(δ*(q+(1+q)*r)+(2*q-1)*ℓ) := by
    have Dform : x.D=1/2+δ*r := by grind only
    have mf : x.m=1/2-δ-2*δ*r := by dsimp only [δ] at *; grind only
    have cv : x.c=1/2-β*x.s := rfl
    calc
      _ = 2*A*(q-2*x.s+q*ℓ)-2*q*(A*h) := by rw [ztot]; grind only
      _ = _ := by rw [massH]; dsimp only [Γ]; rw [cv,mf,←sr]; dsimp only [A,δ]; grind only
  obtain ⟨moment,cU,cV⟩ := s.measuredShoreMoment k side v q qc (fun i => (vb i).2) old ep
  have momentPos : 0≤q*(x.D-1/2)-(x.D-x.m)*x.s := by
    let C := fun t i => (x.D-d i)*Z t i
    have a : 0≤mean μ (C side) := cU
    have b : 0≤mean μ (C (!side)) := cV
    have eq : mean μ (fun i => C side i+C (!side) i)=q*(x.D-1/2)-(x.D-x.m)*x.s := moment
    rw [mean_plus μ (C side) (C (!side))] at eq
    have paid' := OrderedAdd.add_le_add a b
    rw [AddCommMonoid.zero_add,eq] at paid'; exact paid'
  have large : 0<x.D-1/2 := by
    have up := ctx.masterHi; change β≤183/125 at up
    have e := (faceKKT_minDeg_lt_half_lt_maxDeg s.hn s.pos s.best.1.1.2 s.best.1.2.2.1 s.face
      (Std.lt_of_lt_of_le s.charge.1 s.charge.2.1) (Std.le_of_eq s.half.symm) (by grind only)).2
    change 1/2<x.D at e; grind only
  have bill : 3*x.s≤2*q-1 := by
    have eq : q*(x.D-1/2)-(x.D-x.m)*x.s=(x.D-1/2)*(2*q-1-3*x.s) := by
      change (1-q)*(x.D-1/2)=(3/2-β)*x.s at bal
      have ep' : x.m=β-2*x.D := by grind only
      rw [ep']; grind only
    rw [eq] at momentPos
    apply Std.not_lt.mp; intro bad
    have h := OrderedRing.mul_pos large (by grind only : 0< -(2*q-1-3*x.s)); grind only
  exact ⟨q,r,v,qp,q1,vb,floor,sr.symm,scale,massH,formula,moment,cU,cV,bill⟩

end SupportData

theorem twinAverage_on_halfSupport {β B : R} {Y : Step n} (half : HalfSupport β B Y)
    (cap : β≤183/125) :
    ∃ (s : SupportData β B Y) (Z : Step s.size) (u : SupportData β B Z),
      HalfSupport β B Z ∧ JointMax β Z ∧ degree Z.1 Z.2=degree s.mass s.kernel ∧
      BottomTwins u.hn u.mass u.kernel u.w ∧ totalMarkedMass u.w=totalMarkedMass s.w := by
  obtain ⟨s⟩ := SupportData.equivalence.mp half
  obtain ⟨Z,u,b,deg,tw,eq⟩ := s.twinAverage_halfSupport cap
  exact ⟨s,Z,u,SupportData.equivalence.mpr ⟨u⟩,b,deg,tw,eq⟩

/-- Select the original support witness before the caller chooses a cut. -/
theorem freshCutBills_on_halfSupport {β B : R} {Y : Step n} (half : HalfSupport β B Y) :
    ∃ s : SupportData β B Y, ∀ {y : R}, MasterGlue.MasterContext s.profile y →
      MasterGlue.Endpoint s.profile → ∀ k : s.profile.Cut, s.profile.globalCut k →
      MasterGlue.Saturated s.profile k → ∃ A, NonStrip.FreshCutBills s.profile A
        (mean s.mass (indic (fun i => s.profile.degree i=s.profile.m)))
        (mean s.mass (indic (fun i => s.profile.degree i=s.profile.D))) := by
  obtain ⟨s⟩ := SupportData.equivalence.mp half
  exact ⟨s,fun c e k h a => s.freshCutBills_from_halfSupport c e k h a⟩


end Erdos1033.HalfSupportToNonLeaf4VariationalBridge
