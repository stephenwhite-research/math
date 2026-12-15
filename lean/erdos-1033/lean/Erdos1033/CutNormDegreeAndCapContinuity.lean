import Erdos1033.RealRootWitness
import Erdos1033.MarkedGraphonToLeaf4Rows
import Erdos1033.Real1033Compactness

/-! Rectangle tests, triangle counts and the closed triangle-degree cap on
finite probability spaces. All constants are independent of the partition. -/

set_option autoImplicit false
set_option Elab.async false

noncomputable section
open Lean.Grind Classical
namespace Erdos1033.CutNormDegreeAndCapContinuity
open FiniteGraphToStarLaws

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F] {n : Nat}

abbrev Kernel (n : Nat) (F : Type) := Fin n → Fin n → F
abbrev Box (f : Fin n → F) (M : F) := ∀ i, 0 ≤ f i ∧ f i ≤ M
abbrev UnitKernel (U : Kernel n F) := ∀ i, Box (U i) 1
abbrev Probability (μ : Fin n → F) := (∀ i, 0 ≤ μ i) ∧ fsum μ = 1

def mag (x : F) : F := if 0 ≤ x then x else -x
def pos (x : F) : F := if 0 ≤ x then x else 0
def mean (μ f : Fin n → F) : F := fsum fun i => μ i * f i
def pairMean (μ : Fin n → F) (h : Kernel n F) : F := mean μ fun i => mean μ (h i)
def degree (μ : Fin n → F) (U : Kernel n F) (i : Fin n) : F := mean μ (U i)
def diff (U V : Kernel n F) : Kernel n F := fun i j => U i j - V i j
def bit (s : Fin n → Bool) (i : Fin n) : F := if s i then 1 else 0
def form (μ : Fin n → F) (D : Kernel n F) (a b : Fin n → F) : F :=
  pairMean μ fun i j => D i j * a i * b j
def rectangle (μ : Fin n → F) (D : Kernel n F) (s t : Fin n → Bool) : F :=
  form μ D (bit s) (bit t)

private theorem mag_iff {x r : F} : mag x ≤ r ↔ -r ≤ x ∧ x ≤ r := by
  unfold mag; split <;> grind only

private theorem mag_nn (x : F) : 0 ≤ mag x := by unfold mag; split <;> grind only

private theorem mag_bounds (x : F) : -(mag x) ≤ x ∧ x ≤ mag x :=
  mag_iff.mp (Std.le_refl _)

private theorem mag_plus {x y a b : F} (hx : mag x ≤ a) (hy : mag y ≤ b) :
    mag (x+y) ≤ a+b := by
  have := mag_iff.mp hx; have := mag_iff.mp hy; apply mag_iff.mpr; grind only

section Algebra
omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

private theorem mcongr (μ : Fin n → F) {f g : Fin n → F} (h : ∀ i, f i = g i) :
    mean μ f = mean μ g := fsum_congr fun i => by rw [h i]

private theorem madd (μ f g : Fin n → F) :
    mean μ (fun i => f i + g i) = mean μ f + mean μ g := by
  unfold mean; simp only [Semiring.left_distrib,fsum_add]

private theorem msub (μ f g : Fin n → F) :
    mean μ (fun i => f i - g i) = mean μ f - mean μ g := by
  unfold mean; rw [← fsum_sub]; apply fsum_congr; intro i; grind only

private theorem mscale (μ : Fin n → F) (a : F) (f : Fin n → F) :
    mean μ (fun i => a*f i) = a*mean μ f := by
  unfold mean; rw [← fsum_scale]; apply fsum_congr; intro i; grind only

end Algebra

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem mconst {μ : Fin n → F} (hm : Probability μ) (a : F) :
    mean μ (fun _ => a) = a := by
  unfold mean
  rw [fsum_congr (show ∀ i, μ i*a=a*μ i from fun i => by grind only),fsum_scale,hm.2,Semiring.mul_one]

private theorem mmono {μ f g : Fin n → F} (hm : ∀ i, 0 ≤ μ i) (h : ∀ i, f i ≤ g i) :
    mean μ f ≤ mean μ g := fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (hm i)

private theorem mbox {μ f : Fin n → F} {M : F} (hm : Probability μ) (h : Box f M) :
    0 ≤ mean μ f ∧ mean μ f ≤ M := by
  constructor
  · exact fsum_nonneg fun i => OrderedRing.mul_nonneg (hm.1 i) (h i).1
  · exact (mconst hm M) ▸ mmono hm.1 (fun i => (h i).2)

private theorem mrange {μ f : Fin n → F} {r : F} (hm : Probability μ)
    (h : ∀ i, mag (f i) ≤ r) : mag (mean μ f) ≤ r := by
  apply mag_iff.mpr
  constructor
  · exact (mconst hm (-r)) ▸ mmono hm.1 (fun i => (mag_iff.mp (h i)).1)
  · exact (mconst hm r) ▸ mmono hm.1 (fun i => (mag_iff.mp (h i)).2)

section Algebra
omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

private theorem pswap (μ : Fin n → F) (h : Kernel n F) :
    pairMean μ h = pairMean μ (fun j i => h i j) := by
  unfold pairMean mean
  simp only [← fsum_scale]
  rw [fsum_swap]
  apply fsum_congr; intro j; apply fsum_congr; intro i; grind only

private theorem pcongr (μ : Fin n → F) {a b : Kernel n F} (h : ∀ i j, a i j = b i j) :
    pairMean μ a = pairMean μ b := mcongr μ fun i => mcongr μ (h i)

private theorem padd (μ : Fin n → F) (a b : Kernel n F) :
    pairMean μ (fun i j => a i j + b i j) = pairMean μ a + pairMean μ b := by
  simp only [pairMean,madd]

end Algebra

private theorem bitMax_spec_aux (A B : F) :
    A ≤ (if A ≤ B then B else A) ∧ B ≤ (if A ≤ B then B else A) := by
  split <;> grind only

private def bitMax (k : Nat) : ((Fin k → Bool) → F) → F :=
  Nat.rec (motive := fun j => ((Fin j → Bool) → F) → F)
    (fun f => f (fun i => Fin.elim0 i))
    (fun _ recur f =>
      let a := recur (fun s => f (Fin.cases false s))
      let b := recur (fun s => f (Fin.cases true s))
      if a ≤ b then b else a) k

private theorem bitMax_spec (k : Nat) (f : (Fin k → Bool) → F) :
    (∀ s, f s ≤ bitMax k f) ∧ ∃ s, f s = bitMax k f := by
  induction k with
  | zero =>
    refine ⟨fun s => ?_, _,rfl⟩
    have eq : s = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
    rw [eq]; exact Std.le_refl _
  | succ k ih =>
    let g (b : Bool) (s : Fin k → Bool) := f (Fin.cases b s)
    have p := bitMax_spec_aux (bitMax k (g false)) (bitMax k (g true))
    change _ ∧ ∃ s, f s = (if bitMax k (g false) ≤ bitMax k (g true) then _ else _)
    constructor
    · intro s
      have eq : s = Fin.cases (s 0) (fun i => s i.succ) := by
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      calc f s = g (s 0) (fun i => s i.succ) := congrArg f eq
           _ ≤ bitMax k (g (s 0)) := (ih _).1 _
           _ ≤ _ := by cases s 0 <;> first | exact p.1 | exact p.2
    · split
      · obtain ⟨s,h⟩ := (ih (g true)).2; exact ⟨_,h⟩
      · obtain ⟨s,h⟩ := (ih (g false)).2; exact ⟨_,h⟩

/-- The actual maximum over both Boolean sides, including the empty side. -/
def cutNorm (μ : Fin n → F) (D : Kernel n F) : F :=
  bitMax n fun s => bitMax n fun t => mag (rectangle μ D s t)

theorem rectangle_le_cutNorm (μ : Fin n → F) (D : Kernel n F) (s t : Fin n → Bool) :
    mag (rectangle μ D s t) ≤ cutNorm μ D :=
  Std.le_trans ((bitMax_spec n (fun v => mag (rectangle μ D s v))).1 t)
    ((bitMax_spec n (fun u => bitMax n fun v => mag (rectangle μ D u v))).1 s)

theorem cutNorm_attained (μ : Fin n → F) (D : Kernel n F) :
    ∃ s t, mag (rectangle μ D s t) = cutNorm μ D := by
  obtain ⟨s,hs⟩ := (bitMax_spec n fun s => bitMax n fun t => mag (rectangle μ D s t)).2
  obtain ⟨t,ht⟩ := (bitMax_spec n fun t => mag (rectangle μ D s t)).2
  exact ⟨s,t,ht.trans hs⟩

private theorem cut_nn (μ : Fin n → F) (D : Kernel n F) : 0 ≤ cutNorm μ D :=
  Std.le_trans (mag_nn _) (rectangle_le_cutNorm μ D (fun _ => false) (fun _ => false))

private theorem linearBox {μ c a : Fin n → F} {A R : F} (hm : ∀ i, 0 ≤ μ i) (hA : 0 ≤ A)
    (ha : Box a A) (h : ∀ s, mag (mean μ (fun i => bit s i * c i)) ≤ R) :
    mag (mean μ (fun i => a i*c i)) ≤ A*R := by
  let s (i : Fin n) : Bool := decide (0 ≤ c i)
  let t (i : Fin n) : Bool := !(s i)
  have bounds (i : Fin n) :
      A*(bit t i*c i) ≤ a i*c i ∧ a i*c i ≤ A*(bit s i*c i) := by
    obtain ⟨h0,h1⟩ := ha i
    by_cases hc : 0 ≤ c i
    · have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 hc
      have h3 := OrderedRing.mul_nonneg h0 hc
      simp [s,t,bit,hc]; grind only
    · have hc' : 0 ≤ -c i := by grind only
      have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 hc'
      have h3 := OrderedRing.mul_nonneg h0 hc'
      simp [s,t,bit,hc]; grind only
  have lo := mmono hm fun i => (bounds i).1
  have hi := mmono hm fun i => (bounds i).2
  rw [mscale] at lo hi
  have q := OrderedRing.mul_le_mul_of_nonneg_left (mag_iff.mp (h t)).1 hA
  have r := OrderedRing.mul_le_mul_of_nonneg_left (mag_iff.mp (h s)).2 hA
  apply mag_iff.mpr; grind only

section Algebra
omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

private theorem form_row (μ : Fin n → F) (D : Kernel n F) (a b : Fin n → F) :
    form μ D a b = mean μ (fun i => a i * mean μ (fun j => D i j*b j)) := by
  apply mcongr; intro i; rw [← mscale]; apply mcongr; intro j; grind only

private theorem form_col (μ : Fin n → F) (D : Kernel n F) (a b : Fin n → F) :
    form μ D a b = mean μ (fun j => b j * mean μ (fun i => D i j*a i)) := by
  unfold form; rw [pswap]; apply mcongr; intro j
  rw [← mscale]; apply mcongr; intro i; grind only

end Algebra

/-- Both tests may be fractional. Rounding each according to the sign of
its row or column works for either sign of the discrepancy. -/
theorem fractional_cut {μ : Fin n → F} (hm : ∀ i, 0 ≤ μ i) (D : Kernel n F)
    {a b : Fin n → F} {A B : F} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : Box a A) (hb : Box b B) :
    mag (form μ D a b) ≤ A*(B*cutNorm μ D) := by
  rw [form_row]; apply linearBox hm hA ha; intro s
  rw [← form_row,form_col]; apply linearBox hm hB hb; intro t
  rw [← form_col]; exact rectangle_le_cutNorm μ D s t

theorem degree_L1 (μ : Fin n → F) (U V : Kernel n F) :
    mean μ (fun i => mag (degree μ U i-degree μ V i)) ≤ 2*cutNorm μ (diff U V) := by
  let d (i : Fin n) := degree μ U i - degree μ V i
  let s (i : Fin n) : Bool := decide (0 ≤ d i)
  let t (i : Fin n) : Bool := !(s i)
  have row (i : Fin n) : mean μ (fun j => diff U V i j * bit (F := F) (fun _ => true) j) = d i := by
    simp only [bit,ite_true,Semiring.mul_one,diff,d,degree,msub]
  have eq (b : Fin n → Bool) :
      rectangle μ (diff U V) b (fun _ => true) = mean μ (fun i => bit b i*d i) := by
    unfold rectangle; rw [form_row]; exact mcongr μ fun i => by rw [row]
  have hp := (mag_iff.mp (rectangle_le_cutNorm μ (diff U V) s (fun _ => true))).2
  have hn := (mag_iff.mp (rectangle_le_cutNorm μ (diff U V) t (fun _ => true))).1
  rw [eq] at hp hn
  change mean μ (fun i => mag (d i)) ≤ _
  have splitD (i : Fin n) : mag (d i) = bit s i*d i-bit t i*d i := by
    by_cases h : 0 ≤ d i <;> simp [mag,bit,s,t,h] <;> grind only
  rw [mcongr μ splitD,msub]; grind only

abbrev Triple (n : Nat) (F : Type) := Fin n → Fin n → Fin n → F
def tripleMean (μ : Fin n → F) (h : Triple n F) : F :=
  mean μ fun i => pairMean μ (h i)
private def rot (g : Triple n F) : Triple n F := fun i j k => g j k i
def triangle (U : Kernel n F) (i j k : Fin n) : F := U i j*U j k*U k i
def triangleTest (μ : Fin n → F) (U : Kernel n F) (g : Triple n F) : F :=
  tripleMean μ fun i j k => triangle U i j k*g i j k

section TripleAlgebra
omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

private theorem tcongr (μ : Fin n → F) {g h : Triple n F} (eq : ∀ i j k, g i j k = h i j k) :
    tripleMean μ g = tripleMean μ h := mcongr μ fun i => pcongr μ (eq i)

private theorem tadd (μ : Fin n → F) (g h : Triple n F) :
    tripleMean μ (fun i j k => g i j k + h i j k) = tripleMean μ g + tripleMean μ h := by
  simp only [tripleMean,pairMean,madd]

private theorem tsub (μ : Fin n → F) (g h : Triple n F) :
    tripleMean μ (fun i j k => g i j k - h i j k) = tripleMean μ g - tripleMean μ h := by
  simp only [tripleMean,pairMean,msub]

private theorem trot (μ : Fin n → F) (h : Triple n F) :
    tripleMean μ h = tripleMean μ (rot h) := by
  calc tripleMean μ h = mean μ (fun i => pairMean μ (fun k j => h i j k)) :=
         mcongr μ fun i => pswap μ (h i)
       _ = tripleMean μ (rot h) := pswap μ (fun i k => mean μ fun j => h i j k)

private def mixed (μ : Fin n → F) (g : Triple n F) (A B C : Kernel n F) : F :=
  tripleMean μ fun i j k => A i j*B j k*C k i*g i j k

private theorem mixed_rot (μ : Fin n → F) (g : Triple n F) (A B C : Kernel n F) :
    mixed μ g A B C = mixed μ (rot g) C A B := by
  unfold mixed; rw [trot]; apply tcongr; intro i j k; dsimp only [rot]; grind only

private theorem telescope (μ : Fin n → F) (U V : Kernel n F) (g : Triple n F) :
    triangleTest μ U g - triangleTest μ V g =
      mixed μ g (diff U V) U U + mixed μ g V (diff U V) U + mixed μ g V V (diff U V) := by
  unfold triangleTest mixed; rw [← tsub,← tadd,← tadd]
  apply tcongr; intro i j k; dsimp only [triangle,diff]; grind only

end TripleAlgebra

private theorem mul_box {a b A B : F} (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a*b ∧ a*b ≤ A*B :=
  ⟨OrderedRing.mul_nonneg ha.1 hb.1,
   Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right ha.2 hb.1)
     (OrderedRing.mul_le_mul_of_nonneg_left hb.2 (Std.le_trans ha.1 ha.2))⟩

private abbrev EdgeBound (μ : Fin n → F) (D : Kernel n F) (g : Triple n F) (R : F) :=
  ∀ k (a b : Fin n → F), Box a 1 → Box b 1 →
    mag (pairMean μ fun i j => D i j*a i*b j*g i j k) ≤ R

private theorem bound_mixed {μ : Fin n → F} (hm : Probability μ) {D B C : Kernel n F}
    {g : Triple n F} {R : F} (hb : UnitKernel B) (hc : UnitKernel C) (h : EdgeBound μ D g R) :
    mag (mixed μ g D B C) ≤ R := by
  unfold mixed; rw [trot]; apply mrange hm; intro k
  have eq : pairMean μ (rot (fun i j k => D i j*B j k*C k i*g i j k) k) =
      pairMean μ (fun i j => D i j*C k i*B j k*g i j k) := by
    apply pcongr; intro i j; dsimp only [rot]; grind only
  rw [eq]; exact h k _ _ (hc k) (fun j => hb j k)

private theorem three_edges {μ : Fin n → F} (hm : Probability μ) {U V : Kernel n F}
    (hu : UnitKernel U) (hv : UnitKernel V) {g : Triple n F} {R : F}
    (h₁ : EdgeBound μ (diff U V) g R) (h₂ : EdgeBound μ (diff U V) (rot (rot g)) R)
    (h₃ : EdgeBound μ (diff U V) (rot g) R) :
    mag (triangleTest μ U g - triangleTest μ V g) ≤ 3*R := by
  have a := bound_mixed hm hu hu h₁
  have b : mag (mixed μ g V (diff U V) U) ≤ R := by
    rw [mixed_rot μ g,mixed_rot μ (rot g)]; exact bound_mixed hm hu hv h₂
  have c : mag (mixed μ g V V (diff U V)) ≤ R := by
    rw [mixed_rot μ g]; exact bound_mixed hm hv hv h₃
  rw [telescope]; have q := mag_plus (mag_plus a b) c; grind only

private theorem product_edge {μ : Fin n → F} (hm : Probability μ) (D : Kernel n F)
    {a b c : Fin n → F} {A B C : F} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : Box a A) (hb : Box b B) (hc : Box c C) :
    EdgeBound μ D (fun i j k => a i*b j*c k) ((A*B*C)*cutNorm μ D) := by
  intro k u v hu hv
  let x (i : Fin n) := u i*a i
  let y (j : Fin n) := v j*b j*c k
  have hx : Box x A := fun i => by simpa only [Semiring.one_mul] using mul_box (hu i) (ha i)
  have hy : Box y (B*C) := fun j => by
    simpa only [Semiring.one_mul] using mul_box (mul_box (hv j) (hb j)) (hc k)
  have eq : pairMean μ (fun i j => D i j*u i*v j*(a i*b j*c k)) = form μ D x y := by
    apply pcongr; intro i j; dsimp only [x,y]; grind only
  rw [eq]
  have q := fractional_cut hm.1 D hA (OrderedRing.mul_nonneg hB hC) hx hy
  grind only

/-- Independently weighted slots, without any symmetry assumption on the kernels. -/
theorem product_triangle_counting {μ : Fin n → F} (hm : Probability μ) {U V : Kernel n F}
    (hu : UnitKernel U) (hv : UnitKernel V) {a b c : Fin n → F} {A B C : F}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (ha : Box a A) (hb : Box b B) (hc : Box c C) :
    mag (triangleTest μ U (fun i j k => a i*b j*c k) -
      triangleTest μ V (fun i j k => a i*b j*c k)) ≤ 3*((A*B*C)*cutNorm μ (diff U V)) := by
  apply three_edges hm hu hv (product_edge hm _ hA hB hC ha hb hc)
  · intro k u v h₁ h₂
    have q := product_edge hm (diff U V) hB hC hA hb hc ha k u v h₁ h₂
    have eq (i j : Fin n) : rot (rot (fun i j k => a i*b j*c k)) i j k = b i*c j*a k := by
      dsimp only [rot]; grind only
    simp only [eq]; grind only
  · intro k u v h₁ h₂
    have q := product_edge hm (diff U V) hC hA hB hc ha hb k u v h₁ h₂
    have eq (i j : Fin n) : rot (fun i j k => a i*b j*c k) i j k = c i*a j*b k := by
      dsimp only [rot]; grind only
    simp only [eq]; grind only

private theorem box_one : Box (n := n) (fun _ => (1 : F)) 1 := fun _ => ⟨by grind only,Std.le_refl _⟩

theorem weighted_triangle_counting {μ : Fin n → F} (hm : Probability μ) {U V : Kernel n F}
    (hu : UnitKernel U) (hv : UnitKernel V) {f : Fin n → F} {M : F} (hf : Box f M) :
    mag (triangleTest μ U (fun i _ _ => f i) - triangleTest μ V (fun i _ _ => f i)) ≤
      (3*M)*cutNorm μ (diff U V) := by
  have hM : 0 ≤ M := by
    by_cases hn : 0 < n
    · exact Std.le_trans (hf ⟨0,hn⟩).1 (hf ⟨0,hn⟩).2
    · have eq : n = 0 := by omega
      subst n
      have h := hm.2
      change (0 : F) = 1 at h
      grind only
  have q := product_triangle_counting hm hu hv hM (by grind only : (0:F) ≤ 1) (by grind only)
    hf box_one box_one
  simp only [Semiring.mul_one] at q; grind only

theorem triangle_counting {μ : Fin n → F} (hm : Probability μ) {U V : Kernel n F}
    (hu : UnitKernel U) (hv : UnitKernel V) :
    mag (tripleMean μ (triangle U) - tripleMean μ (triangle V)) ≤ 3*cutNorm μ (diff U V) := by
  have q := weighted_triangle_counting hm hu hv box_one
  simpa only [triangleTest,Semiring.mul_one] using q

private def clip (x b : F) : F := if x ≤ b then x else b

omit [Field F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem clip_low {x b : F} (h : x ≤ b) : clip x b = x := by simp [clip,h]
omit [Field F] [LT F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem clip_high {x b : F} (h : b ≤ x) : clip x b = b := by
  unfold clip; split <;> grind only

private theorem pos_nn (x : F) : 0 ≤ pos x := by unfold pos; split <;> grind only

private theorem pos_increment {a b : F} (hab : a ≤ b) :
    0 ≤ pos b-pos a ∧ pos b-pos a ≤ b-a := by
  unfold pos; split <;> split <;> grind only

private theorem pos_lip {a b R : F} (h : mag (a-b) ≤ R) : mag (pos a-pos b) ≤ R := by
  have q := mag_iff.mp h; have p := mag_nn (a-b); apply mag_iff.mpr
  unfold pos; split <;> split <;> grind only

private def band (μ : Fin n → F) (D : Kernel n F) (u v x : Fin n → F)
    (H : F → Fin n → F) (l r : F) : F :=
  pairMean μ fun i j => D i j*u i*v j*(H (clip (x i) r) j-H (clip (x i) l) j)

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem band_add (μ : Fin n → F) (D : Kernel n F) (u v x : Fin n → F)
    (H : F → Fin n → F) (l c r : F) :
    band μ D u v x H l r = band μ D u v x H l c + band μ D u v x H c r := by
  unfold band; rw [← padd]; apply pcongr; intro i j; grind only

/-- Split at actual row heights. With no interior height, an increment is
one product test; the lengths of the two child intervals add exactly. -/
private theorem band_bound {μ : Fin n → F} (hm : Probability μ) (D : Kernel n F)
    (u v x : Fin n → F) (hu : Box u 1) (hv : Box v 1) (H : F → Fin n → F)
    (inc : ∀ l r, l ≤ r → ∀ j, 0 ≤ H r j-H l j ∧ H r j-H l j ≤ r-l)
    (xs : List F) (l r : F) (lr : l ≤ r)
    (cover : ∀ i, l < x i → x i < r → x i ∈ xs) :
    mag (band μ D u v x H l r) ≤ (r-l)*cutNorm μ D := by
  induction xs generalizing l r with
  | nil =>
    let a (i : Fin n) := if r ≤ x i then u i else 0
    let b (j : Fin n) := v j*(H r j-H l j)
    have ha : Box a 1 := by
      intro i; unfold a; split
      · exact hu i
      · constructor <;> grind only
    have hb : Box b (r-l) := fun j => by
      simpa only [Semiring.one_mul] using mul_box (hv j) (inc l r lr j)
    have eq : band μ D u v x H l r = form μ D a b := by
      apply pcongr; intro i j
      by_cases q : r ≤ x i
      · simp only [clip_high q,clip_high (Std.le_trans lr q),a,b,ite_eq_left q]; grind only
      · have p : x i ≤ l := by
          apply Classical.byContradiction; intro hn
          have no := cover i (by grind only) (by grind only)
          exact List.not_mem_nil no
        simp only [clip_low p,clip_low (Std.le_trans p lr),a,b,ite_eq_right q]; grind only
    rw [eq]
    simpa only [Semiring.one_mul] using
      fractional_cut hm.1 D (by grind only : (0:F) ≤ 1) (by grind only : 0 ≤ r-l) ha hb
  | cons c xs ih =>
    by_cases h : l < c ∧ c < r
    · have h₁ := ih l c (Std.le_of_lt h.1) (by
        intro i hi hj
        rcases List.mem_cons.mp (cover i hi (Std.lt_trans hj h.2)) with eq | inside
        · grind only
        · exact inside)
      have h₂ := ih c r (Std.le_of_lt h.2) (by
        intro i hi hj
        rcases List.mem_cons.mp (cover i (Std.lt_trans h.1 hi) hj) with eq | inside
        · grind only
        · exact inside)
      rw [band_add μ D u v x H l c r]
      have total := mag_plus h₁ h₂
      grind only
    · apply ih l r lr; intro i hi hj
      rcases List.mem_cons.mp (cover i hi hj) with eq | inside
      · exact False.elim (h (eq ▸ And.intro hi hj))
      · exact inside

def score (d : Fin n → F) (β : F) : Triple n F :=
  fun i j k => pos (d i+d j+d k-β)

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem score_rot (d : Fin n → F) (β : F) : rot (score d β) = score d β := by
  funext i j k; unfold rot score; congr 1; grind only

private theorem hinge_edge {μ : Fin n → F} (hm : Probability μ) (D : Kernel n F)
    {d : Fin n → F} (hd : Box d 1) (β : F) :
    EdgeBound μ D (score d β) ((1+pos (2-β))*cutNorm μ D) := by
  intro k u v hu hv
  let H (z : F) (j : Fin n) := pos (z+d j+d k-β)
  have inc (l r : F) (lr : l ≤ r) (j : Fin n) :
      0 ≤ H r j-H l j ∧ H r j-H l j ≤ r-l := by
    have q := pos_increment (show l+d j+d k-β ≤ r+d j+d k-β by grind only)
    dsimp only [H]; grind only
  have layer := band_bound hm D u v d hu hv H inc ((List.finRange n).map d) 0 1
    (by grind only) (fun i _ _ => List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  let b (j : Fin n) := v j*H 0 j
  have hb : Box b (pos (2-β)) := by
    intro j
    have dj := (hd j).2; have dk := (hd k).2
    have mono := (pos_increment (show 0+d j+d k-β ≤ 2-β by grind only)).1
    have p : 0 ≤ H 0 j ∧ H 0 j ≤ pos (2-β) := ⟨pos_nn _,by dsimp only [H]; grind only⟩
    simpa only [b,Semiring.one_mul] using mul_box (hv j) p
  have base := fractional_cut hm.1 D (by grind only : (0:F) ≤ 1) (pos_nn (2-β)) hu hb
  have eq : pairMean μ (fun i j => D i j*u i*v j*score d β i j k) =
      band μ D u v d H 0 1 + form μ D u b := by
    unfold band form; rw [← padd]; apply pcongr; intro i j
    rw [clip_low (hd i).2,clip_high (hd i).1]; dsimp only [H,b,score]; grind only
  rw [eq]; have total := mag_plus layer base; grind only

/-- Unlike a product of vertex marks, a clipped degree sum needs the
finite layer decomposition above even after the third vertex is fixed. -/
theorem frozen_hinge_counting {μ : Fin n → F} (hm : Probability μ) {U V : Kernel n F}
    (hu : UnitKernel U) (hv : UnitKernel V) {d : Fin n → F} (hd : Box d 1) (β : F) :
    mag (triangleTest μ U (score d β) - triangleTest μ V (score d β)) ≤
      3*((1+pos (2-β))*cutNorm μ (diff U V)) := by
  have h := hinge_edge hm (diff U V) hd β
  apply three_edges hm hu hv h <;> simpa only [score_rot] using h

private theorem triangle_box {U : Kernel n F} (hu : UnitKernel U) (i j k : Fin n) :
    0 ≤ triangle U i j k ∧ triangle U i j k ≤ 1 := by
  simpa only [triangle,Semiring.one_mul] using mul_box (mul_box (hu i j) (hu j k)) (hu k i)

private theorem degree_box {μ : Fin n → F} (hm : Probability μ) {U : Kernel n F}
    (hu : UnitKernel U) : Box (degree μ U) 1 := fun i => mbox hm (hu i)

private theorem scale_contract {a x R : F} (ha : 0 ≤ a ∧ a ≤ 1) (hx : mag x ≤ R) :
    mag (a*x) ≤ R := by
  have hr := Std.le_trans (mag_nn x) hx
  have e := mag_iff.mp hx
  have l := OrderedRing.mul_le_mul_of_nonneg_left e.1 ha.1
  have r := OrderedRing.mul_le_mul_of_nonneg_left e.2 ha.1
  have t := OrderedRing.mul_le_mul_of_nonneg_right ha.2 hr
  apply mag_iff.mpr; grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem mneg (μ f : Fin n → F) : mean μ (fun i => -f i) = -mean μ f := by
  calc _ = mean μ (fun i => (-1)*f i) := mcongr μ fun i => by grind only
       _ = _ := by rw [mscale]; grind only

private theorem tmajor {μ : Fin n → F} (hm : Probability μ) {g b : Triple n F}
    (h : ∀ i j k, mag (g i j k) ≤ b i j k) : mag (tripleMean μ g) ≤ tripleMean μ b := by
  have mono {u v : Triple n F} (le : ∀ i j k, u i j k ≤ v i j k) :
      tripleMean μ u ≤ tripleMean μ v :=
    mmono hm.1 fun i => mmono hm.1 fun j => mmono hm.1 (le i j)
  have lower := mono (fun i j k => (mag_iff.mp (h i j k)).1)
  have upper := mono (fun i j k => (mag_iff.mp (h i j k)).2)
  apply mag_iff.mpr; refine ⟨?_,upper⟩
  simpa only [tripleMean,pairMean,mneg] using lower

private theorem mark_change {μ : Fin n → F} (hm : Probability μ) {U : Kernel n F}
    (hu : UnitKernel U) (d e : Fin n → F) (α β : F) :
    mag (triangleTest μ U (score d α) - triangleTest μ U (score e β)) ≤
      3*mean μ (fun i => mag (d i-e i)) + mag (α-β) := by
  let w (i : Fin n) := mag (d i-e i)
  let cost (i j k : Fin n) := w i+w j+w k+mag (α-β)
  have h (i j k : Fin n) :
      mag (triangle U i j k*(score d α i j k-score e β i j k)) ≤ cost i j k := by
    apply scale_contract (triangle_box hu i j k)
    apply pos_lip; apply mag_iff.mpr
    have a := mag_bounds (d i-e i); have b := mag_bounds (d j-e j)
    have c := mag_bounds (d k-e k); have z := mag_bounds (α-β)
    dsimp only [cost,w]; grind only
  have total : tripleMean μ cost = 3*mean μ w+mag (α-β) := by
    simp only [cost,tripleMean,pairMean,madd,mconst hm]; grind only
  have eq : triangleTest μ U (score d α)-triangleTest μ U (score e β) =
      tripleMean μ (fun i j k => triangle U i j k*(score d α i j k-score e β i j k)) := by
    unfold triangleTest; rw [← tsub]; apply tcongr; intro i j k; grind only
  rw [eq]; exact total ▸ tmajor hm h

def excess (μ : Fin n → F) (U : Kernel n F) (β : F) : F :=
  triangleTest μ U (score (degree μ U) β)

def excessConstant (β : F) : F := 6+3*(1+pos (2-β))

theorem excess_stability {μ : Fin n → F} (hm : Probability μ) {U V : Kernel n F}
    (hu : UnitKernel U) (hv : UnitKernel V) (α β : F) :
    mag (excess μ U α-excess μ V β) ≤ excessConstant β*cutNorm μ (diff U V)+mag (α-β) := by
  have a := mark_change hm hu (degree μ U) (degree μ V) α β
  have b := frozen_hinge_counting hm hu hv (degree_box hm hv) β
  have d := degree_L1 μ U V
  have q := mag_plus a b
  have eq (x y z : F) : x-y+(y-z)=x-z := by grind only
  rw [eq] at q; unfold excess excessConstant; grind only

theorem excess_cut_lipschitz {μ : Fin n → F} (hm : Probability μ) {U V : Kernel n F}
    (hu : UnitKernel U) (hv : UnitKernel V) (β : F) :
    mag (excess μ U β-excess μ V β) ≤ excessConstant β*cutNorm μ (diff U V) := by
  have h := excess_stability hm hu hv β β
  have z : mag (β-β) = 0 := by unfold mag; split <;> grind only
  rw [z,Semiring.add_zero] at h; exact h

theorem excess_cut_fifteen {μ : Fin n → F} (hm : Probability μ) {U V : Kernel n F}
    (hu : UnitKernel U) (hv : UnitKernel V) {β : F} (hβ : 0 ≤ β) :
    mag (excess μ U β-excess μ V β) ≤ 15*cutNorm μ (diff U V) := by
  have le : excessConstant β ≤ 15 := by unfold excessConstant pos; split <;> grind only
  exact Std.le_trans (excess_cut_lipschitz hm hu hv β)
    (OrderedRing.mul_le_mul_of_nonneg_right le (cut_nn _ _))

def triangleAtom (μ : Fin n → F) (U : Kernel n F) (i j k : Fin n) : F :=
  μ i*μ j*μ k*triangle U i j k

/-- A zero-mass cell is invisible; all positive atoms, even repeated
indices in a step kernel, are tested. -/
def Cap (μ : Fin n → F) (U : Kernel n F) (β : F) : Prop :=
  ∀ i j k, 0 < triangleAtom μ U i j k → degree μ U i+degree μ U j+degree μ U k ≤ β

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem triple_expand (μ : Fin n → F) (h : Triple n F) :
    tripleMean μ h = fsum (fun i => fsum (fun j => fsum (fun k => μ i*μ j*μ k*h i j k))) := by
  unfold tripleMean pairMean mean
  simp only [← fsum_scale]
  apply fsum_congr; intro i; apply fsum_congr; intro j; apply fsum_congr; intro k; grind only

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem excess_expand (μ : Fin n → F) (U : Kernel n F) (β : F) :
    excess μ U β = fsum (fun i => fsum (fun j => fsum (fun k =>
      triangleAtom μ U i j k*score (degree μ U) β i j k))) := by
  unfold excess triangleTest; rw [triple_expand]
  apply fsum_congr; intro i; apply fsum_congr; intro j; apply fsum_congr; intro k
  unfold triangleAtom; grind only

theorem zero_excess_iff_cap {μ : Fin n → F} (hm : Probability μ) {U : Kernel n F}
    (hu : UnitKernel U) (β : F) : excess μ U β = 0 ↔ Cap μ U β := by
  have atom (i j k : Fin n) : 0 ≤ triangleAtom μ U i j k :=
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (hm.1 i) (hm.1 j))
      (hm.1 k)) (triangle_box hu i j k).1
  have nn (i j k : Fin n) : 0 ≤ triangleAtom μ U i j k*score (degree μ U) β i j k :=
    OrderedRing.mul_nonneg (atom i j k) (pos_nn _)
  rw [excess_expand]
  constructor
  · intro h i j k hit
    have r := (fsum_eq_zero_iff (fun a => fsum_nonneg (fun b => fsum_nonneg (nn a b)))).mp h i
    have s := (fsum_eq_zero_iff (fun b => fsum_nonneg (nn i b))).mp r j
    have t := (fsum_eq_zero_iff (nn i j)).mp s k
    apply Classical.byContradiction; intro over
    have posScore : 0 < score (degree μ U) β i j k := by
      unfold score pos; split <;> grind only
    have p := OrderedRing.mul_pos hit posScore; grind only
  · intro cap
    apply (fsum_eq_zero_iff (fun a => fsum_nonneg (fun b => fsum_nonneg (nn a b)))).mpr
    intro i; apply (fsum_eq_zero_iff (fun b => fsum_nonneg (nn i b))).mpr
    intro j; apply (fsum_eq_zero_iff (nn i j)).mpr; intro k
    by_cases hit : 0 < triangleAtom μ U i j k
    · have h := cap i j k hit
      have z : score (degree μ U) β i j k = 0 := by unfold score pos; split <;> grind only
      rw [z,Semiring.mul_zero]
    · have z : triangleAtom μ U i j k = 0 := by have := atom i j k; grind only
      rw [z,Semiring.zero_mul]

private theorem excess_box {μ : Fin n → F} (hm : Probability μ) {U : Kernel n F}
    (hu : UnitKernel U) (β : F) : 0 ≤ excess μ U β ∧ excess μ U β ≤ pos (3-β) := by
  apply mbox hm; intro i; apply mbox hm; intro j; apply mbox hm; intro k
  have d := degree_box hm hu
  have hsum : degree μ U i+degree μ U j+degree μ U k-β ≤ 3-β := by
    have := (d i).2; have := (d j).2; have := (d k).2; grind only
  have hs : 0 ≤ score (degree μ U) β i j k ∧ score (degree μ U) β i j k ≤ pos (3-β) := by
    have p := (pos_increment hsum).1; exact ⟨pos_nn _,by unfold score; grind only⟩
  simpa only [Semiring.one_mul] using mul_box (triangle_box hu i j k) hs

section Refinement
variable {m : Nat}

def pullback (p : Fin m → Fin n) (U : Kernel n F) : Kernel m F :=
  fun i j => U (p i) (p j)

/-- Refinement or coupling projection: just one scalar equality per cell. -/
def MapsMass (ν : Fin m → F) (μ : Fin n → F) (p : Fin m → Fin n) : Prop :=
  ∀ j, fsum (fun i => (if p i = j then (1:F) else 0)*ν i) = μ j

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem mean_pullback {ν : Fin m → F} {μ : Fin n → F} {p : Fin m → Fin n}
    (hp : MapsMass ν μ p) (f : Fin n → F) : mean ν (fun i => f (p i)) = mean μ f := by
  let w (i : Fin m) (j : Fin n) : F := if p i = j then 1 else 0
  calc _ = fsum (fun i => fsum (fun j => ν i*(w i j*f j))) := by
             apply fsum_congr; intro i; rw [fsum_scale]; congr 1
             exact (fsum_indicator_mul (p i) f).symm
       _ = fsum (fun j => fsum (fun i => ν i*(w i j*f j))) := fsum_swap _
       _ = mean μ f := by
             apply fsum_congr; intro j
             calc _ = fsum (fun i => f j*(w i j*ν i)) := fsum_congr fun i => by grind only
                  _ = _ := by rw [fsum_scale,hp j]; grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem mass_id (μ : Fin n → F) : MapsMass μ μ id := by
  intro j
  calc _ = fsum (fun i => (if j=i then (1:F) else 0)*μ i) := by
             apply fsum_congr; intro i; simp only [id_eq,eq_comm]
       _ = _ := fsum_indicator_mul j μ

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem degree_pullback {ν : Fin m → F} {μ : Fin n → F} {p : Fin m → Fin n}
    (hp : MapsMass ν μ p) (U : Kernel n F) (i : Fin m) :
    degree ν (pullback p U) i = degree μ U (p i) := mean_pullback hp (U (p i))

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem rectangle_pullback {ν : Fin m → F} {μ : Fin n → F} {p : Fin m → Fin n}
    (hp : MapsMass ν μ p) (D : Kernel n F) (s t : Fin n → Bool) :
    rectangle ν (pullback p D) (s ∘ p) (t ∘ p) = rectangle μ D s t := by
  let g (i j : Fin n) : F := D i j*bit s i*bit t j
  calc _ = mean ν (fun i => mean μ (g (p i))) := mcongr ν (fun i => mean_pullback hp (g (p i)))
       _ = _ := mean_pullback hp (fun i => mean μ (g i))

theorem cutNorm_pullback_lower {ν : Fin m → F} {μ : Fin n → F} {p : Fin m → Fin n}
    (hp : MapsMass ν μ p) (D : Kernel n F) : cutNorm μ D ≤ cutNorm ν (pullback p D) := by
  obtain ⟨s,t,att⟩ := cutNorm_attained μ D
  rw [← att,← rectangle_pullback hp]; exact rectangle_le_cutNorm _ _ _ _

private def sideMass (ν : Fin m → F) (p : Fin m → Fin n) (s : Fin m → Bool) (j : Fin n) : F :=
  fsum fun i => (if p i=j then (1:F) else 0)*(ν i*bit s i)

private theorem sideMass_box {ν : Fin m → F} {μ : Fin n → F} {p : Fin m → Fin n}
    (hn : ∀ i, 0 ≤ ν i) (hp : MapsMass ν μ p) (s : Fin m → Bool) (j : Fin n) :
    0 ≤ sideMass ν p s j ∧ sideMass ν p s j ≤ μ j := by
  have h (i : Fin m) : 0 ≤ (if p i=j then (1:F) else 0)*(ν i*bit s i) ∧
      (if p i=j then (1:F) else 0)*(ν i*bit s i) ≤ (if p i=j then (1:F) else 0)*ν i := by
    have a := hn i
    by_cases q : p i=j <;> cases b : s i <;> simp [bit,q,b] <;> grind only
  exact ⟨fsum_nonneg fun i => (h i).1, (hp j) ▸ fsum_mono (fun i => (h i).2)⟩

private def sideFraction (ν : Fin m → F) (μ : Fin n → F) (p : Fin m → Fin n)
    (s : Fin m → Bool) (j : Fin n) : F :=
  if μ j=0 then 0 else sideMass ν p s j / μ j

private theorem sideFraction_spec {ν : Fin m → F} {μ : Fin n → F} {p : Fin m → Fin n}
    (hn : ∀ i, 0 ≤ ν i) (hp : MapsMass ν μ p) (s : Fin m → Bool) (j : Fin n) :
    (0 ≤ sideFraction ν μ p s j ∧ sideFraction ν μ p s j ≤ 1) ∧
    μ j*sideFraction ν μ p s j = sideMass ν p s j := by
  obtain ⟨lo,hi⟩ := sideMass_box hn hp s j
  unfold sideFraction; split
  · grind only
  · rename_i nz
    have posM : 0 < μ j := by grind only
    have inv := Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr posM)
    have bot := OrderedRing.mul_nonneg lo inv
    have top := OrderedRing.mul_le_mul_of_nonneg_right hi inv
    have eq := Field.mul_inv_cancel nz
    have can := Field.div_mul_cancel (x := sideMass ν p s j) nz
    rw [Field.div_eq_mul_inv] at can ⊢
    grind only

private theorem restricted_mean {ν : Fin m → F} {μ : Fin n → F} {p : Fin m → Fin n}
    (hn : ∀ i, 0 ≤ ν i) (hp : MapsMass ν μ p) (s : Fin m → Bool) (f : Fin n → F) :
    mean ν (fun i => bit s i*f (p i)) = mean μ (fun j => sideFraction ν μ p s j*f j) := by
  have hs : MapsMass (fun i => ν i*bit s i) (sideMass ν p s) p := fun _ => rfl
  calc _ = mean (fun i => ν i*bit s i) (fun i => f (p i)) := fsum_congr fun i => by grind only
       _ = mean (sideMass ν p s) f := mean_pullback hs f
       _ = _ := fsum_congr fun j => by
         rw [← (sideFraction_spec hn hp s j).2]; grind only

/-- Refining both variables preserves the norm exactly, including fibers of
mass zero. A fine rectangle becomes a pair of fractional coarse tests. -/
theorem cutNorm_pullback {ν : Fin m → F} {μ : Fin n → F} {p : Fin m → Fin n}
    (hn : ∀ i, 0 ≤ ν i) (hp : MapsMass ν μ p) (D : Kernel n F) :
    cutNorm ν (pullback p D) = cutNorm μ D := by
  apply Std.le_antisymm _ (cutNorm_pullback_lower hp D)
  obtain ⟨s,t,att⟩ := cutNorm_attained ν (pullback p D)
  let a := sideFraction ν μ p s
  let b := sideFraction ν μ p t
  have inner (i : Fin m) :
      mean ν (fun j => pullback p D i j*bit t j) = mean μ (fun j => D (p i) j*b j) := by
    calc _ = mean ν (fun j => bit t j*D (p i) (p j)) := mcongr ν fun j => by unfold pullback; grind only
         _ = mean μ (fun j => b j*D (p i) j) := restricted_mean hn hp t (D (p i))
         _ = _ := mcongr μ fun j => by grind only
  have eq : rectangle ν (pullback p D) s t = form μ D a b := by
    unfold rectangle; rw [form_row,form_row μ]
    calc _ = mean ν (fun i => bit s i*mean μ (fun j => D (p i) j*b j)) :=
               mcongr ν fun i => by rw [inner]
         _ = _ := restricted_mean hn hp s (fun i => mean μ fun j => D i j*b j)
  rw [← att,eq]
  have nn (j : Fin n) : 0 ≤ μ j := by
    have z := sideMass_box hn hp s j; exact Std.le_trans z.1 z.2
  simpa only [Semiring.one_mul] using fractional_cut nn D (by grind only : (0:F) ≤ 1)
    (by grind only : (0:F) ≤ 1) (fun j => (sideFraction_spec hn hp s j).1)
    (fun j => (sideFraction_spec hn hp t j).1)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem triple_pullback {ν : Fin m → F} {μ : Fin n → F} {p : Fin m → Fin n}
    (hp : MapsMass ν μ p) (g : Triple n F) :
    tripleMean ν (fun i j k => g (p i) (p j) (p k)) = tripleMean μ g := by
  unfold tripleMean pairMean
  calc _ = mean ν (fun i => mean ν (fun j => mean μ (g (p i) (p j)))) :=
             mcongr ν fun i => mcongr ν fun j => mean_pullback hp _
       _ = mean ν (fun i => mean μ (fun j => mean μ (g (p i) j))) :=
             mcongr ν fun i => mean_pullback hp (fun j => mean μ (g (p i) j))
       _ = _ := mean_pullback hp (fun i => mean μ (fun j => mean μ (g i j)))

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem excess_pullback {ν : Fin m → F} {μ : Fin n → F} {p : Fin m → Fin n}
    (hp : MapsMass ν μ p) (U : Kernel n F) (β : F) :
    excess ν (pullback p U) β = excess μ U β := by
  unfold excess triangleTest score; simp only [degree_pullback hp]
  exact triple_pullback hp (fun i j k => triangle U i j k*
    pos (degree μ U i+degree μ U j+degree μ U k-β))

end Refinement

section RealLimit
open Real1033Compactness

private theorem tendsto_error {a : Nat → Real1033} {b : Real1033} (h : Tendsto a b) :
    Tendsto (fun k => mag (a k-b)) 0 := by
  intro ε he
  obtain ⟨N,hn⟩ := h ε he
  refine ⟨N,fun k hk => ?_⟩
  have lt : mag (a k-b) < ε := hn k hk
  have nn := mag_nn (a k-b)
  apply absR_lt_iff.mpr; grind only

private theorem tends_of_stability {a c b : Nat → Real1033} {x β C : Real1033}
    (hc : Tendsto c 0) (hb : Tendsto b β)
    (h : ∀ k, mag (a k-x) ≤ C*c k+mag (b k-β)) : Tendsto a x := by
  have bound : Tendsto (fun k => C*c k+mag (b k-β)) 0 := by
    simpa only [Semiring.mul_zero,Semiring.add_zero] using
      tendsto_add (tendsto_const_mul C hc) (tendsto_error hb)
  intro ε he; obtain ⟨N,hn⟩ := bound ε he
  refine ⟨N,fun k hk => ?_⟩
  have q := (absR_lt_iff.mp (hn k hk)).2
  have e := h k; change mag (a k-x) < ε; grind only

/-- The two kernels may originally live on different partitions. `p` and
`q` are the two mass-preserving maps out of each comparison partition. -/
theorem real_excess_tendsto_on_refinements {s r : Nat → Nat}
    {μ : Fin n → Real1033} {W : Kernel n Real1033} (hw : UnitKernel W)
    {massU : (k : Nat) → Fin (s k) → Real1033} {U : (k : Nat) → Kernel (s k) Real1033}
    (hu : ∀ k, UnitKernel (U k)) {ν : (k : Nat) → Fin (r k) → Real1033}
    (hm : ∀ k, Probability (ν k)) {p : (k : Nat) → Fin (r k) → Fin (s k)}
    {q : (k : Nat) → Fin (r k) → Fin n}
    (hp : ∀ k, MapsMass (ν k) (massU k) (p k)) (hq : ∀ k, MapsMass (ν k) μ (q k))
    (cut : Tendsto (fun k => cutNorm (ν k) (diff (pullback (p k) (U k)) (pullback (q k) W))) 0)
    {b : Nat → Real1033} {β : Real1033} (hb : Tendsto b β) :
    Tendsto (fun k => excess (massU k) (U k) (b k)) (excess μ W β) := by
  apply tends_of_stability (C := excessConstant β) cut hb; intro k
  have h₁ : UnitKernel (pullback (p k) (U k)) := fun i j => hu k (p k i) (p k j)
  have h₂ : UnitKernel (pullback (q k) W) := fun i j => hw (q k i) (q k j)
  simpa only [excess_pullback (hp k),excess_pullback (hq k)] using
    excess_stability (hm k) h₁ h₂ (b k) β

theorem real_cap_on_refinements {s r : Nat → Nat}
    {μ : Fin n → Real1033} (hμ : Probability μ) {W : Kernel n Real1033} (hw : UnitKernel W)
    {massU : (k : Nat) → Fin (s k) → Real1033} (hsource : ∀ k, Probability (massU k))
    {U : (k : Nat) → Kernel (s k) Real1033} (hu : ∀ k, UnitKernel (U k))
    {ν : (k : Nat) → Fin (r k) → Real1033} (hm : ∀ k, Probability (ν k))
    {p : (k : Nat) → Fin (r k) → Fin (s k)} {q : (k : Nat) → Fin (r k) → Fin n}
    (hp : ∀ k, MapsMass (ν k) (massU k) (p k)) (hq : ∀ k, MapsMass (ν k) μ (q k))
    (cut : Tendsto (fun k => cutNorm (ν k) (diff (pullback (p k) (U k)) (pullback (q k) W))) 0)
    {b : Nat → Real1033} {β : Real1033} (hb : Tendsto b β) (cap : ∀ k, Cap (massU k) (U k) (b k)) :
    excess μ W β = 0 ∧ Cap μ W β := by
  have lim := real_excess_tendsto_on_refinements hw hu hm hp hq cut hb
  have hzero (k : Nat) := (zero_excess_iff_cap (hsource k) (hu k) (b k)).mpr (cap k)
  have z : excess μ W β = 0 := tendsto_unique lim (tendsto_congr (fun k => (hzero k).symm) (tendsto_const 0))
  exact ⟨z,(zero_excess_iff_cap hμ hw β).mp z⟩

theorem real_cap_of_cut_limit {μ : Fin n → Real1033} (hm : Probability μ)
    {W : Kernel n Real1033} (hw : UnitKernel W) {U : Nat → Kernel n Real1033}
    (hu : ∀ k, UnitKernel (U k)) {b : Nat → Real1033} {β : Real1033}
    (cut : Tendsto (fun k => cutNorm μ (diff (U k) W)) 0)
    (hb : Tendsto b β) (cap : ∀ k, Cap μ (U k) (b k)) :
    excess μ W β = 0 ∧ Cap μ W β :=
  real_cap_on_refinements hm hw (fun _ => hm) hu (fun _ => hm)
    (fun _ => mass_id μ) (fun _ => mass_id μ) cut hb cap

/-! A limit of step kernels need not itself be a step kernel. The scalar
functional therefore also extends to cut-Cauchy names with unbounded numbers
of cells. This part uses no assumption that a name has a finite representative. -/

def CoupledBelow {m : Nat} (μ : Fin n → Real1033) (U : Kernel n Real1033)
    (ν : Fin m → Real1033) (V : Kernel m Real1033) (δ : Real1033) : Prop :=
  ∃ (r : Nat) (ρ : Fin r → Real1033) (p : Fin r → Fin n) (q : Fin r → Fin m),
    Probability ρ ∧ MapsMass ρ μ p ∧ MapsMass ρ ν q ∧
      cutNorm ρ (diff (pullback p U) (pullback q V)) < δ

def CutCauchy {s : Nat → Nat} (μ : (k : Nat) → Fin (s k) → Real1033)
    (U : (k : Nat) → Kernel (s k) Real1033) : Prop :=
  ∀ ε : Real1033, 0 < ε → ∃ N, ∀ i j, N ≤ i → N ≤ j → CoupledBelow (μ i) (U i) (μ j) (U j) ε

def CutEquivalent {s t : Nat → Nat} (μ : (k : Nat) → Fin (s k) → Real1033)
    (U : (k : Nat) → Kernel (s k) Real1033) (ν : (k : Nat) → Fin (t k) → Real1033)
    (V : (k : Nat) → Kernel (t k) Real1033) : Prop :=
  ∀ ε : Real1033, 0 < ε → ∃ N, ∀ k, N ≤ k → CoupledBelow (μ k) (U k) (ν k) (V k) ε

private theorem const_nn (β : Real1033) : 0 ≤ excessConstant β := by
  have h := pos_nn (2-β); unfold excessConstant; grind only

private theorem coupled_error {m : Nat} {μ : Fin n → Real1033} {U : Kernel n Real1033}
    (hu : UnitKernel U) {ν : Fin m → Real1033} {V : Kernel m Real1033} (hv : UnitKernel V)
    {δ : Real1033} (h : CoupledBelow μ U ν V δ) (α β : Real1033) :
    mag (excess μ U α-excess ν V β) ≤ excessConstant β*δ+mag (α-β) := by
  obtain ⟨r,ρ,p,q,hm,hp,hq,hcut⟩ := h
  have a : UnitKernel (pullback p U) := fun i j => hu (p i) (p j)
  have b : UnitKernel (pullback q V) := fun i j => hv (q i) (q j)
  have z := excess_stability hm a b α β
  rw [excess_pullback hp,excess_pullback hq] at z
  have le := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt hcut) (const_nn β)
  grind only

private theorem tolerance {ε C : Real1033} (he : 0 < ε) (hc : 0 ≤ C) :
    0 < ε/(C+1) ∧ C*(ε/(C+1)) < ε := by
  have hp : 0 < C+1 := by grind only
  have hd : 0 < ε/(C+1) := by
    rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr hp)
  have le := OrderedRing.mul_lt_mul_of_pos_right (show C < C+1 by grind only) hd
  have e := Field.div_mul_cancel (x := ε) (show C+1 ≠ 0 by grind only)
  exact ⟨hd,by grind only⟩

private theorem halves {ε : Real1033} (he : 0 < ε) : 0 < ε/2 ∧ ε/2+ε/2=ε := by
  have two : (0 : Real1033) < 2 := by grind only
  have eq := Field.div_mul_cancel (x := ε) (show (2 : Real1033) ≠ 0 by grind only)
  constructor
  · rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr two)
  · grind only

private theorem same_mark_error {m : Nat} {μ : Fin n → Real1033} {U : Kernel n Real1033}
    (hu : UnitKernel U) {ν : Fin m → Real1033} {V : Kernel m Real1033} (hv : UnitKernel V)
    {ε β : Real1033} (he : 0 < ε)
    (h : CoupledBelow μ U ν V (ε/(excessConstant β+1))) : mag (excess μ U β-excess ν V β) < ε := by
  have b := coupled_error hu hv h β β
  have t := (tolerance he (const_nn β)).2
  have z : mag (β-β) = 0 := by unfold mag; split <;> grind only
  rw [z] at b; grind only

/-- Every cut-Cauchy name has a unique positive-excess value, even if its
numbers of cells are unbounded. Only scalar real compactness is used. -/
theorem completed_excess_exists_unique {s : Nat → Nat} {μ : (k : Nat) → Fin (s k) → Real1033}
    (hm : ∀ k, Probability (μ k)) {U : (k : Nat) → Kernel (s k) Real1033}
    (hu : ∀ k, UnitKernel (U k)) (hc : CutCauchy μ U) (β : Real1033) :
    ∃ L : Real1033, Tendsto (fun k => excess (μ k) (U k) β) L ∧
      (∀ M, Tendsto (fun k => excess (μ k) (U k) β) M → M=L) := by
  let x (k : Nat) := excess (μ k) (U k) β
  obtain ⟨φ,L,hφ,_,hlim⟩ := bolzano_weierstrass (fun k => excess_box (hm k) (hu k) β)
  have full : Tendsto x L := by
    intro ε he
    obtain ⟨hh,eq⟩ := halves he
    obtain ⟨A,hA⟩ := hc _ (tolerance hh (const_nn β)).1
    obtain ⟨B,hB⟩ := hlim (ε/2) hh
    refine ⟨max A B,fun k hk => ?_⟩
    have ka : A ≤ k := Nat.le_trans (Nat.le_max_left _ _) hk
    have near := same_mark_error (hu k) (hu (φ k)) hh
      (hA k (φ k) ka (Nat.le_trans ka (strictlyIncreasing_ge_id hφ k)))
    have tail := hB k (Nat.le_trans (Nat.le_max_right _ _) hk)
    have tri := absR_triangle (x k) (x (φ k)) L
    change absR (x k-x (φ k)) < ε/2 at near
    change absR (x (φ k)-L) < ε/2 at tail
    grind only
  exact ⟨L,full,fun _ h => tendsto_unique h full⟩

/-- The value depends on the cut limit, not the chosen name. -/
theorem completed_excess_independent {s t : Nat → Nat}
    {μ : (k : Nat) → Fin (s k) → Real1033} {U : (k : Nat) → Kernel (s k) Real1033}
    (hu : ∀ k, UnitKernel (U k)) {ν : (k : Nat) → Fin (t k) → Real1033}
    {V : (k : Nat) → Kernel (t k) Real1033} (hv : ∀ k, UnitKernel (V k))
    (h : CutEquivalent μ U ν V) {β a b : Real1033}
    (ha : Tendsto (fun k => excess (μ k) (U k) β) a) (hb : Tendsto (fun k => excess (ν k) (V k) β) b) :
    a=b := by
  have small : Tendsto (fun k => excess (μ k) (U k) β-excess (ν k) (V k) β) 0 := by
    intro ε he
    obtain ⟨N,hN⟩ := h _ (tolerance he (const_nn β)).1
    refine ⟨N,fun k hk => ?_⟩
    rw [show ∀ x : Real1033, x-0=x by intro x; grind only]
    exact same_mark_error (hu k) (hv k) he (hN k hk)
  have eq := tendsto_unique (tendsto_sub ha hb) small
  grind only

/-- With moving caps, every equivalent step name has excess tending to
zero. This gives cap closure at the level of the cut completion itself. -/
theorem completed_cap_zero {s t : Nat → Nat}
    {μ : (k : Nat) → Fin (s k) → Real1033} (hm : ∀ k, Probability (μ k))
    {U : (k : Nat) → Kernel (s k) Real1033} (hu : ∀ k, UnitKernel (U k))
    {ν : (k : Nat) → Fin (t k) → Real1033} {V : (k : Nat) → Kernel (t k) Real1033}
    (hv : ∀ k, UnitKernel (V k)) (h : CutEquivalent μ U ν V)
    {b : Nat → Real1033} {β : Real1033} (hb : Tendsto b β) (cap : ∀ k, Cap (μ k) (U k) (b k)) :
    Tendsto (fun k => excess (ν k) (V k) β) 0 := by
  intro ε he; obtain ⟨hh,eq⟩ := halves he
  obtain ⟨A,hA⟩ := h _ (tolerance hh (const_nn β)).1
  obtain ⟨B,hB⟩ := hb _ hh
  refine ⟨max A B,fun k hk => ?_⟩
  have a := coupled_error (hu k) (hv k) (hA k (Nat.le_trans (Nat.le_max_left ..) hk)) (b k) β
  rw [(zero_excess_iff_cap (hm k) (hu k) (b k)).mpr (cap k)] at a
  have t := (tolerance hh (const_nn β)).2
  have z : mag (b k-β) < ε/2 := hB k (Nat.le_trans (Nat.le_max_right ..) hk)
  rw [absR_sub_comm]
  change mag (0-excess (ν k) (V k) β) < ε
  grind only

end RealLimit

section RationalSteps

def uniformRat (n : Nat) (_ : Fin n) : Rat := 1/(n:Rat)

theorem uniformRat_probability (hn : 0 < n) : Probability (uniformRat n) := by
  have hn' := Rat.natCast_pos.mpr hn
  have inv : 0 < (n:Rat)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hn'
  constructor
  · intro i; simpa only [uniformRat,Field.div_eq_mul_inv,Semiring.one_mul] using Std.le_of_lt inv
  · unfold uniformRat; rw [fsum_const,CommSemiring.mul_comm]
    exact Field.div_mul_cancel (Rat.ne_of_gt hn')

theorem stepKernel_degree (K : FiniteBridge.StepKernel n) (i : Fin n) :
    degree (uniformRat n) K.W i = K.degree i := by
  rw [stepKernel_degree_eq_fmean]
  unfold degree mean uniformRat fmean; rw [fsum_scale]
  simp only [Field.div_eq_mul_inv,Semiring.one_mul]; grind only

theorem normalizedCandidate_zeroExcess (a : FiniteBridge.NormalizedCandidate) :
    excess (uniformRat a.n) a.K.W a.β = 0 := by
  apply (zero_excess_iff_cap (uniformRat_probability a.pos) a.K.box a.β).mpr
  intro i j k hit
  have ht : 0 < triangle a.K.W i j k := by
    apply Classical.byContradiction; intro hn
    have h := (triangle_box a.K.box i j k).1
    have z : triangle a.K.W i j k = 0 := by grind only
    unfold triangleAtom at hit; rw [z] at hit; grind only
  simpa only [stepKernel_degree] using a.cap i j k ht

namespace B02

def block (i : Fin 10) : Nat :=
  if i.val < 4 then 0 else if i.val = 4 then 1 else if i.val = 5 then 2
  else if i.val < 8 then 3 else 4

def entry : Nat → Nat → Rat
  | 0,1 | 1,0 | 1,2 | 2,1 | 0,3 | 3,0 | 0,4 | 4,0 => 1
  | 0,2 | 2,0 => 3/4
  | 3,4 | 4,3 => 1/4
  | _,_ => 0

def kernel : FiniteBridge.StepKernel 10 where
  W i j := entry (block i) (block j)
  symm := by decide +kernel
  box := by decide +kernel

def capped : FiniteBridge.NormalizedCandidate where
  n := 10
  pos := by decide
  K := kernel
  normalized := by decide +kernel
  positiveTriangleMass := by decide +kernel
  β := 59/40
  cap := by decide +kernel

def half : FiniteBridge.StepKernel 10 where
  W _ _ := 1/2
  symm _ _ := rfl
  box _ _ := by decide +kernel

/-- The six cells B,C,D,D,E,E; A occupies the first four cells. -/
def outsideA (i : Fin 10) : Bool := decide (4 ≤ i.val)

theorem sharp_caps :
    kernel.triangleDensity = 21/500 ∧
    0 < kernel.triangleMassAt 0 4 5 ∧ kernel.degree 0+kernel.degree 4+kernel.degree 5=capped.β ∧
    (∀ i j k, 0 < half.triangleMassAt i j k ∧ half.degree i+half.degree j+half.degree k=3/2) ∧
    capped.β < (3/2 : Rat) := by decide +kernel

theorem excess_jump : excess (uniformRat 10) kernel.W (59/40) = 0 ∧
    excess (uniformRat 10) half.W (59/40) = 1/320 := by
  have hm := uniformRat_probability (by decide : 0<10)
  have d (i : Fin 10) : degree (uniformRat 10) half.W i = (1/2 : Rat) := mconst hm _
  have p : pos ((1/2:Rat)+1/2+1/2-59/40) = 1/40 := by
    unfold pos; rw [ite_eq_left (by decide +kernel : (0:Rat) ≤ 1/2+1/2+1/2-59/40)]; decide +kernel
  refine ⟨normalizedCandidate_zeroExcess capped,?_⟩
  calc _ = tripleMean (uniformRat 10) (fun _ _ _ => (1/320:Rat)) := by
             apply tcongr; intro i j k; unfold score; rw [d,d,d,p]
             change (1/2:Rat)*(1/2)*(1/2)*(1/40)=1/320
             decide +kernel
       _ = _ := by simp only [tripleMean,pairMean,mconst hm]

theorem rectangle_value :
    rectangle (uniformRat 10) (diff kernel.W half.W) outsideA outsideA = -(7/50 : Rat) := by
  decide +kernel

theorem cut_separation : (7/50 : Rat) ≤ cutNorm (uniformRat 10) (diff kernel.W half.W) := by
  have h := rectangle_le_cutNorm (uniformRat 10) (diff kernel.W half.W) outsideA outsideA
  rw [rectangle_value] at h; have p := (mag_iff.mp h).1; grind only

private def kind (i : Fin 10) : Fin 5 :=
  ⟨block i,(show ∀ j : Fin 10, block j < 5 by decide +kernel) i⟩

private def mass5 (j : Fin 5) : Rat :=
  if j.val=0 then 2/5 else if j.val<3 then 1/10 else 1/5

private def discrepancy5 (i j : Fin 5) : Rat := entry i.val j.val-1/2

private def mask5 (a b c d e : Bool) (i : Fin 5) : Bool :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

private theorem masks_cover (s : Fin 5 → Bool) : mask5 (s 0) (s 1) (s 2) (s 3) (s 4) = s := by
  funext i
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

private def col5 (s : Fin 5 → Bool) (j : Fin 5) : Rat :=
  mean mass5 fun i => discrepancy5 i j*bit s i

private def negative5 (s : Fin 5 → Bool) : Rat :=
  mean mass5 fun j => min 0 (col5 s j)
private def positive5 (s : Fin 5 → Bool) : Rat :=
  mean mass5 fun j => max 0 (col5 s j)

private theorem extrema5 : ∀ a b c d e : Bool,
    -(7/50 : Rat) ≤ negative5 (mask5 a b c d e) ∧ positive5 (mask5 a b c d e) ≤ 7/50 := by
  decide +kernel

/-- In fact the displayed rectangle attains the full norm. Only 32 coarse
row sides need checking: for a fixed side the column signs give both extrema. -/
theorem exact_norm : cutNorm (uniformRat 10) (diff kernel.W half.W) = (7/50 : Rat) := by
  apply Std.le_antisymm _ cut_separation
  have hp : MapsMass (uniformRat 10) mass5 kind := by unfold MapsMass; decide +kernel
  change cutNorm (uniformRat 10) (pullback kind discrepancy5) ≤ _
  rw [cutNorm_pullback (uniformRat_probability (by decide : 0<10)).1 hp]
  obtain ⟨s,t,att⟩ := cutNorm_attained mass5 discrepancy5
  rw [← att]; apply mag_iff.mpr
  have b := extrema5 (s 0) (s 1) (s 2) (s 3) (s 4)
  rw [masks_cover] at b
  have nn : ∀ i, 0 ≤ mass5 i := by decide +kernel
  have l (j : Fin 5) : min 0 (col5 s j) ≤ bit t j*col5 s j := by
    cases h : t j <;> simp only [bit,h,Bool.false_eq_true,ite_false,ite_true,Rat.zero_mul,Rat.one_mul] <;> grind
  have u (j : Fin 5) : bit t j*col5 s j ≤ max 0 (col5 s j) := by
    cases h : t j <;> simp only [bit,h,Bool.false_eq_true,ite_false,ite_true,Rat.zero_mul,Rat.one_mul] <;> grind
  unfold rectangle; rw [form_col]
  exact ⟨Std.le_trans b.1 (mmono nn l),Std.le_trans (mmono nn u) b.2⟩

/-- Every mass-preserving finite repetition has the very same signed witness;
the side of the rectangle tracks the repeated pattern. -/
theorem repeated_separation {ν : Fin n → Rat} {p : Fin n → Fin 10}
    (hp : MapsMass ν (uniformRat 10) p) :
    rectangle ν (diff (pullback p kernel.W) (fun _ _ => 1/2)) (outsideA ∘ p) (outsideA ∘ p) = -(7/50 : Rat) ∧
    (7/50 : Rat) ≤ cutNorm ν (diff (pullback p kernel.W) (fun _ _ => 1/2)) :=
  ⟨(rectangle_pullback hp (diff kernel.W half.W) outsideA outsideA).trans rectangle_value,
   Std.le_trans cut_separation (cutNorm_pullback_lower hp _)⟩

theorem repeated_exact_norm {ν : Fin n → Rat} {p : Fin n → Fin 10} (hn : ∀ i, 0 ≤ ν i)
    (hp : MapsMass ν (uniformRat 10) p) :
    cutNorm ν (diff (pullback p kernel.W) (fun _ _ => 1/2)) = (7/50 : Rat) :=
  (cutNorm_pullback hn hp (diff kernel.W half.W)).trans exact_norm

/-- In the equal-cell representation of `k` periods the fine index is
`10 * period + position`. The witness uses positions 4 through 9. -/
def position {k : Nat} (i : Fin (10*k)) : Fin 10 := ⟨i.val%10,by omega⟩
private def period {k : Nat} (i : Fin (10*k)) : Fin k := ⟨i.val/10,by omega⟩
private def cellAt {k : Nat} (r : Fin k) (j : Fin 10) : Fin (10*k) := ⟨10*r.val+j.val,by omega⟩

private theorem position_mass {k : Nat} (hk : 0 < k) :
    MapsMass (uniformRat (10*k)) (uniformRat 10) position := by
  intro j
  let w : Rat := 1/((10*k:Nat):Rat)
  have point (i : Fin (10*k)) : (if position i=j then (1:Rat) else 0)*uniformRat (10*k) i =
      fsum (fun a : Fin k => if cellAt a j=i then w else 0) := by
    have recover (a : Fin k) : cellAt a j=i ↔ period i=a ∧ position i=j := by
      constructor
      · intro eq
        have e := congrArg Fin.val eq
        constructor <;> apply Fin.ext
        · change i.val/10=a.val; change 10*a.val+j.val=i.val at e; omega
        · change i.val%10=j.val; change 10*a.val+j.val=i.val at e; omega
      · rintro ⟨ha,hj⟩; apply Fin.ext
        have e := congrArg Fin.val ha; have f := congrArg Fin.val hj
        change i.val/10=a.val at e; change i.val%10=j.val at f
        change 10*a.val+j.val=i.val; omega
    by_cases h : position i=j
    · simp only [recover,h,and_true,ite_true,Rat.one_mul,fsum_indicator]; rfl
    · simp only [recover,h,and_false,ite_false,Rat.zero_mul,fsum_const,Rat.mul_zero]
  calc _ = fsum (fun i => fsum (fun a : Fin k => if cellAt a j=i then w else 0)) := fsum_congr point
       _ = fsum (fun a : Fin k => fsum (fun i => if cellAt a j=i then w else 0)) := fsum_swap _
       _ = (k:Rat)*w := by simp only [fsum_indicator,fsum_const]
       _ = _ := by
         have nz : 10*(k:Rat) ≠ 0 := by have := Rat.natCast_pos.mpr hk; grind only
         have cancel := Field.div_mul_cancel (x := (1:Rat)) nz
         have tenth : (1/10:Rat)*10=1 := by decide +kernel
         change (k:Rat)*(1/((10*k:Nat):Rat))=1/10
         rw [Rat.natCast_mul]; change (k:Rat)*(1/(10*(k:Rat)))=1/10; grind only

theorem periodic_witness (k : Nat) (hk : 0 < k) :
    rectangle (uniformRat (10*k)) (diff (pullback position kernel.W) (fun _ _ => 1/2))
      (outsideA ∘ position) (outsideA ∘ position) = -(7/50 : Rat) ∧
    cutNorm (uniformRat (10*k)) (diff (pullback position kernel.W) (fun _ _ => 1/2)) = (7/50 : Rat) :=
  ⟨(repeated_separation (position_mass hk)).1,
   repeated_exact_norm (uniformRat_probability (show 0<10*k by omega)).1 (position_mass hk)⟩

end B02
end RationalSteps

end Erdos1033.CutNormDegreeAndCapContinuity

section
open Erdos1033.CutNormDegreeAndCapContinuity
set_option pp.fullNames true
set_option format.width 200
end
