import Erdos1033.RealRootWitness
import Erdos1033.MasterGlueExhaustion
import Erdos1033.Leaf4MarkedDataToLPRows
import FiniteGraphToStarLaws

/-! Finite first variations with fixed cell masses. The elimination works over
an ordered field; in particular it uses neither closure nor a limiting argument. -/

set_option autoImplicit false
set_option Elab.async false

namespace Erdos1033.ExtremalKKT
open Lean.Grind Erdos1033.FiniteGraphToStarLaws

variable {F : Type} [Field F]

/-- Integrate a test against a finite list of weighted atoms, counting repeats. -/
def atoms {I : Type} (xs : List (F × I)) (f : I → F) : F :=
  xs.foldr (fun z s => z.1*f z.2+s) 0

private theorem atoms_nil {I : Type} (f : I → F) : atoms [] f=0 := rfl

private theorem atoms_cons {I : Type} (z : F × I) (xs : List (F × I)) (f : I → F) :
    atoms (z::xs) f=z.1*f z.2+atoms xs f := rfl

private theorem atoms_congr {I : Type} (xs : List (F × I)) {f g : I → F}
    (h : ∀ z ∈ xs, f z.2 = g z.2) : atoms xs f = atoms xs g := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rw [atoms_cons, atoms_cons, h z (by simp), ih (fun w hw => h w (by simp [hw]))]

private theorem atoms_zero {I : Type} (xs : List (F × I)) : atoms xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons z xs ih => simp only [atoms_cons, ih, Semiring.mul_zero]; grind only

private theorem atoms_lin {I : Type} (xs : List (F × I)) (a b : F) (f g : I → F) :
    atoms xs (fun i => a*f i+b*g i) = a*atoms xs f+b*atoms xs g := by
  induction xs with
  | nil => simp only [atoms_nil]; grind only
  | cons z xs ih => simp only [atoms_cons, ih]; grind only

private def scaled {I : Type} (a : F) (xs : List (F × I)) := xs.map fun z => (a*z.1,z.2)

private theorem atoms_scaled {I : Type} (a : F) (xs : List (F × I)) (f : I → F) :
    atoms (scaled a xs) f = a*atoms xs f := by
  induction xs with
  | nil => simp [scaled, atoms_nil, Semiring.mul_zero]
  | cons z xs ih =>
    change a*z.1*f z.2 + atoms (scaled a xs) f = a*(z.1*f z.2+atoms xs f)
    rw [ih]; grind only

private theorem atoms_append {I : Type} (xs ys : List (F × I)) (f : I → F) :
    atoms (xs++ys) f = atoms xs f + atoms ys f := by
  induction xs with
  | nil => simp only [List.nil_append,atoms_nil]; grind only
  | cons z xs ih => simp only [List.cons_append, atoms_cons, ih]; grind only

private theorem atoms_fsum {I : Type} {n : Nat} (xs : List (F × I)) (f : I → Fin n → F) :
    atoms xs (fun i => fsum (f i)) = fsum (fun j => atoms xs (fun i => f i j)) := by
  induction xs with
  | nil => simp only [atoms_nil, fsum_const, Semiring.mul_zero]
  | cons z xs ih => simp only [atoms_cons, fsum_add, fsum_scale, ih]

variable [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

omit [LT F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem interpolate (L U : List F) (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ t, (∀ l ∈ L, l ≤ t) ∧ (∀ u ∈ U, t ≤ u) := by
  induction L with
  | nil =>
    suffices v : ∃ t, ∀ u ∈ U, t ≤ u by
      obtain ⟨t,ht⟩ := v; exact ⟨t,by simp,ht⟩
    clear h
    induction U with
    | nil => exact ⟨0,by simp⟩
    | cons u us ih =>
      obtain ⟨t,ht⟩ := ih
      rcases Std.le_total (a := t) (b := u) with a | a
      · exact ⟨t,fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ a) (ht v)⟩
      · exact ⟨u,fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ Std.le_refl _)
          (fun vmem => Std.le_trans a (ht v vmem))⟩
  | cons l ls ih =>
    obtain ⟨t,ht,hu⟩ := ih (fun v hv => h v (by simp [hv]))
    rcases Std.le_total (a := t) (b := l) with a | a
    · exact ⟨l,fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ Std.le_refl _)
        (fun vmem => Std.le_trans (ht v vmem) a),h l (by simp)⟩
    · exact ⟨t,fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ a) (ht v),hu⟩

/-- Eliminate a finite list of scalar directions. A combined row retains its
original multipliers; only rows with opposite signs need pairing. -/
private theorem eliminate {R V D : Type} (origin : V) (step : V → D → F → V)
    (val : R → V → F) (a : R → D → F) (mix : F → R → F → R → R)
    (move : ∀ r x d t, val r (step x d t) = val r x + t*a r d)
    (mv : ∀ b r c s x, val (mix b r c s) x = b*val r x+c*val s x)
    (ma : ∀ b r c s k, a (mix b r c s) k = b*a r k+c*a s k)
    (dirs : List D) (P : R → Prop)
    (closed : ∀ b r c s, 0 ≤ b → P r → 0 ≤ c → P s → P (mix b r c s))
    (bound : ∀ r, P r → (∀ d ∈ dirs, a r d = 0) → val r origin ≤ 0)
    (rows : List R) (ok : ∀ r ∈ rows, P r) : ∃ x, ∀ r ∈ rows, val r x ≤ 0 := by
  classical
  induction dirs generalizing P rows with
  | nil => exact ⟨origin,fun r hr => bound r (ok r hr) (by simp)⟩
  | cons d ds ih =>
    let L := rows.filter fun r => decide (a r d < 0)
    let U := rows.filter fun r => decide (0 < a r d)
    let Z := rows.filter fun r => decide (a r d = 0)
    let pair := fun l u => mix (-a l d)⁻¹ l (a u d)⁻¹ u
    let nextRows := Z ++ L.flatMap (fun l => U.map (pair l))
    have lm (r : R) : r ∈ L ↔ r ∈ rows ∧ a r d < 0 := by simp [L]
    have um (r : R) : r ∈ U ↔ r ∈ rows ∧ 0 < a r d := by simp [U]
    have zm (r : R) : r ∈ Z ↔ r ∈ rows ∧ a r d = 0 := by simp [Z]
    have stage := ih (fun r => P r ∧ a r d = 0) (by
      rintro b r c s hb ⟨hr,er⟩ hc ⟨hs,es⟩
      exact ⟨closed b r c s hb hr hc hs, by rw [ma,er,es]; grind only⟩)
      (fun r hr hz => bound r hr.1 (fun k hk =>
        (List.mem_cons.mp hk).elim (fun e => e ▸ hr.2) (hz k))) nextRows (by
        intro r hr
        rcases List.mem_append.mp hr with h | h
        · exact ⟨ok r ((zm r).mp h).1,((zm r).mp h).2⟩
        · obtain ⟨l,hl,hr'⟩ := List.mem_flatMap.mp h
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr'
          obtain ⟨hlr,hl'⟩ := (lm l).mp hl
          obtain ⟨hur,hu'⟩ := (um u).mp hu
          have hn : 0 < -a l d := by grind only
          refine ⟨closed _ _ _ _ (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hn))
            (ok l hlr) (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hu')) (ok u hur),?_⟩
          dsimp [pair]; rw [ma]
          have := Field.inv_mul_cancel (a := -a l d) (by grind only)
          have := Field.inv_mul_cancel (a := a u d) (by grind only)
          grind only)
    obtain ⟨x,hx⟩ := stage
    let low := fun l => (-a l d)⁻¹ * val l x
    let high := fun u => -((a u d)⁻¹ * val u x)
    obtain ⟨t,lt,ut⟩ := interpolate (L.map low) (U.map high) (by
      intro l hl u hu
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
      have hh := hx (pair i j) (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩))
      dsimp [pair] at hh; rw [mv] at hh; dsimp [low,high]; grind only)
    refine ⟨step x d t, fun r hr => ?_⟩
    rw [move]
    by_cases hn : a r d < 0
    · have h := lt _ (List.mem_map.mpr ⟨r,(lm r).mpr ⟨hr,hn⟩,rfl⟩)
      have hh := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ -a r d by grind only)
      have he := Field.inv_mul_cancel (a := -a r d) (by grind only)
      have ee : low r*(-a r d) = val r x := calc
        _ = ((-a r d)⁻¹*(-a r d))*val r x := by dsimp [low]; grind only
        _ = _ := by rw [he,Semiring.one_mul]
      rw [ee] at hh; grind only
    · by_cases hp : 0 < a r d
      · have h := ut _ (List.mem_map.mpr ⟨r,(um r).mpr ⟨hr,hp⟩,rfl⟩)
        have hh := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hp)
        have he := Field.inv_mul_cancel (a := a r d) (by grind only)
        have ee : high r*a r d = -val r x := calc
          _ = -(((a r d)⁻¹*a r d)*val r x) := by dsimp [high]; grind only
          _ = _ := by rw [he,Semiring.one_mul]
        rw [ee] at hh; grind only
      · have hz : a r d = 0 := by grind only
        have := hx r (List.mem_append_left _ ((zm r).mpr ⟨hr,hz⟩))
        rw [hz]; grind only

private theorem directionsDual {I V D : Type} (origin : V) (step : V → D → F → V)
    (v : I → V → F) (a : I → D → F) (c : V → F) (b : D → F)
    (v0 : ∀ i, v i origin = 0) (c0 : c origin = 0)
    (move : ∀ i x d t, v i (step x d t) = v i x + t*a i d)
    (cost : ∀ x d t, c (step x d t) = c x + t*b d)
    (dirs : List D) (rows : List I)
    (no : ¬∃ x, (∀ i ∈ rows, v i x ≤ 0) ∧ 0 < c x) :
    ∃ w : List (F × I), (∀ z ∈ w, 0 ≤ z.1 ∧ z.2 ∈ rows) ∧
      ∀ d ∈ dirs, atoms w (fun i => a i d) = b d := by
  classical
  let R := F × List (F × I)
  let mix := fun (t : F) (r : R) (u : F) (s : R) =>
    (t*r.1+u*s.1, scaled t r.2 ++ scaled u s.2)
  let ev := fun (r : R) (x : V) => r.1*(1-c x)+atoms r.2 (fun i => v i x)
  let sl := fun (r : R) (d : D) => -(r.1*b d)+atoms r.2 (fun i => a i d)
  let valid := fun (r : R) => 0 ≤ r.1 ∧ ∀ z ∈ r.2, 0 ≤ z.1 ∧ z.2 ∈ rows
  let single := fun i : I => ((0 : F),[((1 : F),i)])
  apply Classical.byContradiction
  intro absent
  have zeroBound (r : R) (ok : valid r) (hz : ∀ d ∈ dirs, sl r d = 0) : ev r origin ≤ 0 := by
    have e : atoms r.2 (fun i => v i origin) = 0 := by
      rw [atoms_congr r.2 (f := fun i => v i origin) (g := fun _ => 0) (fun z _ => v0 z.2),
        atoms_zero]
    dsimp [ev]; rw [c0,e]
    by_cases hp : 0 < r.1
    · exfalso; apply absent
      refine ⟨scaled r.1⁻¹ r.2,?_,?_⟩
      · intro z hz'; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz'
        exact ⟨OrderedRing.mul_nonneg (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hp))
          (ok.2 w hw).1,(ok.2 w hw).2⟩
      · intro d hd; rw [atoms_scaled]
        have h := hz d hd; dsimp [sl] at h
        rw [show atoms r.2 (fun i => a i d) = r.1*b d by grind only, ← Semiring.mul_assoc,
          Field.inv_mul_cancel (show r.1 ≠ 0 by grind only), Semiring.one_mul]
    · grind only
  obtain ⟨x,hx⟩ := eliminate origin step ev sl mix (by
    intro r x d t; dsimp [ev,sl]; rw [cost]
    rw [atoms_congr r.2 (f := fun i => v i (step x d t))
      (g := fun i => v i x + t*a i d) (fun z _ => move z.2 x d t)]
    have h := atoms_lin r.2 1 t (fun i => v i x) (fun i => a i d)
    simp only [Semiring.one_mul] at h; rw [h]; grind only)
    (by intro t r u s x; dsimp [ev,mix]; rw [atoms_append,atoms_scaled,atoms_scaled]; grind only)
    (by intro t r u s d; dsimp [sl,mix]; rw [atoms_append,atoms_scaled,atoms_scaled]; grind only)
    dirs valid (by
      rintro t r u s ht ⟨hr,hr'⟩ hu ⟨hs,hs'⟩
      refine ⟨by dsimp [mix]; have := OrderedRing.mul_nonneg ht hr
                 have := OrderedRing.mul_nonneg hu hs; grind only,?_⟩
      intro z hz; rcases List.mem_append.mp hz with h | h
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
        exact ⟨OrderedRing.mul_nonneg ht (hr' w hw).1,(hr' w hw).2⟩
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
        exact ⟨OrderedRing.mul_nonneg hu (hs' w hw).1,(hs' w hw).2⟩)
    zeroBound (((1,[]) : R) :: rows.map single) (by
      intro r hr; rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨by grind only,by simp⟩
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
        refine ⟨Std.le_refl _,?_⟩; intro z hz
        have he : z = (1,i) := List.mem_singleton.mp hz
        subst z; exact ⟨by grind only,hi⟩)
  apply no
  refine ⟨x,fun i hi => ?_,?_⟩
  · have h := hx (single i) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
    simp only [single,ev,atoms_cons,atoms_nil] at h; grind only
  · have h := hx (1,[]) (by simp)
    simp only [ev,atoms_nil] at h; grind only

/-- Finite homogeneous Farkas alternative, including zero rows or columns. -/
theorem farkas {m d : Nat} (A : Fin m → Fin d → F) (c : Fin d → F) :
    (¬ ∃ x : Fin d → F, (∀ i, fsum (fun j => A i j*x j) ≤ 0) ∧
      0 < fsum (fun j => c j*x j)) ↔
    ∃ y : Fin m → F, (∀ i, 0 ≤ y i) ∧ ∀ j, fsum (fun i => y i*A i j) = c j := by
  classical
  let dot := fun (r x : Fin d → F) => fsum (fun j => r j*x j)
  let step := fun (x : Fin d → F) (k : Fin d) (t : F) j => x j + if k=j then t else 0
  have moved (r x : Fin d → F) (k : Fin d) (t : F) : dot r (step x k t) = dot r x+t*r k := by
    unfold dot
    rw [fsum_congr (g := fun j => r j*x j+(if k=j then t*r k else 0)) (fun j => by
      dsimp [step]; by_cases h : k=j <;> simp [h] <;> grind only), fsum_add,fsum_indicator]
  have dz (r : Fin d → F) : dot r (fun _ => 0) = 0 := by
    simp only [dot, Semiring.mul_zero, fsum_const]
  constructor
  · intro no
    obtain ⟨w,hw,eqn⟩ := directionsDual (fun _ : Fin d => (0 : F)) step (fun i => dot (A i))
      A (dot c) c (fun i => dz (A i)) (dz c) (fun i => moved (A i)) (moved c)
      (List.finRange d) (List.finRange m) (fun ⟨x,h,hc⟩ =>
        no ⟨x,fun i => h i (List.mem_finRange _),hc⟩)
    let unit := fun i k : Fin m => if i=k then (1 : F) else 0
    refine ⟨fun i => atoms w (unit i),?_,?_⟩
    · intro i
      have aux (ws : List (F × Fin m)) (hh : ∀ z ∈ ws, 0 ≤ z.1) : 0 ≤ atoms ws (unit i) := by
        induction ws with
        | nil => exact Std.le_refl _
        | cons z zs ih =>
          have := ih (fun z hz => hh z (by simp [hz]))
          have := OrderedRing.mul_nonneg (hh z (by simp)) (show 0 ≤ unit i z.2 by
            unfold unit; split <;> grind only)
          change 0 ≤ z.1*unit i z.2+atoms zs (unit i); grind only
      exact aux w (fun z hz => (hw z hz).1)
    · intro j
      suffices aux : ∀ ws : List (F × Fin m),
          fsum (fun i => atoms ws (unit i)*A i j) = atoms ws (fun i => A i j) by
        exact (aux _).trans (eqn j (List.mem_finRange _))
      intro ws; induction ws with
      | nil => simp only [atoms_nil, Semiring.zero_mul, fsum_const, Semiring.mul_zero]
      | cons v vs ih =>
        change fsum (fun i => (v.1*unit i v.2+atoms vs (unit i))*A i j) = _
        rw [fsum_congr (g := fun i => (if v.2=i then v.1*A v.2 j else 0)+
          atoms vs (unit i)*A i j) (fun i => by
            by_cases h : v.2=i
            · subst i; simp only [unit,ite_true]; grind only
            · have h' : i ≠ v.2 := Ne.symm h
              simp only [unit,h,h',ite_false]; grind only),
          fsum_add,fsum_indicator,ih]; rfl
  · rintro ⟨y,hy,he⟩ ⟨x,hx,hc⟩
    have heq : dot c x = fsum (fun i => y i*dot (A i) x) := by
      unfold dot
      rw [fsum_congr (g := fun j => fsum (fun i => y i*A i j*x j)) (fun j => by
        rw [← he j]
        calc
          _ = x j * fsum (fun i => y i*A i j) := by grind only
          _ = _ := by rw [← fsum_scale]; exact fsum_congr fun _ => by grind only),fsum_swap]
      apply fsum_congr; intro i; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only
    have nn := fsum_mono (g := fun _ : Fin m => (0 : F)) (fun i =>
      show y i*dot (A i) x ≤ 0 from by
        have := OrderedRing.mul_le_mul_of_nonneg_left (hx i) (hy i); simpa only [Semiring.mul_zero] using this)
    rw [fsum_const,Semiring.mul_zero,← heq] at nn
    exact (Std.not_lt_of_ge nn) hc


/-- Exactly one of the improving-direction and multiplier systems is feasible. -/
theorem farkas_alternative {m d : Nat} (A : Fin m → Fin d → F) (c : Fin d → F) :
    let primal := ∃ x : Fin d → F, (∀ i, fsum (fun j => A i j*x j) ≤ 0) ∧
      0 < fsum (fun j => c j*x j)
    let dual := ∃ y : Fin m → F, (∀ i, 0 ≤ y i) ∧ ∀ j, fsum (fun i => y i*A i j) = c j
    (primal ∨ dual) ∧ ¬(primal ∧ dual) := by
  dsimp only
  have eqn := farkas A c
  exact ⟨(Classical.em _).elim Or.inl (fun h => Or.inr (eqn.mp h)),
    fun ⟨p,q⟩ => eqn.mpr q p⟩


abbrev Pair (n : Nat) := Fin n × Fin n
abbrev Triple (n : Nat) := Fin n × Fin n × Fin n
abbrev Kernel (n : Nat) (F : Type) := Fin n → Fin n → F

def mean {n : Nat} (μ f : Fin n → F) : F := fsum fun i => μ i*f i
def degree {n : Nat} (μ : Fin n → F) (W : Kernel n F) (i : Fin n) := mean μ (W i)
def density {n : Nat} (μ : Fin n → F) (W : Kernel n F) := mean μ (degree μ W)
def slots {n : Nat} (t : Triple n) (f : Fin n → F) := f t.1+f t.2.1+f t.2.2
def Occupied {n : Nat} (W : Kernel n F) (t : Triple n) : Prop :=
  0 < W t.1 t.2.1 ∧ 0 < W t.2.1 t.2.2 ∧ 0 < W t.2.2 t.1
def Tight {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F) (t : Triple n) : Prop :=
  Occupied W t ∧ slots t (degree μ W) = β
def Capped {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F) : Prop :=
  ∀ t, Occupied W t → slots t (degree μ W) ≤ β
def Symmetric {n : Nat} (W : Kernel n F) : Prop := ∀ i j, W i j = W j i
def Box {n : Nat} (W : Kernel n F) : Prop := ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1

def NoImprovingFirstVariation {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F) : Prop :=
  ¬∃ H : Kernel n F, Symmetric H ∧
    (∀ i j, W i j = 0 → 0 ≤ H i j) ∧ (∀ i j, W i j = 1 → H i j ≤ 0) ∧
    (∀ t, Tight μ W β t → slots t (degree μ H) ≤ 0) ∧ 0 < density μ H

section Algebra
omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

private theorem sum_eq {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    fsum f = fsum g := congrArg fsum (funext h)

private theorem sum_lin {n : Nat} (a b : F) (f g : Fin n → F) :
    fsum (fun i => a*f i + b*g i) = a*fsum f + b*fsum g := by
  rw [fsum_add,fsum_scale,fsum_scale]

private theorem mean_lin {n : Nat} (μ : Fin n → F) (a b : F) (f g : Fin n → F) :
    mean μ (fun i => a*f i+b*g i) = a*mean μ f+b*mean μ g := by
  unfold mean
  rw [sum_eq (g := fun i => a*(μ i*f i)+b*(μ i*g i)) (fun _ => by grind only),sum_lin]

private theorem mean_const {n : Nat} (μ : Fin n → F) (a : F) :
    mean μ (fun _ => a) = a*fsum μ := by
  unfold mean; rw [← fsum_scale]; exact sum_eq fun _ => by grind only

private theorem deg_move {n : Nat} (μ : Fin n → F) (H J : Kernel n F) (t : F) (i : Fin n) :
    degree μ (fun u v => H u v+t*J u v) i = degree μ H i+t*degree μ J i := by
  simpa only [degree,Semiring.one_mul] using mean_lin μ 1 t (H i) (J i)

private theorem density_move {n : Nat} (μ : Fin n → F) (H J : Kernel n F) (t : F) :
    density μ (fun u v => H u v+t*J u v) = density μ H+t*density μ J := by
  unfold density
  rw [funext (deg_move μ H J t)]
  simpa only [Semiring.one_mul] using mean_lin μ 1 t (degree μ H) (degree μ J)

private theorem slots_lin {n : Nat} (t : Triple n) (a b : F) (f g : Fin n → F) :
    slots t (fun i => a*f i+b*g i) = a*slots t f+b*slots t g := by unfold slots; grind only

private def unit {n : Nat} (a i : Fin n) : F := if a=i then 1 else 0

private theorem unit_sym {n : Nat} (i j : Fin n) : unit i j = (unit j i : F) := by
  by_cases h : i=j <;> simp [unit,h,Ne.symm]

private theorem unit_test {n : Nat} (i : Fin n) (f : Fin n → F) :
    fsum (fun j => unit j i*f j) = f i := by
  rw [sum_eq (fun j => congrArg (· * f j) (unit_sym j i))]; exact fsum_indicator_mul i f

private theorem mean_unit {n : Nat} (μ : Fin n → F) (a : Fin n) : mean μ (unit a) = μ a := by
  unfold mean
  rw [sum_eq (g := fun i => unit a i*μ i) (fun _ => by grind only)]
  exact fsum_indicator_mul a μ

private def spike {n : Nat} (e : Pair n) (i j : Fin n) : F :=
  unit e.1 i*unit e.2 j+unit e.2 i*unit e.1 j

private theorem spike_deg {n : Nat} (μ : Fin n → F) (e : Pair n) (i : Fin n) :
    degree μ (spike e) i = μ e.2*unit e.1 i + μ e.1*unit e.2 i := by
  unfold degree spike
  rw [mean_lin,mean_unit,mean_unit]; grind only

private theorem spike_density {n : Nat} (μ : Fin n → F) (e : Pair n) :
    density μ (spike e) = 2*μ e.1*μ e.2 := by
  unfold density; rw [funext (spike_deg μ e),mean_lin,mean_unit,mean_unit]; grind only

end Algebra

def totalMarkedMass {n : Nat} (w : List (F × Triple n)) := atoms w fun _ => (1 : F)
def marginal {n : Nat} (w : List (F × Triple n)) (i : Fin n) := atoms w fun t => slots t (unit i)
def price {n : Nat} (μ : Fin n → F) (w : List (F × Triple n)) (i : Fin n) := marginal w i / μ i

/-- The value of the atomic measure on a specified ordered triple. -/
def weightAt {n : Nat} (w : List (F × Triple n)) (t : Triple n) :=
  atoms w fun u => if t=u then 1 else 0

private theorem atoms_order {I : Type} (w : List (F × I)) {f g : I → F}
    (h : ∀ z ∈ w, 0 ≤ z.1 ∧ f z.2 ≤ g z.2) : atoms w f ≤ atoms w g := by
  induction w with
  | nil => exact Std.le_refl _
  | cons z zs ih =>
    have h' := h z (by simp)
    exact OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left h'.2 h'.1)
      (ih (fun v hv => h v (by simp [hv])))

private theorem marg_spec {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i)
    (w : List (F × Triple n)) (i : Fin n) : μ i*price μ w i = marginal w i := by
  have h := Field.div_mul_cancel (x := marginal w i) (y := μ i) (by have := hp i; grind only)
  unfold price; grind only

/-- Exact three-slot marginal, tested against an arbitrary vertex function. -/
theorem marginal_test {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i)
    (w : List (F × Triple n)) (f : Fin n → F) :
    mean μ (fun i => price μ w i*f i) = atoms w (fun t => slots t f) := by
  unfold mean
  rw [sum_eq (g := fun i => marginal w i*f i) (fun i => by rw [← marg_spec μ hp]; grind only)]
  have hs (t : Triple n) : fsum (fun i => slots t (unit i)*f i) = slots t f := by
    unfold slots
    rw [sum_eq (g := fun i => unit i t.1*f i+unit i t.2.1*f i+unit i t.2.2*f i)
      (fun _ => by grind only), fsum_add,fsum_add,unit_test,unit_test,unit_test]
  induction w with
  | nil => simp only [marginal,atoms_nil,Semiring.zero_mul,fsum_const,Semiring.mul_zero]
  | cons z zs ih =>
    rw [sum_eq (g := fun i => z.1*(slots z.2 (unit i)*f i)+marginal zs i*f i) (fun i => by
      change (z.1*slots z.2 (unit i)+marginal zs i)*f i = _; grind only),
      fsum_add,fsum_scale,hs,ih]; rfl

theorem mean_price {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i) (w : List (F × Triple n)) :
    mean μ (price μ w) = 3*totalMarkedMass w := by
  have h := marginal_test μ hp w (fun _ => 1)
  simp only [Semiring.mul_one] at h; rw [h]
  have e := atoms_lin w 3 0 (fun _ => 1) (fun _ => 0)
  rw [atoms_congr w (f := fun t => slots t (fun _ => 1))
    (g := fun _ => 3*(1 : F)+0*0) (fun _ _ => by unfold slots; grind only)]
  unfold totalMarkedMass; grind only

theorem paid_degree {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i)
    (W : Kernel n F) (β : F) (w : List (F × Triple n))
    (supp : ∀ z ∈ w, Tight μ W β z.2) :
    mean μ (fun i => price μ w i*degree μ W i) = β*totalMarkedMass w := by
  rw [marginal_test μ hp]
  have e := atoms_lin w β 0 (fun _ => 1) (fun _ => 0)
  rw [atoms_congr w (f := fun t => slots t (degree μ W)) (g := fun _ => β*1+0*0)
    (fun z hz => by rw [(supp z hz).2]; grind only)]
  unfold totalMarkedMass; grind only

/-- The complement integral subtracts the paid degree once, not twice. -/
theorem complement_paid {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    (W : Kernel n F) (β : F) (w : List (F × Triple n))
    (supp : ∀ z ∈ w, Tight μ W β z.2) :
    mean μ (fun i => mean μ (fun j => (1-W i j)*price μ w i)) =
      3*totalMarkedMass w-β*totalMarkedMass w := by
  have row i : mean μ (fun j => (1-W i j)*price μ w i) =
      1*price μ w i+(-1)*(price μ w i*degree μ W i) := by
    rw [show (fun j => (1-W i j)*price μ w i) =
      (fun j => price μ w i*(1 : F)+(-price μ w i)*W i j) from funext (fun _ => by grind only),
      mean_lin,mean_const,one]; unfold degree; grind only
  rw [funext row,mean_lin,mean_price μ hp,paid_degree μ hp W β w supp]; grind only

/-- Lower box, upper box, or triangle cap. -/
private abbrev Row (n : Nat) := Sum (Pair n) (Sum (Pair n) (Triple n))

private def pairs (n : Nat) : List (Pair n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)

private theorem pair_mem {n : Nat} (e : Pair n) : e ∈ pairs n :=
  List.mem_flatMap.mpr ⟨e.1,List.mem_finRange _,List.mem_map.mpr ⟨e.2,List.mem_finRange _,rfl⟩⟩

private def triples (n : Nat) : List (Triple n) :=
  (List.finRange n).flatMap fun i => (pairs n).map fun e => (i,e)

private theorem triple_mem {n : Nat} (t : Triple n) : t ∈ triples n :=
  List.mem_flatMap.mpr ⟨t.1,List.mem_finRange _,List.mem_map.mpr ⟨t.2,pair_mem _,rfl⟩⟩

private def allRows (n : Nat) : List (Row n) :=
  (pairs n).map .inl ++ (pairs n).map (fun e => .inr (.inl e)) ++
    (triples n).map (fun t => .inr (.inr t))

private theorem row_mem {n : Nat} (r : Row n) : r ∈ allRows n := by
  rcases r with e | (e | t) <;> simp [allRows,pair_mem,triple_mem]

private def active {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F) : Row n → Prop
  | .inl e => W e.1 e.2 = 0
  | .inr (.inl e) => W e.1 e.2 = 1
  | .inr (.inr t) => Tight μ W β t

private def rowVal {n : Nat} (μ : Fin n → F) (H : Kernel n F) : Row n → F
  | .inl e => -H e.1 e.2
  | .inr (.inl e) => H e.1 e.2
  | .inr (.inr t) => slots t (degree μ H)

private def marks {n : Nat} (w : List (F × Row n)) : List (F × Triple n) :=
  w.filterMap fun z => match z.2 with
    | .inr (.inr t) => some (z.1,t)
    | _ => none

private def capOnly {n : Nat} (f : Triple n → F) : Row n → F
  | .inr (.inr t) => f t
  | _ => 0

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem marks_test {n : Nat} (w : List (F × Row n)) (f : Triple n → F) :
    atoms (marks w) f = atoms w (capOnly f) := by
  induction w with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨b,r⟩ := z
    rcases r with e | (e | t) <;>
      simp only [marks,List.filterMap_cons,atoms_cons,capOnly] at ih ⊢ <;> grind only

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem marks_active {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F)
    (w : List (F × Row n)) (h : ∀ z ∈ w, 0 ≤ z.1 ∧ active μ W β z.2) :
    ∀ z ∈ marks w, 0 ≤ z.1 ∧ Tight μ W β z.2 := by
  intro z hz
  obtain ⟨⟨b,r⟩,hr,he⟩ := List.mem_filterMap.mp hz
  have hh := h (b,r) hr
  rcases r with e | (e | t) <;> simp only [Option.some.injEq,reduceCtorEq] at he
  all_goals first | contradiction | subst z; exact hh

def Complementary {n : Nat} (W : Kernel n F) (p : Fin n → F) : Prop :=
  ∀ i j, (W i j < 1 → 1 ≤ p i+p j) ∧ (0 < W i j → p i+p j ≤ 1)

private theorem spike_nonneg {n : Nat} (e k : Pair n) : 0 ≤ (spike e k.1 k.2 : F) := by
  have h (i j : Fin n) : 0 ≤ (unit i j : F) := by unfold unit; split <;> grind only
  have h₁ := OrderedRing.mul_nonneg (h e.1 k.1) (h e.2 k.2)
  have h₂ := OrderedRing.mul_nonneg (h e.2 k.1) (h e.1 k.2)
  unfold spike; grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem spike_zero {n : Nat} (W : Kernel n F) (sym : Symmetric W) (e k : Pair n)
    (hne : W e.1 e.2 ≠ W k.1 k.2) : (spike e k.1 k.2 : F) = 0 := by
  have h := sym k.1 k.2
  unfold spike unit
  split <;> split <;> split <;> split <;> grind only

private theorem mark_spike {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i)
    (w : List (F × Triple n)) (e : Pair n) :
    atoms w (fun t => slots t (degree μ (spike e))) =
      (μ e.1*μ e.2)*(price μ w e.1+price μ w e.2) := by
  rw [funext (spike_deg μ e),atoms_congr w (f := fun t => slots t _)
    (g := fun t => μ e.2*slots t (unit e.1)+μ e.1*slots t (unit e.2))
    (fun z _ => slots_lin z.2 _ _ _ _),atoms_lin]
  change μ e.2*marginal w e.1+μ e.1*marginal w e.2 = _
  rw [← marg_spec μ hp,← marg_spec μ hp]; grind only

/-- Fixed-mass stationarity yields nonnegative tight marks and all pair signs.
The objective is scaled by one half so an interior pair has price sum one. -/
theorem extremal_marks {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i) (W : Kernel n F)
    (sym : Symmetric W) (β : F) (no : NoImprovingFirstVariation μ W β) :
    ∃ w : List (F × Triple n), (∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2) ∧
      Complementary W (price μ w) := by
  classical
  let V := {H : Kernel n F // Symmetric H}
  let origin : V := ⟨fun _ _ => 0,fun _ _ => rfl⟩
  let step := fun (x : V) (e : Pair n) (t : F) =>
    (⟨fun i j => x.val i j+t*spike e i j,fun i j => by
      change x.val i j+t*spike e i j = x.val j i+t*spike e j i
      rw [x.property i j]; unfold spike; grind only⟩ : V)
  let rows := (allRows n).filter fun r => decide (active μ W β r)
  have mem (r : Row n) : r ∈ rows ↔ active μ W β r := by simp [rows,row_mem]
  have zerodeg (i : Fin n) : degree μ origin.val i = 0 := by
    change mean μ (fun _ => 0) = _; rw [mean_const]; grind only
  have h2 : (2 : F)⁻¹*2 = 1 := Field.inv_mul_cancel (by grind only)
  have h2p : (0 : F) < (2 : F)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr (by grind only)
  obtain ⟨w,hw,eqn⟩ := directionsDual origin step (fun r x => rowVal μ x.val r)
    (fun r e => rowVal μ (spike e) r) (fun x => (2 : F)⁻¹*density μ x.val)
    (fun e => (2 : F)⁻¹*density μ (spike e)) (by
      intro r; rcases r with e | (e | t)
      · change -(0 : F) = 0; grind only
      · rfl
      · change slots t (degree μ origin.val) = 0
        simp only [slots,zerodeg]; grind only)
    (by unfold density; rw [funext zerodeg,mean_const]; grind only)
    (by intro r x e t; rcases r with k | (k | k)
        · change -(x.val k.1 k.2+t*spike e k.1 k.2) = _; dsimp [rowVal]; grind only
        · rfl
        ·
          change slots k (degree μ (fun i j => x.val i j+t*spike e i j)) = _
          rw [funext (deg_move μ x.val (spike e) t)]
          simpa only [rowVal,Semiring.one_mul] using slots_lin k 1 t (degree μ x.val) (degree μ (spike e)))
    (by intro x e t; change (2 : F)⁻¹*density μ (fun i j => x.val i j+t*spike e i j) = _
        rw [density_move]; grind only) (pairs n) rows (by
      rintro ⟨x,h,hc⟩
      apply no
      refine ⟨x.val,x.property,fun i j hz => ?_,fun i j ho => ?_,fun t ht => ?_,?_⟩
      · have hh := h (.inl (i,j)) ((mem _).mpr hz); change -x.val i j ≤ 0 at hh; grind only
      · exact h (.inr (.inl (i,j))) ((mem _).mpr ho)
      · exact h (.inr (.inr t)) ((mem _).mpr ht)
      · apply Classical.byContradiction; intro hn
        have := OrderedRing.mul_le_mul_of_nonneg_left (show density μ x.val ≤ 0 by grind only)
          (Std.le_of_lt h2p)
        grind only)
  have good (z) (hz : z ∈ w) := And.intro (hw z hz).1 ((mem _).mp (hw z hz).2)
  refine ⟨marks w, marks_active μ W β w good,?_⟩
  intro i j
  let e : Pair n := (i,j)
  let test := fun t => slots t (degree μ (spike e))
  have st := eqn e (pair_mem _)
  rw [spike_density] at st
  have calib : (2 : F)⁻¹*(2*μ e.1*μ e.2) = μ i*μ j := calc
    _ = ((2 : F)⁻¹*2)*μ i*μ j := by dsimp [e]; grind only
    _ = _ := by rw [h2]; grind only
  rw [calib] at st
  have pay : atoms w (capOnly test) = μ i*μ j*(price μ (marks w) i+price μ (marks w) j) := by
    rw [← marks_test]; exact mark_spike μ hp (marks w) e
  have pp := OrderedRing.mul_pos (hp i) (hp j)
  constructor
  · intro nonfull
    have le := atoms_order w (f := rowVal μ (spike e)) (g := capOnly test) (by
      intro z hz; refine ⟨(good z hz).1,?_⟩
      have act := (good z hz).2
      generalize hr : z.2 = r
      rw [hr] at act
      rcases r with k | (k | k)
      · change -spike e k.1 k.2 ≤ 0; have := spike_nonneg (F := F) e k; grind only
      · change W k.1 k.2 = 1 at act
        change spike e k.1 k.2 ≤ 0; rw [spike_zero W sym e k (by change W i j ≠ _; grind only)]
        exact Std.le_refl _
      · exact Std.le_refl _)
    rw [st,pay] at le
    apply Classical.byContradiction; intro h
    have := OrderedRing.mul_lt_mul_of_pos_left
      (show price μ (marks w) i+price μ (marks w) j < 1 by grind only) pp
    grind only
  · intro occupied
    have le := atoms_order w (f := capOnly test) (g := rowVal μ (spike e)) (by
      intro z hz; refine ⟨(good z hz).1,?_⟩
      have act := (good z hz).2
      generalize hr : z.2 = r
      rw [hr] at act
      rcases r with k | (k | k)
      · change W k.1 k.2 = 0 at act
        change 0 ≤ -spike e k.1 k.2; rw [spike_zero W sym e k (by change W i j ≠ _; grind only)]
        grind only
      · exact spike_nonneg e k
      · exact Std.le_refl _)
    rw [st,pay] at le
    apply Classical.byContradiction; intro h
    have := OrderedRing.mul_lt_mul_of_pos_left
      (show 1 < price μ (marks w) i+price μ (marks w) j by grind only) pp
    grind only


def tripleIntegral {n : Nat} (mass f : Triple n → F) : F :=
  fsum fun i => fsum fun j => fsum fun k => mass (i,j,k)*f (i,j,k)

section Tables
omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

private theorem delta3 {n : Nat} (v : Triple n) (b : F) :
    (fsum fun i => fsum fun j => fsum fun k => if v=(i,j,k) then b else 0) = b := by
  obtain ⟨i₀,j₀,k₀⟩ := v
  rw [sum_eq (g := fun i => if i₀=i then b else 0) (fun i => ?_),fsum_indicator]
  by_cases h : i₀=i
  · subst i; simp only [ite_true,Prod.mk.injEq,true_and]
    rw [sum_eq (g := fun j => if j₀=j then b else 0) (fun j => ?_),fsum_indicator]
    by_cases h : j₀=j
    · subst j; simp only [ite_true,true_and]; exact fsum_indicator k₀ b
    · simp only [h,false_and,ite_false,fsum_const,Semiring.mul_zero]
  · simp only [Prod.mk.injEq,h,false_and,ite_false,fsum_const,Semiring.mul_zero]

/-- The sparse measure and its full ordered-triple array integrate every test identically. -/
theorem table_test {n : Nat} (w : List (F × Triple n)) (f : Triple n → F) :
    tripleIntegral (weightAt w) f = atoms w f := by
  have point (t : Triple n) :
      (fsum fun i => fsum fun j => fsum fun k => if t=(i,j,k) then f t else 0) = f t :=
    delta3 t (f t)
  have inner (i j k : Fin n) : atoms w (fun t => if t=(i,j,k) then f t else 0) =
      weightAt w (i,j,k)*f (i,j,k) := by
    let v : Triple n := (i,j,k)
    rw [atoms_congr w (f := fun t => if t=(i,j,k) then f t else 0)
      (g := fun t => f v*(if v=t then 1 else 0)+0*0) (fun z _ => by
        change (if z.2=v then f z.2 else 0) = _
        by_cases e : z.2=v
        · rw [e]; simp only [ite_true]; grind only
        · simp only [e,Ne.symm e,ite_false]; grind only),atoms_lin]
    change f v*weightAt w v+0*_ = weightAt w v*f v; grind only
  symm
  rw [atoms_congr w (f := f) (g := fun t => fsum fun i => fsum fun j =>
    fsum fun k => if t=(i,j,k) then f t else 0) (fun z _ => (point z.2).symm),atoms_fsum]
  apply sum_eq; intro i; rw [atoms_fsum]
  apply sum_eq; intro j; rw [atoms_fsum]; exact sum_eq (inner i j)

end Tables

theorem table_support {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F)
    (w : List (F × Triple n)) (h : ∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2) (t : Triple n) :
    0 ≤ weightAt w t ∧ (¬ Tight μ W β t → weightAt w t = 0) := by
  constructor
  · rw [← atoms_zero w]
    exact atoms_order w (fun z hz => ⟨(h z hz).1,by split <;> grind only⟩)
  · intro hn
    unfold weightAt
    rw [atoms_congr w (f := fun u => if t=u then 1 else 0) (g := fun _ => 0) (fun z hz => by
      have hne : t ≠ z.2 := fun e => hn (e ▸ (h z hz).2)
      simp [hne]),atoms_zero]

def multiplicity {n : Nat} (i : Fin n) (t : Triple n) : F := slots t (unit i)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem price_as_table {n : Nat} (μ : Fin n → F) (w : List (F × Triple n)) (i : Fin n) :
    price μ w i = (μ i)⁻¹*tripleIntegral (weightAt w) (multiplicity i) := by
  rw [table_test]; unfold price marginal multiplicity; rw [Field.div_eq_mul_inv]; grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem mean_swap {n : Nat} (μ : Fin n → F) (f : Fin n → Fin n → F) :
    mean μ (fun i => mean μ (f i)) = mean μ (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [sum_eq (g := fun i => fsum fun j => μ i*(μ j*f i j)) (fun i => (fsum_scale ..).symm),
    fsum_swap]
  apply sum_eq; intro j; rw [← fsum_scale]; exact sum_eq fun _ => by grind only

def rowCost {n : Nat} (μ : Fin n → F) (W : Kernel n F) (p : Fin n → F) (a : Fin n) :=
  mean μ fun j => W a j*(1-p j)

/-- Averaging the actual row costs gives the global balance. No common row
cost follows from perturbing entries while the cell masses stay fixed. -/
theorem average_row_cost {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i) (W : Kernel n F)
    (sym : Symmetric W) (β : F) (w : List (F × Triple n)) (h : ∀ z ∈ w, Tight μ W β z.2) :
    mean μ (rowCost μ W (price μ w)) = density μ W-β*totalMarkedMass w := by
  unfold rowCost
  rw [mean_swap]
  have row j : mean μ (fun i => W i j*(1-price μ w j)) =
      1*degree μ W j+(-1)*(price μ w j*degree μ W j) := by
    rw [show (fun i => W i j*(1-price μ w j)) =
      (fun i => 1*W j i+(-price μ w j)*W j i) from funext (fun i => by rw [sym i j]; grind only),
      mean_lin]; unfold degree; grind only
  rw [funext row,mean_lin,paid_degree μ hp W β w h]; unfold density; grind only

def weightedMean {n : Nat} (μ : Fin n → F) (one : fsum μ = 1) : MasterGlue.Mean (Fin n) F where
  val := mean μ
  integrable _ := True
  typical _ := True
  affine {f g h} a b k _ _ eqn := by
    refine ⟨trivial,?_⟩
    rw [show h = (fun i => 1*(a*f i+b*g i)+1*k) from funext (fun i => by
      rw [eqn i trivial]; grind only),mean_lin,mean_lin,mean_const,one]; grind only

/-- Its window predicate is the actual marked marginal on *all* vertex tests. -/
def anchorStar {n : Nat} (μ : Fin n → F) (one : fsum μ = 1) (W : Kernel n F)
    (w : List (F × Triple n)) (a : Fin n) : MasterGlue.Star F where
  V := Fin n
  μ := weightedMean μ one
  p := price μ w
  f := W a
  q := price μ w a
  oldWindowPrice q := ∀ f, mean μ (fun i => q i*f i) = atoms w (fun t => slots t f)

theorem anchored_inputs {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    (W : Kernel n F) (box : Box W) (w : List (F × Triple n))
    (comp : Complementary W (price μ w)) (a : Fin n) :
    MasterGlue.StarInputs (anchorStar μ one W w a) (degree μ W a)
      (rowCost μ W (price μ w) a) (totalMarkedMass w) where
  windows := marginal_test μ hp w
  spoke i _ := ⟨box a i,(comp a i).2,(comp a i).1⟩
  intF := trivial
  intRow := trivial
  intP := trivial
  degree := rfl
  row := rfl
  total := mean_price μ hp w

/-- One measure serves every pair and every anchor. The row scalar belongs to
that anchor; it need not equal its average. -/
theorem extremal_star_laws {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) (W : Kernel n F) (sym : Symmetric W) (box : Box W)
    (β : F) (no : NoImprovingFirstVariation μ W β) :
    ∃ w : List (F × Triple n), (∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2) ∧
      Complementary W (price μ w) ∧
      (∀ i j, 0 < W i j → W i j < 1 → price μ w i+price μ w j=1) ∧
      ∀ a, MasterGlue.StarInputs (anchorStar μ one W w a) (degree μ W a)
        (rowCost μ W (price μ w) a) (totalMarkedMass w) ∧
        MasterGlue.StarLaws (anchorStar μ one W w a) (degree μ W a)
          (rowCost μ W (price μ w) a) (totalMarkedMass w) := by
  obtain ⟨w,hs,hc⟩ := extremal_marks μ hp W sym β no
  refine ⟨w,hs,hc,fun i j lo hi => Std.le_antisymm ((hc i j).2 lo) ((hc i j).1 hi),?_⟩
  intro a; have h := anchored_inputs μ hp one W box w hc a
  exact ⟨h,MasterGlue.s2_star_filling h⟩


omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem mean_scale {n : Nat} (μ : Fin n → F) (a : F) (f : Fin n → F) :
    mean μ (fun i => a*f i) = a*mean μ f := by
  have h := mean_lin μ a 0 f f
  simpa only [Semiring.zero_mul,AddCommMonoid.add_zero] using h

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem mean_plus {n : Nat} (μ : Fin n → F) (f g : Fin n → F) :
    mean μ (fun i => f i+g i) = mean μ f+mean μ g := by
  simpa only [Semiring.one_mul] using mean_lin μ 1 1 f g

private theorem mean_mono {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i)
    {f g : Fin n → F} (h : ∀ i, f i ≤ g i) : mean μ f ≤ mean μ g :=
  fsum_mono (fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (Std.le_of_lt (hp i)))

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem pair_payment {n : Nat} (μ p : Fin n → F) (H : Kernel n F) (sym : Symmetric H) :
    mean μ (fun i => mean μ (fun j => (p i+p j)*H i j)) =
      2*mean μ (fun i => p i*degree μ H i) := by
  have row i : mean μ (fun j => (p i+p j)*H i j) =
      p i*degree μ H i + mean μ (fun j => p j*H i j) := by
    rw [show (fun j => (p i+p j)*H i j) = (fun j => p i*H i j+p j*H i j)
      from funext (fun _ => by grind only),mean_plus,mean_scale]; rfl
  rw [funext row,mean_plus,mean_swap μ (fun i j => p j*H i j)]
  have rev j : mean μ (fun i => p j*H i j) = p j*degree μ H j := by
    rw [show (fun i => p j*H i j) = (fun i => p j*H j i)
      from funext (fun i => by rw [sym i j]),mean_scale]; rfl
  rw [funext rev]; grind only

/-- Weak duality in physical coordinates. It also checks proposed marks without
running elimination: all three slots and the symmetry factor must agree. -/
theorem stationary_of_marks {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i)
    (W : Kernel n F) (box : Box W) (β : F) (w : List (F × Triple n))
    (supp : ∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2) (comp : Complementary W (price μ w)) :
    NoImprovingFirstVariation μ W β := by
  rintro ⟨H,sym,lower,upper,cap,pos⟩
  have edge i j : H i j ≤ (price μ w i+price μ w j)*H i j := by
    have bd := box i j
    by_cases hz : 0 < H i j
    · have nf : W i j < 1 := by
        have h := upper i j; grind only
      have h := OrderedRing.mul_le_mul_of_nonneg_right ((comp i j).1 nf) (Std.le_of_lt hz)
      simpa only [Semiring.one_mul] using h
    · by_cases eqn : H i j=0
      · rw [eqn,Semiring.mul_zero]; exact Std.le_refl _
      · have occ : 0 < W i j := by have h := lower i j; grind only
        have h := OrderedRing.mul_le_mul_of_nonneg_right ((comp i j).2 occ)
          (show 0 ≤ -H i j by grind only)
        grind only
  have le := mean_mono μ hp (fun i => mean_mono μ hp (edge i))
  change density μ H ≤ mean μ (fun i => mean μ (fun j => _)) at le
  rw [pair_payment μ (price μ w) H sym,marginal_test μ hp] at le
  have h := atoms_order w (f := fun t => slots t (degree μ H)) (g := fun _ => 0)
    (fun z hz => ⟨(supp z hz).1,cap z.2 (supp z hz).2⟩)
  rw [atoms_zero] at h; grind only

theorem fixed_mass_kkt_iff {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i)
    (W : Kernel n F) (sym : Symmetric W) (box : Box W) (β : F) :
    NoImprovingFirstVariation μ W β ↔ ∃ w : List (F × Triple n),
      (∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2) ∧ Complementary W (price μ w) :=
  ⟨extremal_marks μ hp W sym β,fun ⟨w,hs,hc⟩ => stationary_of_marks μ hp W box β w hs hc⟩


theorem price_nonnegative {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i)
    (w : List (F × Triple n)) (hw : ∀ z ∈ w, 0 ≤ z.1) (i : Fin n) : 0 ≤ price μ w i := by
  have incidence (t : Triple n) : 0 ≤ slots t (unit i : Fin n → F) := by
    have h (j : Fin n) : 0 ≤ (unit i j : F) := by unfold unit; split <;> grind only
    have := h t.1; have := h t.2.1; have := h t.2.2; unfold slots; grind only
  have h := atoms_order w (f := fun _ => 0) (g := fun t => slots t (unit i))
    (fun z hz => ⟨hw z hz,incidence z.2⟩)
  rw [atoms_zero] at h
  unfold price; rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg h (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (hp i)))

/-- The complete finite output. `mass` is an actual nonnegative array on all
ordered triples, and every displayed identity uses this one measure. -/
def Calibrated {n : Nat} (μ : Fin n → F) (one : fsum μ=1) (W : Kernel n F) (β : F)
    (w : List (F × Triple n)) : Prop :=
  let mass := weightAt w
  let p := price μ w
  let s := totalMarkedMass w
  (∀ t, 0 ≤ mass t ∧ (¬ Tight μ W β t → mass t=0)) ∧
  (∀ i, 0 ≤ p i ∧ p i = (μ i)⁻¹*tripleIntegral mass (multiplicity i)) ∧
  s = tripleIntegral mass (fun _ => 1) ∧ Complementary W p ∧
  (∀ i j, 0 < W i j → W i j < 1 → p i+p j=1) ∧
  mean μ p = 3*s ∧ mean μ (fun i => p i*degree μ W i) = β*s ∧
  mean μ (fun i => mean μ (fun j => (1-W i j)*p i)) = 3*s-β*s ∧
  mean μ (rowCost μ W p) = density μ W-β*s ∧
  (density μ W=1/2 → mean μ (rowCost μ W p)=1/2-β*s) ∧
  ∀ a, MasterGlue.StarInputs (anchorStar μ one W w a) (degree μ W a) (rowCost μ W p a) s ∧
    MasterGlue.StarLaws (anchorStar μ one W w a) (degree μ W a) (rowCost μ W p a) s

theorem calibrated_extraction {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i)
    (one : fsum μ=1) (W : Kernel n F) (sym : Symmetric W) (box : Box W) (β : F)
    (no : NoImprovingFirstVariation μ W β) : ∃ w, Calibrated μ one W β w := by
  obtain ⟨w,hs,hc,eqn,star⟩ := extremal_star_laws μ hp one W sym box β no
  have ht z hz := (hs z hz).2
  have row := average_row_cost μ hp W sym β w ht
  exact ⟨w,table_support μ W β w hs,fun i =>
      ⟨price_nonnegative μ hp w (fun z h => (hs z h).1) i,price_as_table μ w i⟩,
    (table_test w (fun _ => 1)).symm,hc,eqn,mean_price μ hp w,paid_degree μ hp W β w ht,
    complement_paid μ hp one W β w ht,row,fun h => by rw [row,h], star⟩

def FiniteExtraction (K : Type) [Field K] [LE K] [LT K] : Prop :=
  ∀ {n : Nat} (μ : Fin n → K), (∀ i, 0 < μ i) → ∀ (one : fsum μ=1) (W : Kernel n K),
    Symmetric W → Box W → ∀ β, NoImprovingFirstVariation μ W β → ∃ w, Calibrated μ one W β w

theorem real_and_rational_extraction : FiniteExtraction Real1033 ∧ FiniteExtraction Rat := by
  constructor <;> intro n μ hp one W sym box β no <;>
    exact calibrated_extraction μ hp one W sym box β no


namespace Rational

def μ3 (_ : Fin 3) : Rat := 1/3
def μ4 (_ : Fin 4) : Rat := 1/4
def triangle (r : Rat) (i j : Fin 3) : Rat := if i=j then 0 else r
def threeMarks : List (Rat × Triple 3) := [(1/6,(0,1,2))]

/-- Opposite sides of the matching have weight `3/4`, the two matching
edges have weight `1/2`, and all diagonal entries vanish. -/
def fourKernel (i j : Fin 4) : Rat :=
  if i=j then 0 else if i.val/2=j.val/2 then 1/2 else 3/4

def fourMarks : List (Rat × Triple 4) :=
  [(1/24,(1,2,3)),(1/24,(0,2,3)),(1/24,(0,1,3)),(1/24,(0,1,2))]

def mixedKernel (i j : Fin 3) : Rat :=
  if i=j then 0 else if i≠2 ∧ j≠2 then 1 else if i=0 ∨ j=0 then 3/4 else 1/2

/-- All parts of a rational control refer to the displayed kernel and measure. -/
def Control {n : Nat} (μ : Fin n → Rat) (one : fsum μ=1) (W : Kernel n Rat)
    (β : Rat) (w : List (Rat × Triple n)) : Prop :=
  (∀ i, 0 < μ i) ∧ Symmetric W ∧ Box W ∧ Capped μ W β ∧
  (∀ z ∈ w, 0 < z.1 ∧ Tight μ W β z.2) ∧ (∀ i, price μ w i = 1/2) ∧
  totalMarkedMass w = 1/6 ∧ Complementary W (price μ w) ∧ NoImprovingFirstVariation μ W β ∧
  ∀ a, MasterGlue.StarInputs (anchorStar μ one W w a) (degree μ W a)
    (rowCost μ W (price μ w) a) (totalMarkedMass w) ∧
    MasterGlue.StarLaws (anchorStar μ one W w a) (degree μ W a)
      (rowCost μ W (price μ w) a) (totalMarkedMass w)

private theorem control {n : Nat} (μ : Fin n → Rat) (hp : ∀ i, 0 < μ i) (one : fsum μ=1)
    (W : Kernel n Rat) (β : Rat) (w : List (Rat × Triple n)) (sym : Symmetric W)
    (box : Box W) (cap : Capped μ W β) (supp : ∀ z ∈ w, 0 < z.1 ∧ Tight μ W β z.2)
    (half : ∀ i, price μ w i=1/2) (mass : totalMarkedMass w=1/6) :
    Control μ one W β w := by
  have hc : Complementary W (price μ w) := by
    intro i j; rw [half,half]; exact ⟨fun _ => by decide +kernel,fun _ => by decide +kernel⟩
  refine ⟨hp,sym,box,cap,supp,half,mass,hc,stationary_of_marks μ hp W box β w
    (fun z hz => ⟨Std.le_of_lt (supp z hz).1,(supp z hz).2⟩) hc,fun a => ?_⟩
  have h := anchored_inputs μ hp one W box w hc a
  exact ⟨h,MasterGlue.s2_star_filling h⟩

private theorem threeControl (W : Kernel 3 Rat) (β : Rat) (sym : Symmetric W)
    (box : Box W) (cap : Capped μ3 W β) (tight : Tight μ3 W β (0,1,2)) :
    Control μ3 (by decide +kernel) W β threeMarks := by
  apply control μ3 (by decide +kernel) _ W β threeMarks sym box cap _ (by decide +kernel)
    (by decide +kernel)
  intro z hz
  have he : z = (1/6,(0,1,2)) := List.mem_singleton.mp hz
  subst z; exact ⟨by decide +kernel,tight⟩

/-- The first two entries use the correct caps for the proposed edge weights.
The third is the stationary loopless uniform triangle at cap `3/2`. -/
theorem triangle_controls :
    Control μ3 (by decide +kernel) (triangle (1/2)) 1 threeMarks ∧
    Control μ3 (by decide +kernel) (triangle 1) 2 threeMarks ∧
    Control μ3 (by decide +kernel) (triangle (3/4)) (3/2) threeMarks := by
  refine ⟨threeControl _ _ ?_ ?_ ?_ ?_,threeControl _ _ ?_ ?_ ?_ ?_,
    threeControl _ _ ?_ ?_ ?_ ?_⟩
  all_goals first
    | (unfold Symmetric; decide +kernel)
    | (unfold Box; decide +kernel)
    | (rintro ⟨i,j,k⟩; revert i j k; unfold Occupied; decide +kernel)
    | (unfold Tight Occupied; decide +kernel)

theorem four_control : Control μ4 (by decide +kernel) fourKernel (3/2) fourMarks := by
  apply control μ4 (by decide +kernel) _ _ _ _ (by unfold Symmetric; decide +kernel)
    (by unfold Box; decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  · rintro ⟨i,j,k⟩; revert i j k; unfold Occupied; decide +kernel
  · intro z hz
    simp only [fourMarks,List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> unfold Tight Occupied <;> decide +kernel

theorem mixed_control : Control μ3 (by decide +kernel) mixedKernel (3/2) threeMarks := by
  apply threeControl
  · unfold Symmetric; decide +kernel
  · unfold Box; decide +kernel
  · rintro ⟨i,j,k⟩; revert i j k; unfold Occupied; decide +kernel
  · unfold Tight Occupied; decide +kernel

theorem four_values :
    density μ4 fourKernel = 1/2 ∧ (∀ i, degree μ4 fourKernel i=1/2) ∧
    (∀ i, rowCost μ4 fourKernel (price μ4 fourMarks) i=1/4) ∧
    (∀ i j, i ≠ j → 0 < fourKernel i j ∧ fourKernel i j < 1) := by decide +kernel

/-- At `β=3/2` the proposed half triangle has an improving all-ones
direction; the full triangle violates the cap even before differentiation. -/
theorem proposed_triangle_obstructions :
    ¬ NoImprovingFirstVariation μ3 (triangle (1/2)) (3/2) ∧
    ¬ Capped μ3 (triangle 1) (3/2) := by
  constructor
  · intro no
    have nonfull : ∀ i j, triangle (1/2) i j ≠ 1 := by decide +kernel
    have slack : ∀ i j k, ¬Tight μ3 (triangle (1/2)) (3/2) (i,j,k) := by
      unfold Tight Occupied; decide +kernel
    apply no
    exact ⟨fun _ _ => 1,fun _ _ => rfl,fun _ _ _ => by change (0 : Rat) ≤ 1; decide +kernel,
      fun i j h => (nonfull i j h).elim,fun ⟨i,j,k⟩ ht => (slack i j k ht).elim,by decide +kernel⟩
  · intro cap
    have h := cap (0,1,2) (by unfold Occupied; decide +kernel)
    exact (by decide +kernel : ¬ slots (0,1,2) (degree μ3 (triangle 1)) ≤ 3/2) h

private theorem forced_half (W : Kernel 3 Rat) (p : Fin 3 → Rat) (hc : Complementary W p)
    (diag : ∀ i, W i i < 1) (edges : 0 < W 0 2 ∧ 0 < W 1 2) :
    p = fun _ => 1/2 := by
  have b (i : Fin 3) := (hc i i).1 (diag i)
  have h0 := b 0; have h1 := b 1; have h2 := b 2
  have a := (hc 0 2).2 edges.1; have c := (hc 1 2).2 edges.2
  funext i; have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi with rfl | rfl | rfl <;> grind only

/-- The factor-two assertion fails for **every** complementary marked measure
of this kernel, not just for the explicit witness. -/
theorem factor_two_impossible :
    ¬∃ w : List (Rat × Triple 3), Complementary (triangle (3/4)) (price μ3 w) ∧
      mean μ3 (fun i => mean μ3 (fun j => (1-triangle (3/4) i j)*price μ3 w i)) =
        3*totalMarkedMass w-2*(3/2)*totalMarkedMass w := by
  rintro ⟨w,comp,bad⟩
  have hh := forced_half _ _ comp (by decide +kernel) (by decide +kernel)
  rw [hh] at bad
  have value : mean μ3 (fun _i => mean μ3 (fun j => (1-triangle (3/4) _i j)*(1/2))) =
      1/4 := by decide +kernel
  rw [value] at bad; grind only

theorem mixed_rows :
    density μ3 mixedKernel=1/2 ∧ degree μ3 mixedKernel 0=7/12 ∧
    degree μ3 mixedKernel 1=1/2 ∧ degree μ3 mixedKernel 2=5/12 ∧
    rowCost μ3 mixedKernel (price μ3 threeMarks) 0=7/24 ∧
    rowCost μ3 mixedKernel (price μ3 threeMarks) 1=1/4 ∧
    rowCost μ3 mixedKernel (price μ3 threeMarks) 2=5/24 := by decide +kernel

/-- Fixed-mass stationarity does not imply a common row cost, even at density
one half and even allowing a different choice of complementary prices. -/
theorem common_row_impossible :
    ¬∃ (p : Fin 3 → Rat) (c : Rat), Complementary mixedKernel p ∧
      ∀ a, rowCost μ3 mixedKernel p a = c := by
  rintro ⟨p,c,comp,rows⟩
  have hh := forced_half _ _ comp (by decide +kernel) (by decide +kernel)
  have e := (rows 0).trans (rows 2).symm
  rw [hh] at e
  exact (by decide +kernel : rowCost μ3 mixedKernel (fun _ => 1/2) 0 ≠
    rowCost μ3 mixedKernel (fun _ => 1/2) 2) e

def μ2 (_ : Fin 2) : Rat := 1/2
def bipartite (i j : Fin 2) : Rat := if i=j then 0 else 1

private theorem mean_two (f : Fin 2 → Rat) : mean μ2 f=(f 0+f 1)/2 := by
  change (1/2 : Rat)*f 0+((1/2)*f 1+0) = _; grind only

/-- A global maximum among all box-constrained two-cell kernels at cap `3/2`.
Each positive diagonal is itself a tight-or-slack triangle limiting its row;
a zero diagonal leaves at most the single other cell. -/
theorem bipartite_global_max :
    Symmetric bipartite ∧ Box bipartite ∧ Capped μ2 bipartite (3/2) ∧
    density μ2 bipartite=1/2 ∧ ∀ U : Kernel 2 Rat, Box U → Capped μ2 U (3/2) →
      density μ2 U ≤ density μ2 bipartite := by
  have val : density μ2 bipartite=1/2 := by decide +kernel
  refine ⟨by unfold Symmetric; decide +kernel,by unfold Box; decide +kernel,?_,val,?_⟩
  · rintro ⟨i,j,k⟩; revert i j k; unfold Occupied; decide +kernel
  · intro U box cap
    have d (i : Fin 2) : degree μ2 U i ≤ 1/2 := by
      by_cases pos : 0 < U i i
      · have h := cap (i,i,i) ⟨pos,pos,pos⟩
        change degree μ2 U i+degree μ2 U i+degree μ2 U i ≤ 3/2 at h
        grind only
      · have hz : U i i=0 := by have := (box i i).1; grind only
        have hi : i=0 ∨ i=1 := by omega
        unfold degree; rw [mean_two]
        rcases hi with rfl | rfl
        · rw [hz]; have := (box 0 1).2; grind only
        · rw [hz]; have := (box 1 0).2; grind only
    rw [val]; unfold density; rw [mean_two]
    have := d 0; have := d 1; grind only

/-- Positive entries on the empty diagonal create new occupied triangles.
The stated tangent test ignores these, so ordinary maximality is insufficient. -/
theorem bipartite_not_stationary : ¬ NoImprovingFirstVariation μ2 bipartite (3/2) := by
  intro no
  let H := fun i j : Fin 2 => if i=j then (1 : Rat) else 0
  have slack : ∀ i j k, ¬Tight μ2 bipartite (3/2) (i,j,k) := by
    unfold Tight Occupied; decide +kernel
  exact no ⟨H,by unfold Symmetric; decide +kernel,by decide +kernel,by decide +kernel,
    fun ⟨i,j,k⟩ ht => (slack i j k ht).elim,by decide +kernel⟩

private theorem mean_four (f : Fin 4 → Rat) : mean μ4 f=(f 0+f 1+f 2+f 3)/4 := by
  change (1/4 : Rat)*f 0+((1/4)*f 1+((1/4)*f 2+((1/4)*f 3+0))) = _; grind only

/-- Genuine global maximality of the fractional example among *all* symmetric
boxed competitors on four equal cells, not only within its support or tangent cone. -/
theorem four_global_max (U : Kernel 4 Rat) (sym : Symmetric U) (box : Box U)
    (cap : Capped μ4 U (3/2)) : density μ4 U ≤ density μ4 fourKernel := by
  rw [four_values.1]
  let d := degree μ4 U
  let order := fun (a b c v : Fin 4) => ∀ f : Fin 4 → Rat,
    mean μ4 f = (f a+f b+f c+f v)/4
  have cap3 (a b c : Fin 4) (ab : 0 < U a b) (bc : 0 < U b c) (ca : 0 < U c a) :
      d a+d b+d c ≤ 3/2 := cap (a,b,c) ⟨ab,bc,ca⟩
  have flip {a b : Fin 4} (h : 0 < U a b) : 0 < U b a := by rw [sym b a]; exact h
  have diag (a : Fin 4) (hi : 1/2 < d a) : U a a=0 := by
    by_cases h : 0 < U a a
    · have := cap3 a a a h h h; grind only
    · have := (box a a).1; grind only
  have neighbors (a b c v : Fin 4) (ord : order a b c v) (hi : 1/2 < d a) :
      0 < U a b ∧ 0 < U a c ∧ 0 < U a v ∧ d a ≤ 3/4 := by
    have row : d a = (U a a+U a b+U a c+U a v)/4 := ord (U a)
    rw [diag a hi] at row
    have := (box a b).2; have := (box a c).2; have := (box a v).2; grind only
  apply Classical.byContradiction; intro hn
  have bad : 1/2 < mean μ4 d := by change ¬mean μ4 d ≤ 1/2 at hn; grind only
  have noTri (a b c v : Fin 4) (ord : order a b c v) (ab : 0 < U a b)
      (bc : 0 < U b c) (ca : 0 < U c a) : False := by
    have h := cap3 a b c ab bc ca
    have sum := ord d
    have hi : 1/2 < d v := by grind only
    obtain ⟨va,vb,vc,_⟩ := neighbors v a b c (fun f => by rw [ord f]; grind only) hi
    have := cap3 a b v ab (flip vb) va
    have := cap3 b c v bc (flip vc) vb
    have := cap3 c a v ca (flip va) vc
    grind only
  have noHigh (a b c v : Fin 4) (ord : order a b c v) (hi : 1/2 < d a) : False := by
    obtain ⟨ab,ac,av,da⟩ := neighbors a b c v ord hi
    have noEdge (i j k : Fin 4) (o : order a i j k) (ai : 0 < U a i) (aj : 0 < U a j) :
        U i j=0 := by
      by_cases pos : 0 < U i j
      · exact (noTri a i j k o ai pos (flip aj)).elim
      · have := (box i j).1; grind only
    have bc := noEdge b c v ord ab ac
    have bv := noEdge b v c (fun f => by rw [ord f]; grind only) ab av
    have cv := noEdge c v b (fun f => by rw [ord f]; grind only) ac av
    have leaf (i j k : Fin 4) (o : order a i j k) (ai : 0 < U a i)
        (ij : U i j=0) (ik : U i k=0) : 2*d i+d a ≤ 3/2 := by
      by_cases loop : 0 < U i i
      · have := cap3 i i a loop (flip ai) ai; grind only
      · have row : d i=(U i a+U i i+U i j+U i k)/4 := o (U i)
        have := (box i a).2; grind only
    have := leaf b c v ord ab bc bv
    have := leaf c b v (fun f => by rw [ord f]; grind only) ac ((sym c b).trans bc) cv
    have := leaf v b c (fun f => by rw [ord f]; grind only) av
      ((sym v b).trans bv) ((sym v c).trans cv)
    have := ord d; grind only
  have h₀ := noHigh 0 1 2 3 mean_four
  have h₁ := noHigh 1 0 2 3 (fun f => by rw [mean_four]; grind only)
  have h₂ := noHigh 2 0 1 3 (fun f => by rw [mean_four]; grind only)
  have h₃ := noHigh 3 0 1 2 (fun f => by rw [mean_four]; grind only)
  have := mean_four d; grind only


end Rational

end Erdos1033.ExtremalKKT
