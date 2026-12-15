import Std

/-!
# Exact rational slot bounds for Erdős 1033

The assembly calls the `Q = 0` case Leaf 3. Notes 2998, 3000, 3003 and
3024 concern the remaining Leaf 4 representative; `Q` is not the price `q`.
All masses in the public statements are physical unless marked normalized.
-/
namespace Erdos1033.SlotBounds

private theorem crossLE {x y d : Rat} (hd : 0 < d) : x / d ≤ y ↔ x ≤ y*d := by
  have h := Rat.div_mul_cancel (a := x) (b := d) (by grind)
  constructor
  · intro h'
    have := Rat.mul_le_mul_of_nonneg_right h' (Rat.le_of_lt hd)
    grind
  · intro h'
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_lt_mul_of_pos_right (show y < x/d by grind) hd
    grind

private theorem leCross {x y d : Rat} (hd : 0 < d) : x ≤ y / d ↔ x*d ≤ y := by
  have h := Rat.div_mul_cancel (a := y) (b := d) (by grind)
  constructor
  · intro h'
    have := Rat.mul_le_mul_of_nonneg_right h' (Rat.le_of_lt hd)
    grind
  · intro h'
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_lt_mul_of_pos_right (show y/d < x by grind) hd
    grind

private theorem sqnn (x : Rat) : 0 ≤ x*x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
    grind

/-- Clipped prices on slots lie in `[1-q,q]`. The raw and excess rates
are per unit of paid mass, not per unit of ordinary vertex mass. -/
structure Slot (q : Rat) where
  p : Rat
  lo : 1-q ≤ p
  hi : p ≤ q

def rate {q : Rat} (v : Slot q) := q/v.p - 1
def excess {q : Rat} (v : Slot q) := 1 - (1-q)/v.p

private theorem pricePos {q : Rat} (hq : q < 1) (v : Slot q) : 0 < v.p := by
  have := v.lo
  grind

private theorem rates {q : Rat} (hq : q < 1) (v : Slot q) :
    0 ≤ rate v ∧ 0 ≤ excess v ∧
    (1-q)*rate v + q*excess v = 2*q-1 ∧ q*excess v ≤ 2*q-1 := by
  have hp := pricePos hq v
  have r : 1 ≤ q/v.p := (leCross hp).2 (by have := v.hi; grind)
  have e : (1-q)/v.p ≤ 1 := (crossLE hp).2 (by have := v.lo; grind)
  have a : (1-q)*rate v + q*excess v = 2*q-1 := by
    unfold rate excess
    simp only [Rat.div_def]
    grind
  have b : 0 ≤ (1-q)*rate v := Rat.mul_nonneg (by grind) (by unfold rate; grind)
  exact ⟨by unfold rate; grind, by unfold excess; grind, a, by grind⟩

/-- Compatible clipped prices pay the same paired-rate floor as the
unclipped prices. This includes the half-price face. -/
theorem pairRate {q : Rat} (hq : q < 1) (u v : Slot q) (h : u.p+v.p ≤ 1) :
    2*(2*q-1) ≤ rate u + rate v := by
  have hu := pricePos hq u
  have hv := pricePos hq v
  have hq0 : 0 ≤ q := by have := u.hi; grind
  have hc := Rat.mul_nonneg (a := u.p+v.p) (b := 1-(u.p+v.p)) (by grind) (by grind)
  have hs := sqnn (u.p-v.p)
  have cm := Rat.mul_nonneg hq0 (show 0 ≤ u.p+v.p-4*u.p*v.p by grind)
  have h1 := Rat.div_mul_cancel (a := q) (b := u.p) (by grind)
  have h2 := Rat.div_mul_cancel (a := q) (b := v.p) (by grind)
  have t1 := congrArg (· * v.p) h1
  have t2 := congrArg (· * u.p) h2
  unfold rate
  apply Classical.byContradiction
  intro hn
  have := Rat.mul_lt_mul_of_pos_right
    (show q/u.p-1+(q/v.p-1) < 2*(2*q-1) by grind) (Rat.mul_pos hu hv)
  grind

private theorem rateOrder {q : Rat} (hq : q < 1) (u v : Slot q) (h : v.p ≤ u.p) :
    rate u ≤ rate v := by
  have hu := pricePos hq u
  have hv := pricePos hq v
  have rq : 0 ≤ q/u.p := (leCross hu).2 (by have := u.hi; grind)
  have hh := Rat.mul_le_mul_of_nonneg_left h rq
  have he := Rat.div_mul_cancel (a := q) (b := u.p) (by grind)
  have := (leCross hv).2 (show q/u.p * v.p ≤ q by grind)
  unfold rate
  grind

private theorem curvedRate {q : Rat} (hq : q < 1) (u v : Slot q) (h : u.p+v.p ≤ 1) :
    2*(2*q-1)-rate u + ((2*q-1-rate u)^2)/(1-q+rate u) ≤ rate v := by
  let x := rate u
  let r := rate v
  let T := 2*q-1
  have hx : 0 ≤ x := (rates hq u).1
  have hr : 0 ≤ r := (rates hq v).1
  have h1 : (1+x)*u.p = q := by
    change (1+(q/u.p-1))*u.p = q
    have := Rat.div_mul_cancel (a := q) (b := u.p) (by have := pricePos hq u; grind)
    grind
  have h2 : (1+r)*v.p = q := by
    change (1+(q/v.p-1))*v.p = q
    have := Rat.div_mul_cancel (a := q) (b := v.p) (by have := pricePos hq v; grind)
    grind
  have h3 := Rat.mul_le_mul_of_nonneg_left (show v.p ≤ 1-u.p by grind)
    (show 0 ≤ (1+r)*(1+x) from Rat.mul_nonneg (by grind) (by grind))
  have h4 := congrArg (· * (1+r)) h1
  have h5 := congrArg (· * (1+x)) h2
  have h6 : (T-x)^2 ≤ (r-(2*T-x))*(1-q+x) := by dsimp [T]; grind
  have := (crossLE (show 0 < 1-q+x by grind)).2 h6
  change 2*T-x+(T-x)^2/(1-q+x) ≤ r
  grind

/-- 3024 (1), with the slot of largest clipped price named first. This
is without loss: the bill and hypotheses about the deficits are symmetric. -/
theorem rawDeficit {q F z u v w : Rat} (hq : q < 1)
    (p i j : Slot q) (hi : i.p ≤ p.p) (hj : j.p ≤ p.p)
    (hpi : p.p+i.p ≤ 1) (hpj : p.p+j.p ≤ 1)
    (_hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (cap : u ≤ F+z) (total : u+v+w = F+2*z) :
    let x := rate p
    let T := 2*q-1
    2*T*z + F*x + z*(max (T-x) 0)^2/(1-q+x) ≤
      u*rate p + v*rate i + w*rate j := by
  dsimp only
  let x := rate p
  let T := 2*q-1
  have hx : 0 ≤ x := (rates hq p).1
  have hd : 0 < 1-q+x := by grind
  have hs := congrArg (· * x) total
  change 2*T*z+F*x+z*(max (T-x) 0)^2/(1-q+x) ≤ u*x+v*rate i+w*rate j
  by_cases lo : x ≤ T
  · have hm : max (T-x) 0 = T-x := by simp only [Rat.max_def]; split <;> grind
    rw [hm]
    let c := (T-x)^2/(1-q+x)
    have hc : 0 ≤ c := (leCross hd).2 (by have := sqnn (T-x); grind)
    have d := Rat.mul_le_mul_of_nonneg_left (curvedRate hq p i hpi) hv
    have e := Rat.mul_le_mul_of_nonneg_left (curvedRate hq p j hpj) hw
    change v*(2*T-x+c) ≤ v*rate i at d
    change w*(2*T-x+c) ≤ w*rate j at e
    have k := Rat.mul_nonneg (show 0 ≤ v+w-z by grind) (show 0 ≤ 2*(T-x)+c by grind)
    have hzc : z*(T-x)^2/(1-q+x) = z*c := by dsimp [c]; simp only [Rat.div_def]; grind
    rw [hzc]
    grind
  · have hm : max (T-x) 0 = 0 := by simp only [Rat.max_def]; split <;> grind
    rw [hm]
    have d := Rat.mul_le_mul_of_nonneg_left (rateOrder hq p i hi) hv
    have e := Rat.mul_le_mul_of_nonneg_left (rateOrder hq p j hj) hw
    have k := Rat.mul_nonneg hz (show 0 ≤ x-T by grind)
    change v*x ≤ _ at d
    change w*x ≤ _ at e
    simp only [Rat.div_def]
    grind

/-- 3024 equation (1), with the original symmetric minimum over the
three clipped rates and no ordering assumption (also valid at ties). -/
theorem rawDeficit3024 {q F z u v w : Rat} (hq : q < 1)
    (p i j : Slot q) (pi : p.p+i.p ≤ 1) (pj : p.p+j.p ≤ 1) (ij : i.p+j.p ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (cu : u ≤ F+z) (cv : v ≤ F+z) (cw : w ≤ F+z) (total : u+v+w=F+2*z) :
    let x := min (rate p) (min (rate i) (rate j))
    let T := 2*q-1
    2*T*z+F*x+z*(max (T-x) 0)^2/(1-q+x) ≤ u*rate p+v*rate i+w*rate j := by
  have rp (hi : i.p ≤ p.p) (hj : j.p ≤ p.p) := rawDeficit hq p i j hi hj pi pj hu hv hw hz cu total
  have ri (hp : p.p ≤ i.p) (hj : j.p ≤ i.p) := rawDeficit hq i p j hp hj (by grind) ij
    hv hu hw hz cv (show v+u+w=F+2*z by grind)
  have rj (hp : p.p ≤ j.p) (hi : i.p ≤ j.p) := rawDeficit hq j p i hp hi (by grind) (by grind)
    hw hu hv hz cw (show w+u+v=F+2*z by grind)
  rcases Rat.le_total (a := i.p) (b := p.p) with hp | hi
  · rcases Rat.le_total (a := j.p) (b := p.p) with hj | hj
    · have h1 := rateOrder hq p i hp; have h2 := rateOrder hq p j hj; have h := rp hp hj
      dsimp only; simp only [Rat.min_def]; grind
    · have h1 := rateOrder hq j p hj
      have h2 := rateOrder hq j i (Rat.le_trans hp hj)
      have h := rj hj (Rat.le_trans hp hj)
      dsimp only; simp only [Rat.min_def]; grind
  · rcases Rat.le_total (a := j.p) (b := i.p) with hj | hj
    · have h1 := rateOrder hq i p hi; have h2 := rateOrder hq i j hj; have h := ri hi hj
      dsimp only; simp only [Rat.min_def]; grind
    · have h1 := rateOrder hq j i hj; have h2 := rateOrder hq j p (Rat.le_trans hi hj)
      have h := rj (Rat.le_trans hi hj) hj
      dsimp only; simp only [Rat.min_def]; grind

/-- On an all-high triple each deficit is at most `z`; decompose the
deficit vector into its three nonnegative pair coefficients. -/
theorem flatDeficit {q F z u v w : Rat} (hq : q < 1) (p i j : Slot q)
    (hpi : p.p+i.p ≤ 1) (hpj : p.p+j.p ≤ 1) (hij : i.p+j.p ≤ 1)
    (hF : 0 ≤ F) (hu : u ≤ z) (hv : v ≤ z) (hw : w ≤ z)
    (total : u+v+w = F+2*z) :
    (2*q-1)*(2*z+F) ≤ u*rate p+v*rate i+w*rate j := by
  have h1 := Rat.mul_le_mul_of_nonneg_left (pairRate hq p i hpi) (show 0 ≤ u+v-w by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_left (pairRate hq p j hpj) (show 0 ≤ u+w-v by grind)
  have h3 := Rat.mul_le_mul_of_nonneg_left (pairRate hq i j hij) (show 0 ≤ v+w-u by grind)
  have := congrArg (· * (2*q-1)) total
  grind

/-- Sharp floor valid for all neither triangles, and its ordinary-price
version. The normalization is by `q`, not by the complementary price. -/
theorem ordinaryDeficit {q F z u v w : Rat} (hq : q < 1) (hF : 0 ≤ F)
    (p i j : Slot q) (hi : i.p ≤ p.p) (hj : j.p ≤ p.p)
    (hpi : p.p+i.p ≤ 1) (hpj : p.p+j.p ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (cap : u ≤ F+z) (total : u+v+w=F+2*z) :
    2*(2*q-1)*z ≤ u*rate p+v*rate i+w*rate j ∧
    4*z+F/q ≤ (u*(1+rate p)+v*(1+rate i)+w*(1+rate j))/q := by
  have bill := rawDeficit hq p i j hi hj hpi hpj hu hv hw hz cap total
  have hr := (rates hq p).1
  have ex := Rat.mul_nonneg hF hr
  have hd : 0 < 1-q+rate p := by grind
  let t := max (2*q-1-rate p) 0
  have k := sqnn t
  have extra := (leCross hd).2 (show 0*(1-q+rate p) ≤ z*t^2 by
    have := Rat.mul_nonneg hz k; grind)
  have h : 2*(2*q-1)*z ≤ u*rate p+v*rate i+w*rate j := by
    change 0 ≤ z*t^2/(1-q+rate p) at extra
    change 2*(2*q-1)*z+F*rate p+z*t^2/(1-q+rate p) ≤ _ at bill
    grind
  have hqp : 0 < q := by have := pricePos hq p; have := p.hi; grind
  have eq := Rat.div_mul_cancel (a := F) (b := q) (by grind)
  exact ⟨h,(leCross hqp).2 (by grind)⟩

/-- The local neither-triangle part of 3024 (2), including ties at
both clipping endpoints. -/
theorem truncateTriple {u v w M z θ : Rat} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (cu : u ≤ M) (cv : v ≤ M) (cw : w ≤ M) (h : u+v+w = M+z)
    (lo : M+z ≤ 2*θ) (hi : θ ≤ M) :
    z+θ ≤ min u θ + min v θ + min w θ := by
  simp only [Rat.min_def]
  split <;> split <;> split <;> grind

/-- The larger partner is first. The endpoint chord is proved before
division, so this version also works at `F = 0`. -/
theorem truncatePair {u v F z θ : Rat} (hs : u+v=F+2*z)
    (order : v ≤ u) (spread : u-v ≤ F) (lo : F+2*z ≤ 2*θ) (hi : θ ≤ F+z) :
    F*(F+2*z)-(F+z-θ)*(u-v) ≤ F*(min u θ+min v θ) := by
  have hv : v ≤ θ := by grind
  have c := Rat.mul_nonneg (show 0 ≤ F-(u-v) by grind) (show 0 ≤ 2*θ-(F+2*z) by grind)
  have e := Rat.mul_nonneg (show 0 ≤ F+z-θ by grind) (show 0 ≤ u-v by grind)
  have p := congrArg (F * ·) hs
  have k := congrArg ((F+2*z-2*θ) * ·) hs
  have a := congrArg ((u-v) * ·) hs
  simp only [Rat.min_def, ite_eq_left hv]
  split <;> grind

private theorem markedSlot {q u θ : Rat} (hq : q < 1) (p : Slot q) :
    (2*q-1)*min u θ ≤ (1-q)*(u*rate p)+q*θ*excess p := by
  obtain ⟨hr,he,hid,_⟩ := rates hq p
  have hq' : 0 ≤ q := by have := p.hi; have := pricePos hq p; grind
  have k1 := Rat.mul_le_mul_of_nonneg_right (Std.min_le_left (a := u) (b := θ))
    (Rat.mul_nonneg (show 0 ≤ 1-q by grind) hr)
  have k2 := Rat.mul_le_mul_of_nonneg_right (Std.min_le_right (a := u) (b := θ))
    (Rat.mul_nonneg hq' he)
  have k3 := congrArg (· * min u θ) hid
  grind

/-- 2998 (1) after the two separately justified window estimates on
the signed wing expansion. -/
theorem spread2998 {a b Qspread F s α w D c I : Rat}
    (top : a=s-w) (alpha : α=D-c-s)
    (expansion : b*F+Qspread ≤ a*(2*a-D+c)+I) (neither : I ≤ 3*a*w) :
    b*F+Qspread ≤ a*(s-α+w) := by subst a; subst α; grind

/-- Both 2998 (2) payments for a single top-only pair; `u,v` are its
residual deficits `t-dᵢ`, not the raw deficits `D-dᵢ`. -/
theorem spreadPayments2998 {q F u v : Rat} (hq : q < 1) (p i : Slot q)
    (h : p.p+i.p ≤ 1) (ord : v ≤ u) (hv : 0 ≤ v) (sum : u+v=F) :
    (2*q-1)*(F-(u-v)) ≤ u*rate p+v*rate i ∧
    (2*q-1)*F-q*F*(excess p+excess i)/2-(2*q-1)*(u-v)/2 ≤
      (1-q)*(u*rate p+v*rate i) := by
  obtain ⟨hr,he,hp,ep⟩ := rates hq p
  obtain ⟨_,ei,hi,_⟩ := rates hq i
  have hq' : 0 ≤ q := by have := p.hi; have := pricePos hq p; grind
  have c1 := Rat.mul_le_mul_of_nonneg_left (pairRate hq p i h) hv
  have c2 := Rat.mul_nonneg (show 0 ≤ u-v by grind) hr
  have c3 := Rat.mul_nonneg hq' ei
  have c4 := Rat.mul_nonneg (show 0 ≤ u-v by grind)
    (show 0 ≤ 2*q-1-q*(excess p-excess i) by grind)
  have h1 := congrArg (u * ·) hp
  have h2 := congrArg (v * ·) hi
  subst F
  constructor <;> grind

/-- 3003: eliminate the top-only mass from the missing-bottom
paid row and the wing bill. Normalized coordinates `P=b/s, J=Q/s`. -/
theorem missingWing3003 {P J C e Y W : Rat} (he : 0 ≤ e)
    (mass : P+J+W=1) (hw : 0 ≤ W) (missing : Y+1 ≤ 2*J+W)
    (wing : e*J ≤ P*(C-P-e)) :
    Y+P ≤ J ∧ 2*P ≤ 1-Y ∧ e*Y ≤ P*(C-2*e-P) := by
  have h := Rat.mul_le_mul_of_nonneg_left (show Y+P ≤ J by grind) he
  grind

/-- Exact three branch conditions of 3024. No positivity of `T`,
cheap-top assumption, or prior exclusion is used. -/
theorem filterNonfork {s qMass α d P X W : Rat} (hs : 0 < s)
    (mass : qMass = s*(1-W-P)) (hd : α=s*(X+1/2-d)) :
    α ≤ qMass ↔ P+X+W ≤ 1/2+d := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_lt_mul_of_pos_left (show 1/2+d < P+X+W by grind) hs
    grind
  · intro h
    have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hs)
    grind

theorem filterSmallH {s q T A a K G d U : Rat}
    (hs : 0 < s) (hA : 0 < A) (ha : a=s*U) (hk : K=s*(A*G-2*d))
    (ht : T=2*q-1) :
    (T*a/A ≤ 2*K ↔ T*U ≤ 2*A*(A*G-2*d)) ∧
    (0 < U → T*a/A ≤ 2*K →
      q ≤ (1+2*A*(A*G-2*d)/U)/2 ∧ (2*d+T*U/(2*A))/A ≤ G) := by
  subst a; subst K
  have iff' : T*(s*U)/A ≤ 2*(s*(A*G-2*d)) ↔ T*U ≤ 2*A*(A*G-2*d) := by
    rw [crossLE hA]
    constructor
    · intro h
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_lt_mul_of_pos_left (show 2*A*(A*G-2*d) < T*U by grind) hs
      grind
    · intro h
      have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hs)
      grind
  refine ⟨iff', ?_⟩
  intro hU h
  have h' := iff'.1 h
  have a1 := (leCross hU).2 (show (2*q-1)*U ≤ 2*A*(A*G-2*d) by grind)
  have a2 := (crossLE (show 0 < 2*A by grind)).2
    (show T*U ≤ (A*G-2*d)*(2*A) by grind)
  exact ⟨by grind, (crossLE hA).2 (by grind)⟩

theorem filterTinyT (q : Rat) : 2*q-1 ≤ 1/100 ↔ q ≤ 505/1000 := by grind

/-- Three safe upper contractions in the `nonfork` branch, with `w`
absolute in the third and `W` normalized in the first two. -/
theorem nonforkContract {d P X W s w : Rat} (hs : 0 ≤ s) (hw : w=s*W)
    (branch : P+X+W ≤ 1/2+d) :
    P ≤ 1/2+d-X-W ∧ X ≤ 1/2+d-P-W ∧ w ≤ s*(1/2+d-P-X) := by
  have := Rat.mul_le_mul_of_nonneg_left branch hs
  grind

/-- The two priced exceptional masses on 3003's zero-deficit face.
The row estimates concern the masses, not the neighborhood of all blind vertices. -/
theorem zeroFace3003 {q w g r : Rat} (hq : 0 < q) (hA : q < 1)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (cheap : (1-q)*g ≤ 3*w) (blind : q*r ≤ w) :
    g+r ≤ 3*w/(1-q)+w/q ∧ (w=0 → g=0 ∧ r=0) := by
  have a := (leCross (show 0 < 1-q by grind)).2 (show g*(1-q) ≤ 3*w by grind)
  have b := (leCross hq).2 (show r*q ≤ w by grind)
  constructor
  · grind
  · intro h; subst w; simp only [Rat.div_def,Rat.mul_zero,Rat.zero_mul] at a b; grind

/-- An arbitrary positive linear total on rational slot observables.
No independence between the observables is assumed. -/
structure Total (ι : Type) where
  sum : (ι → Rat) → Rat
  linear : ∀ (c d : Rat) (f g : ι → Rat),
    sum (fun i => c*f i+d*g i) = c*sum f + d*sum g
  mono : ∀ {f g : ι → Rat}, (∀ i, f i ≤ g i) → sum f ≤ sum g

def Total.mass {ι} (μ : Total ι) := μ.sum fun _ => 1

private theorem integrated {ι} (μ : Total ι) (D B A L : Rat) (f r e : ι → Rat)
    (h : ∀ i, D+B*f i ≤ A*r i+L*e i) :
    D*μ.mass+B*μ.sum f ≤ A*μ.sum r+L*μ.sum e := by
  change D*μ.sum (fun _ => 1)+B*μ.sum f ≤ _
  rw [← μ.linear, ← μ.linear]
  apply μ.mono
  intro i
  have := h i
  grind

/-- 2998 (2) for the *same* two marginals of top-only pairs. -/
theorem integratedPayments2998 {ι : Type} (μ : Total ι) {q F V : Rat} (hq : q < 1)
    (p i : ι → Slot q) (u v : ι → Rat) (pairs : ∀ x, (p x).p+(i x).p ≤ 1)
    (order : ∀ x, v x ≤ u x) (positive : ∀ x, 0 ≤ v x) (total : ∀ x, u x+v x=F)
    (budget : μ.sum (fun x => u x*rate (p x)+v x*rate (i x)) ≤ V) :
    let P := μ.sum fun x => u x-v x
    let E := μ.sum fun x => excess (p x)+excess (i x)
    (2*q-1)*(F*μ.mass-P) ≤ V ∧
    (2*q-1)*F*μ.mass-q*F*E/2-(2*q-1)*P/2 ≤ (1-q)*V := by
  let T := 2*q-1
  let R := fun x => u x*rate (p x)+v x*rate (i x)
  let E := fun x => excess (p x)+excess (i x)
  let S := fun x => u x-v x
  have h x := spreadPayments2998 hq (p x) (i x) (pairs x) (order x) (positive x) (total x)
  have g := integrated μ (T*F) (-T) 1 0 S R E (by
    intro x; have := (h x).1
    dsimp [T,S,R]; grind)
  have b := integrated μ (T*F) (-T/2) (1-q) (q*F/2) S R E (by
    intro x; have := (h x).2; dsimp [T,S,R,E]; grind)
  change μ.sum R ≤ V at budget
  have := Rat.mul_le_mul_of_nonneg_left budget (show 0 ≤ 1-q by grind)
  change T*(F*μ.mass-μ.sum S) ≤ V ∧ T*F*μ.mass-q*F*μ.sum E/2-T*μ.sum S/2 ≤ (1-q)*V
  constructor <;> grind

/-- 3000's disjoint-reserve update, with actual `Q`-wing spread and
neither excess. Tightening either upper bound cannot underprice a wing. -/
theorem reserve3000 {q F Q P spread V V₀ z b w L E EQ EW : Rat}
    (hq : q < 1) (q0 : 0 < q) (hT : 0 ≤ 2*q-1) (hL : 0 < L)
    (hP : spread ≤ P) (hV : 0 ≤ V)
    (first : (2*q-1)*(F*Q-spread) ≤ V)
    (second : (2*q-1)*F*Q-q*F*EQ/2-(2*q-1)*spread/2 ≤ (1-q)*V)
    (reserve : V+z*(2*(2*q-1)*Q+(2*q-1)*b/(1-q)) ≤ V₀)
    (eb : EQ+EW ≤ E-(2*q-1)*b/q) (ew0 : 0 ≤ EW)
    (deficit : w*(2*q-1)/q-(1-q)*(V₀-V-z*(2*(2*q-1)*Q+(2*q-1)*b/(1-q)))/(q*L) ≤ EW) :
    let T := 2*q-1
    let B := max 0 (max (T*(F*Q-P)) ((T*F*Q-q*F*EQ/2-T*P/2)/(1-q)))
    let R := V₀-B-z*(2*T*Q+T*b/(1-q))
    0 ≤ R ∧ EQ ≤ E-T*b/q-max 0 (w*T/q-(1-q)*R/(q*L)) := by
  let T := 2*q-1
  let zbill := z*(2*T*Q+T*b/(1-q))
  let B := max 0 (max (T*(F*Q-P)) ((T*F*Q-q*F*EQ/2-T*P/2)/(1-q)))
  have cheap := Rat.mul_le_mul_of_nonneg_left hP hT
  have s := (crossLE (show 0 < 1-q by grind)).2
    (show T*F*Q-q*F*EQ/2-T*P/2 ≤ V*(1-q) by dsimp [T]; grind)
  have bv : B ≤ V := by dsimp [B,T]; simp only [Rat.max_def]; grind
  have pos := Rat.mul_pos q0 hL
  have r : V₀-V-zbill ≤ V₀-B-zbill := by grind
  have a := Rat.mul_le_mul_of_nonneg_left r (show 0 ≤ 1-q by grind)
  have b1 := Rat.div_mul_cancel (a := (1-q)*(V₀-B-zbill)) (b := q*L) (by grind)
  have b2 := (crossLE pos).2 (show (1-q)*(V₀-V-zbill) ≤ (1-q)*(V₀-B-zbill)/(q*L)*(q*L) by grind)
  change w*T/q-(1-q)*(V₀-V-zbill)/(q*L) ≤ EW at deficit
  change V+zbill ≤ V₀ at reserve
  change 0 ≤ V₀-B-zbill ∧ EQ ≤ E-T*b/q-max 0 (w*T/q-(1-q)*(V₀-B-zbill)/(q*L))
  simp only [Rat.max_def]; grind

structure Wing (q F z : Rat) where
  p : Slot q
  i : Slot q
  u : Rat
  v : Rat
  total : u+v=F+2*z
  order : v ≤ u
  width : u-v ≤ F

def Wing.raw {q F z} (p : Wing q F z) := p.u*rate p.p+p.v*rate p.i
def Wing.ex {q F z} (p : Wing q F z) := excess p.p+excess p.i
def Wing.spread {q F z} (p : Wing q F z) := p.u-p.v

structure Neither (q F z : Rat) where
  p : Slot q
  i : Slot q
  j : Slot q
  u : Rat
  v : Rat
  w : Rat
  positive : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w
  caps : u ≤ F+z ∧ v ≤ F+z ∧ w ≤ F+z
  total : u+v+w=F+2*z
  flat : Bool
  flatCaps : flat = true → u ≤ z ∧ v ≤ z ∧ w ≤ z

def Neither.raw {q F z} (p : Neither q F z) := p.u*rate p.p+p.v*rate p.i+p.w*rate p.j
def Neither.ex {q F z} (p : Neither q F z) := excess p.p+excess p.i+excess p.j
def Neither.flag {q F z} (p : Neither q F z) : Rat := if p.flat then 1 else 0

/-- 3024 equation (2). The inputs `reserve` and `exBudget` are the
disjoint *raw*, untruncated budget reservations. The truncated bill,
its spread coefficient, and its flat correction are conclusions. -/
theorem rawTruncation {q F z θ b V₀ E Γlow : Rat}
    (hq : q < 1) (hT : 0 ≤ 2*q-1) (hF : 0 < F) (hz : 0 ≤ z)
    (lo : F+2*z ≤ 2*θ) (hi : θ ≤ F+z)
    (Q : Total (Wing q F z)) (W : Total (Neither q F z))
    (reserve : z*(q*Γlow+(2*q-1)*b)/(1-q)+Q.sum Wing.raw+W.sum Neither.raw ≤ V₀)
    (exBudget : Q.sum Wing.ex+W.sum Neither.ex ≤ E) :
    q*z*Γlow+(2*q-1)*z*b+
      (2*q-1)*((F+2*z)*Q.mass-(F+z-θ)/F*Q.sum Wing.spread+
        (z+θ)*W.mass+(F+z-θ)*W.sum Neither.flag) ≤ (1-q)*V₀+q*θ*E := by
  let T := 2*q-1
  let C := (F+z-θ)/F
  have cf : C*F=F+z-θ := Rat.div_mul_cancel (by grind)
  have qp (p : Wing q F z) :
      T*(F+2*z)+(-T*C)*p.spread ≤ (1-q)*p.raw+(q*θ)*p.ex := by
    have x := truncatePair p.total p.order p.width lo hi
    have wc := congrArg (· * (p.u-p.v)) cf
    have tr : F+2*z-C*(p.u-p.v) ≤ min p.u θ+min p.v θ := by
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_lt_mul_of_pos_left (show min p.u θ+min p.v θ < F+2*z-C*(p.u-p.v) by grind) hF
      grind
    have tr' := Rat.mul_le_mul_of_nonneg_left tr hT
    have r := markedSlot (u := p.u) (θ := θ) hq p.p
    have s := markedSlot (u := p.v) (θ := θ) hq p.i
    dsimp [Wing.raw,Wing.ex,Wing.spread,T]; grind
  have wp (p : Neither q F z) :
      T*(z+θ)+T*(F+z-θ)*p.flag ≤ (1-q)*p.raw+(q*θ)*p.ex := by
    obtain ⟨u,v,w⟩ := p.positive
    obtain ⟨uc,vc,wc⟩ := p.caps
    have h := p.total
    have r := markedSlot (u := p.u) (θ := θ) hq p.p
    have s := markedSlot (u := p.v) (θ := θ) hq p.i
    have t := markedSlot (u := p.w) (θ := θ) hq p.j
    have tr : z+θ+(F+z-θ)*p.flag ≤ min p.u θ+min p.v θ+min p.w θ := by
      cases e : p.flat with
      | false =>
        have := truncateTriple (M := F+z) (z := z) u v w uc vc wc (by grind) (by grind) hi
        simp only [Neither.flag,e]; grind
      | true =>
        obtain ⟨a,b,c⟩ := p.flatCaps e
        simp only [Neither.flag,e,Rat.min_def]; grind
    have tr' := Rat.mul_le_mul_of_nonneg_left tr hT
    dsimp [Neither.raw,Neither.ex,T]; grind
  have p := integrated Q _ _ _ _ _ _ _ qp
  have r := integrated W _ _ _ _ _ _ _ wp
  have e := Rat.mul_le_mul_of_nonneg_left exBudget
    (Rat.mul_nonneg (show 0 ≤ q by grind) (show 0 ≤ θ by grind))
  have v := Rat.mul_le_mul_of_nonneg_left reserve (show 0 ≤ 1-q by grind)
  have eq := Rat.div_mul_cancel (a := z*(q*Γlow+(2*q-1)*b)) (b := 1-q) (by grind)
  change q*z*Γlow+T*z*b+T*((F+2*z)*Q.mass-C*Q.sum Wing.spread+
    (z+θ)*W.mass+(F+z-θ)*W.sum Neither.flag) ≤ _
  dsimp only [T] at p r ⊢
  grind

/-- At the upper endpoint of (2) the mixed mass disappears without
any spread or flat-mass assumption. -/
theorem truncationUpperEndpoint {q M z b Q w s V₀ E Eall Γ : Rat} (hq : 0 < q)
    (mass : b+Q+w=s) (ex : E=Eall-(2*q-1)*b/q)
    (bill : q*z*Γ+(2*q-1)*z*b+(2*q-1)*((M+z)*Q+(z+M)*w) ≤ (1-q)*V₀+q*M*E) :
    q*z*Γ+(2*q-1)*(M+z)*s ≤ (1-q)*V₀+q*M*Eall := by
  subst E; subst s
  have k := Rat.div_mul_cancel (a := (2*q-1)*b) (b := q) (by grind)
  have := congrArg (M * ·) k
  grind

theorem truncationLowerEndpoint {q F z b Q w s a V₀ E Eall Γ α spread φ : Rat}
    (hq : 0 < q) (hT : 0 ≤ 2*q-1) (mass : a=b+Q)
    (ex : E=Eall-(2*q-1)*b/q) (sp : spread ≤ a*(s-α+w)-b*F)
    (bill : 2*q*z*Γ+(2*q-1)*(2*z*b+2*(F+2*z)*Q-spread+(F+4*z)*w+F*φ) ≤
      2*(1-q)*V₀+q*(F+2*z)*E) :
    2*q*z*Γ+(2*q-1)*(a*(2*(F+2*z)-(s-α+w))+(F+4*z)*w+F*φ) ≤
      2*(1-q)*V₀+q*(F+2*z)*Eall := by
  subst a; subst E
  have k := Rat.div_mul_cancel (a := (2*q-1)*b) (b := q) (by grind)
  have := congrArg ((F+2*z) * ·) k
  have := Rat.mul_le_mul_of_nonneg_left sp hT
  grind

/- A kernel-checked separator. Polynomials have degree at most two in
each coordinate. Every split covers the shared midpoint; a leaf is a
nonnegative integer combination of the *given* necessary inequalities.
The three polarized values LL, LH, HH bound a quadratic, by applying
the affine endpoint bound twice. No floating-point number enters Lean. -/
namespace Check

inductive Poly : Nat → Type where
  | c {n} (i : Int) : Poly n
  | x {n} (a b c : Poly n) : Poly (n+1)

def val {n} (ξ : Nat → Rat) : Poly n → Rat
  | .c k => k
  | .x (n := i) a b c => val ξ a + ξ i * (val ξ b + ξ i * val ξ c)

def add : {n : Nat} → Poly n → Poly n → Poly n
  | _, .c i, .c j => .c (i+j)
  | _+1, .c i, .x a b c => .x (add (.c i) a) b c
  | _+1, .x a b c, .c i => .x (add a (.c i)) b c
  | _+1, .x a b c, .x d e f => .x (add a d) (add b e) (add c f)
termination_by structural n _ _ => n

def mul {n} (i : Int) : Poly n → Poly n
  | .c j => .c (i*j)
  | .x a b c => .x (mul i a) (mul i b) (mul i c)

private theorem val_add (ξ : Nat → Rat) {n : Nat} (p r : Poly n) :
    val ξ (add p r) = val ξ p+val ξ r := by
  induction n with
  | zero => cases p; cases r; simp [add,val]
  | succ k ih =>
    cases p <;> cases r <;> simp only [add,val,ih] <;> grind

private theorem val_mul (ξ : Nat → Rat) {n : Nat} (i : Int) (p : Poly n) :
    val ξ (mul i p) = (i:Rat)*val ξ p := by
  induction p <;> simp_all [mul,val] <;> grind

structure I where
  l : Int
  h : Int
  d : Nat
  deriving Inhabited, DecidableEq

def I.Has (b : I) (x : Rat) : Prop := 0 < b.d ∧ b.l ≤ x*(b.d:Rat) ∧ x*(b.d:Rat) ≤ b.h
def I.left (b : I) : I := ⟨2*b.l,b.l+b.h,2*b.d⟩
def I.right (b : I) : I := ⟨b.l+b.h,2*b.h,2*b.d⟩

theorem splitHas {b : I} {x : Rat} (h : b.Has x) : b.left.Has x ∨ b.right.Has x := by
  obtain ⟨hd,hl,hr⟩ := h
  simp only [I.Has,I.left,I.right]
  by_cases hh : 2*x*(b.d:Rat) ≤ (b.l:Rat)+(b.h:Rat)
  · left; refine ⟨by omega,?_,?_⟩ <;> grind
  · right; refine ⟨by omega,?_,?_⟩ <;> grind

private theorem affine {l h x c m : Rat} (hl : l ≤ x) (hh : x ≤ h)
    (a : c+l*m < 0) (b : c+h*m < 0) : c+x*m < 0 := by
  rcases Rat.le_total (a := 0) (b := m) with hm | hm
  · have := Rat.mul_le_mul_of_nonneg_right hh hm
    grind
  · have := Rat.mul_le_mul_of_nonneg_right hl (show 0 ≤ -m by grind)
    grind

private theorem quadratic {l h D x a b c : Rat} (hD : 0 < D)
    (hl : l ≤ x*D) (hh : x*D ≤ h)
    (ll : 2*D*D*a + (l+l)*D*b + 2*l*l*c < 0)
    (lh : 2*D*D*a + (l+h)*D*b + 2*l*h*c < 0)
    (hh' : 2*D*D*a + (h+h)*D*b + 2*h*h*c < 0) :
    a+x*(b+x*c) < 0 := by
  let f (i j : Rat) := 2*D*D*a+(i+j)*D*b+2*i*j*c
  have h1 (t : Rat) (u : f t l < 0) (v : f t h < 0) : f t (x*D) < 0 := by
    have := affine (c := 2*D*D*a+t*D*b) (m := D*b+2*t*c) hl hh
      (by dsimp [f] at u; grind) (by dsimp [f] at v; grind)
    dsimp [f]; grind
  have l' := h1 l ll lh
  have h' := h1 h (show f h l < 0 by dsimp [f]; grind) hh'
  have mid := h1 (x*D) (by dsimp [f] at l' ⊢; grind) (by dsimp [f] at h' ⊢; grind)
  dsimp [f] at mid
  apply Classical.byContradiction
  intro hn
  have := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos hD hD)) (show 0 ≤ a+x*(b+x*c) by grind)
  grind

abbrev Weight := Nat × Nat
def combo {n} (polys : List (Poly n)) : List Weight → Poly n
  | [] => .c 0
  | (i,k)::r => add (mul k (polys[i]?.getD (.c 0))) (combo polys r)

private theorem combo_sound {n} {ξ : Nat → Rat} {ps : List (Poly n)}
    (ok : ∀ p ∈ ps, 0 ≤ val ξ p) (w : List Weight) : 0 ≤ val ξ (combo ps w) := by
  induction w with
  | nil => simp [combo,val]
  | cons a t ih =>
    obtain ⟨i,k⟩ := a
    simp only [combo,val_add,val_mul]
    have h : 0 ≤ val ξ (ps[i]?.getD (.c 0)) := by
      cases h' : ps[i]? with
      | none => simp [val]
      | some p => exact ok p (List.mem_of_getElem? h')
    have hk : (0:Rat) ≤ ((k:Int):Rat) := by rw [Rat.intCast_natCast]; exact Rat.natCast_nonneg
    have := Rat.mul_nonneg hk h
    grind

/- Carry-free packing lets the kernel check all polarized signs with one
bitwise AND. The size estimate below is proved, not trusted to the producer. -/
structure Co where
  u : Int
  v : Int
  w : Int

def coef (t : I) (l h : Int) : Co := ⟨2*t.d*t.d,(l+h)*t.d,2*l*h⟩
def I.lo (b : I) := coef b b.l b.l
def I.mid (b : I) := coef b b.l b.h
def I.hi (b : I) := coef b b.h b.h

def fix (f : Co) {n} : Poly (n+1) → Poly n
  | .c i => .c (f.u*i)
  | .x a b c => add (add (mul f.u a) (mul f.v b)) (mul f.w c)

inductive Grid : Nat → Type where
  | one (i : Int) : Grid 0
  | three {n} (x y z : Grid n) : Grid (n+1)

def grid (b : Nat → I) : {n : Nat} → Poly n → Grid n
  | 0, .c i => .one i
  | n+1, p => .three (grid b (fix (b n).lo p)) (grid b (fix (b n).mid p)) (grid b (fix (b n).hi p))

def Grid.All (P : Int → Prop) {n} : Grid n → Prop
  | .one i => P i
  | .three a b c => a.All P ∧ b.All P ∧ c.All P

private theorem grid_sound {ξ : Nat → Rat} {b : Nat → I} (hx : ∀ i, (b i).Has (ξ i))
    {n} (p : Poly n) (ok : (grid b p).All (· < 0)) : val ξ p < 0 := by
  induction n with
  | zero => cases p with | c i => exact (Rat.intCast_lt_intCast (a := i) (b := 0)).2 ok
  | succ n ih =>
    obtain ⟨a,c,d⟩ := ok
    have h1 := ih _ a; have h2 := ih _ c; have h3 := ih _ d
    obtain ⟨hd,hl,hr⟩ := hx n
    have hp := Rat.natCast_pos.mpr hd
    cases p with
    | c i =>
      simp only [fix,val,I.lo,coef,Rat.intCast_mul,Rat.intCast_natCast] at h1
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos hp hp))
        (show 0 ≤ (i:Rat) from Rat.not_lt.mp hn)
      grind
    | x r s t =>
      simp only [fix,I.lo,I.mid,I.hi,coef,val_add,val_mul,Rat.intCast_add,
        Rat.intCast_mul,Rat.intCast_natCast] at h1 h2 h3
      exact quadratic hp hl hr (by grind) (by grind) (by grind)

def norm {n} : Poly n → Nat
  | .c i => i.natAbs
  | .x a b c => norm a+norm b+norm c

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

def Co.bound (a : Co) := max (max a.u.natAbs a.v.natAbs) a.w.natAbs
def I.bound (a : I) := max (max a.lo.bound a.mid.bound) a.hi.bound
def amp (b : Nat → I) : Nat → Nat
  | 0 => 1
  | n+1 => amp b n*(b n).bound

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

def width (m n : Nat) := (m+1)*3^n
def base (m n : Nat) := 2^(width m n)
def mask (m : Nat) : Nat → Nat
  | 0 => 2^m
  | n+1 => let a := mask m n; a+((a+(a <<< width m n)) <<< width m n)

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

def pack (m : Nat) {n} : Grid n → Int
  | .one i => i
  | .three (n := k) a b c => pack m a+(base m k:Int)*(pack m b+(base m k:Int)*pack m c)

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

def ipol (f : Nat → Co) : {n : Nat} → Poly n → Int
  | 0, .c i => i
  | n+1, .c i => (f n).u * ipol f (Poly.c (n := n) i)
  | n+1, .x a b c => (f n).u*ipol f a+(f n).v*ipol f b+(f n).w*ipol f c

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

def combine (a b c : Int) (w : Nat) := a+((b+(c <<< w)) <<< w)
def weights (box : Nat → I) (m n : Nat) : Co :=
  let t := box n
  let w := width m n
  ⟨combine t.lo.u t.mid.u t.hi.u w,combine t.lo.v t.mid.v t.hi.v w,
    combine t.lo.w t.mid.w t.hi.w w⟩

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

def packedNegative {n} (box : Nat → I) (p : Poly n) (m : Nat) : Bool :=
  decide (amp box n*norm p < 2^m) &&
    ((ipol (weights box m) p+(mask m n:Int)).toNat &&& mask m n == 0)

private theorem packedNegative_sound {ξ : Nat → Rat} {b : Nat → I} (hx : ∀ i, (b i).Has (ξ i))
    {n} (p : Poly n) (m : Nat) (ok : packedNegative b p m = true) : val ξ p < 0 := by
  simp only [packedNegative,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  exact grid_sound hx p (mask_sound _ (gridBound b p ok.1) (by rw [pack_eq]; exact ok.2))

inductive Tree where
  | leaf (weights : List Weight)
  | cut (i : Nat) (interval : I) (left right : Tree)

def put (box : Nat → I) (i : Nat) (v : I) (j : Nat) := if i=j then v else box j
def verify {n} (ps : List (Poly n)) (b : Nat → I) : Tree → Bool
  | .leaf w =>
    let p := combo ps w
    packedNegative b p ((amp b n*norm p).log2+1)
  | .cut i a l r =>
    decide (b i = a) && (verify ps (put b i a.left) l && verify ps (put b i a.right) r)

theorem verify_sound {ξ : Nat → Rat} {n} {ps : List (Poly n)}
    (ok : ∀ p ∈ ps, 0 ≤ val ξ p) (t : Tree) (b : Nat → I)
    (hx : ∀ i, (b i).Has (ξ i)) (checked : verify ps b t = true) : False := by
  induction t generalizing b with
  | leaf w =>
    have := packedNegative_sound hx _ _ checked
    have := combo_sound ok w
    grind
  | cut i a l r il ir =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨rfl,lh,rh⟩ := checked
    rcases splitHas (hx i) with h | h
    · apply il _ _ lh; intro j; by_cases e : i=j
      · subst j; simpa [put] using h
      · simpa [put,e] using hx j
    · apply ir _ _ rh; intro j; by_cases e : i=j
      · subst j; simpa [put] using h
      · simpa [put,e] using hx j

end Check

/-- In order: score deficit, scale, bottom price, normalized top surplus,
normalized opposite surplus, normalized bottom mass, normalized neither mass. -/
structure Point where
  d : Rat
  s : Rat
  q : Rat
  X : Rat
  G : Rat
  P : Rat
  W : Rat

namespace Point
def coord (p : Point) : Nat → Rat
  | 0 => p.d | 1 => p.s | 2 => p.q | 3 => p.X | 4 => p.G | 5 => p.P | 6 => p.W | _ => 0
def β (p : Point) := 3/2-p.d
def A (p : Point) := 1-p.q
def T (p : Point) := 2*p.q-1
def U (p : Point) := 1-p.W
def J (p : Point) := p.U-p.P
def Y (p : Point) := p.X+1/2-p.d
def e (p : Point) := p.G-2*p.d
def D (p : Point) := 1/2+p.s*p.X
def t (p : Point) := 1/2+p.s*(p.G-p.X)
def m (p : Point) := 1/2-p.d-p.s*p.G
def c (p : Point) := 1/2-p.β*p.s
def C (p : Point) := p.m-p.c
def F (p : Point) := p.t-p.m
def M (p : Point) := p.D-p.m
def z (p : Point) := p.D-p.t
def Z (p : Point) := p.q/2-p.s*(p.β+p.A*p.X)
def V₀ (p : Point) := p.X*(p.q-3*p.s)-p.d
def V (p : Point) := p.V₀-(2*p.X-p.G)*p.Z
def Γ (p : Point) := p.c-p.q*p.m
def E (p : Point) := 3*p.s-p.A+p.Γ
def k (p : Point) := p.A*p.G-2*p.d
def be (p : Point) := p.q*p.E-p.T*p.s
def paid (p : Point) := p.q*p.Γ+p.A*(2*p.T*p.s*p.W-p.q+3*p.s+p.Z)+p.s*p.T*p.U
def rawH (p : Point) := 2*p.s*p.A*p.V₀+p.q*(p.M+p.z)*p.E-
  p.s*p.T*(p.U*(2*(p.M+p.z)-p.s*(1-p.Y+p.W))+(p.M+3*p.z)*p.W)
def rawRate (p : Point) := p.A*p.V₀-(2*p.X-p.G)*p.paid-p.z*p.T*(p.P+2*p.A*(1-p.P))
def w (p : Point) := p.s*p.W
def a (p : Point) := p.s*p.U
def Q (p : Point) := p.s*p.J
def α (p : Point) := p.s*p.Y
def K (p : Point) := p.s*p.k
end Point

private theorem splitVerified {n} {ps : List (Check.Poly n)} {b : Nat → Check.I}
    {i : Nat} {a : Check.I} {l r : Check.Tree} (h : b i=a)
    (hl : Check.verify ps (Check.put b i a.left) l=true)
    (hr : Check.verify ps (Check.put b i a.right) r=true) :
    Check.verify ps b (.cut i a l r)=true := by simp [Check.verify,h,hl,hr]

-- BEGIN EXACT SEPARATORS
namespace Numeric
open Check

inductive Row where
  | Cp | E | GM | Gamma | J | K | P_e | Quad | U_Y | V | Vzero | WgeJ | bbase | cashE | cashY | chord | floorFlat | gapLimit | gapWing | highA | highBranch | highPrice | largeW | leaf3quad | low | lowBranch | markedF | markedH | missingWeak | noCheap | noJlamCheap | noJordCheap | nonfork | ordinaryTop | ordinaryTop0 | pack | packedTop | pairTwo | phiHigh | phiW | quadHi | rawH | rawHcheap | rawM | rawRate | rawRateP | rposC | rposK | rposStar | sep | smallH | spread | stripHi | stripLo | tinyT | unequalW1 | vpair
  deriving DecidableEq, Repr

def Row.polynomial : Row → Poly 7
  | .Cp => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0))
  | .E => (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.x (.c 3) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 2) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0))
  | .GM => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 1) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 1) (.x (.c (-3)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-1)) (.x (.c 3) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 1) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .Gamma => (.x (.x (.x (.x (.x (.x (.c 1) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .J => (.x (.x (.c 1) (.c (-1)) (.c 0)) (.c (-1)) (.c 0))
  | .K => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 1) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .P_e => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-1)) (.c 0)) (.c 1) (.c 0)) (.c 0) (.c 0))
  | .Quad => (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .U_Y => (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0))
  | .V => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0))) (.x (.x (.x (.c 0) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.c 1) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .Vzero => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 1) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .WgeJ => (.x (.x (.c (-1)) (.c 1) (.c 0)) (.c 2) (.c 0))
  | .bbase => (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-3)) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
  | .cashE => (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 2) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .cashY => (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 0) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c (-2)) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-3)) (.c 6) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
  | .chord => (.x (.x (.x (.x (.x (.x (.c 0) (.c (-6)) (.c 0)) (.x (.c 1) (.x (.c 9) (.c (-2)) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c (-2)) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .floorFlat => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-3)) (.c (-6)) (.c 0)) (.c 0)) (.x (.x (.c 3) (.c 4) (.c 0)) (.x (.c (-3)) (.c 6) (.c 0)) (.c 0)) (.x (.x (.c (-3)) (.c (-2)) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-6)) (.c 0)) (.x (.c 0) (.c 12) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .gapLimit => (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c (-4)) (.c 0)) (.c 0) (.c 0))
  | .gapWing => (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 2) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c 6) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-6)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0))
  | .highA => (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
  | .highBranch => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .highPrice => (.x (.x (.x (.x (.x (.x (.c 101) (.x (.c (-300)) (.c 200) (.c 0)) (.c 0)) (.c (-100)) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-200)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .largeW => (.x (.c (-27)) (.x (.x (.x (.x (.x (.c 0) (.c 1000) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .leaf3quad => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 2)) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.c 0) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .low => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .lowBranch => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .markedF => (.x (.x (.x (.x (.x (.c 0) (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 1) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c 0) (.x (.c (-2)) (.c (-4)) (.c 0))) (.x (.c 0) (.c 1) (.x (.c 1) (.c 2) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c 4)) (.x (.c 0) (.c 0) (.c (-8))) (.x (.c 0) (.c 0) (.c 4)))) (.x (.x (.x (.c 0) (.c 0) (.x (.c 1) (.c 2) (.c 0))) (.x (.c 0) (.c (-1)) (.x (.c 1) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 1) (.c 6) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c (-2))) (.x (.c 0) (.c 0) (.c 4)) (.x (.c 0) (.c 0) (.c (-4)))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 0) (.c 4))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .markedH => (.x (.x (.x (.x (.x (.x (.c 0) (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0))) (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c (-1)) (.c 2)) (.x (.c 2) (.c 4) (.c 0))) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c 0) (.x (.c (-2)) (.c (-8)) (.c 0))) (.x (.c 0) (.c 1) (.x (.c 1) (.c 6) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.x (.c 0) (.c 0) (.c 8)))) (.x (.x (.x (.c 0) (.c 0) (.x (.c 2) (.c 4) (.c 0))) (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.x (.c 0) (.c 6) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-6)))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 0) (.c 4))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 0) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
  | .missingWeak => (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c (-2)) (.c 0))
  | .noCheap => (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c (-4)) (.c 0)) (.c (-2)) (.c 0))
  | .noJlamCheap => (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0)) (.x (.c 1) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c (-1))) (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 0) (.c 2) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c 0) (.c 8) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .noJordCheap => (.x (.x (.x (.x (.x (.x (.c 1) (.c (-2)) (.c 0)) (.c (-1)) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-6)) (.c 0)) (.x (.c 0) (.c 8) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .nonfork => (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c (-2)) (.c 0))
  | .ordinaryTop => (.x (.x (.x (.x (.x (.x (.c 1) (.c (-2)) (.c 0)) (.c (-1)) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-6)) (.c 0)) (.x (.c 0) (.c 8) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .ordinaryTop0 => (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 1) (.c 2) (.c 0)) (.c (-1))) (.x (.c 0) (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-10)) (.c 0)) (.x (.c 0) (.c 8) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .pack => (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.x (.c (-7)) (.c (-2)) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 8) (.c 0))) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c (-2)) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 8) (.c 0)) (.x (.c 0) (.c (-8)) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 4) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .packedTop => (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0)) (.x (.c 1) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c (-1))) (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 0) (.c 2) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c 0) (.c 8) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .pairTwo => (.x (.x (.x (.x (.x (.x (.c 0) (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0))) (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c (-1)) (.c 2)) (.x (.c 2) (.c 4) (.c 0))) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c 0) (.x (.c (-2)) (.c (-8)) (.c 0))) (.x (.c 0) (.c 1) (.x (.c 1) (.c 6) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.x (.c 0) (.c 0) (.c 8)))) (.x (.x (.x (.c 0) (.c 0) (.x (.c 2) (.c 4) (.c 0))) (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.x (.c 0) (.c 6) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-6)))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 0) (.c 4))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 8) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 0) (.c (-4))) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c (-8))) (.x (.c 0) (.c 0) (.c 16)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 0) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
  | .phiHigh => (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c (-6)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c (-2)) (.c 8) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.c (-2)) (.c 4) (.c 0)) (.c 0)) (.x (.x (.c 4) (.c (-8)) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c (-2)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c (-2)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .phiW => (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c (-6)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c (-2)) (.c 8) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.c (-2)) (.c 4) (.c 0)) (.c 0)) (.x (.x (.c 4) (.c (-8)) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c (-2)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c (-4)) (.c 8) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .quadHi => (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0))
  | .rawH => (.x (.x (.x (.x (.x (.x (.c 0) (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0))) (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c (-1)) (.c 2)) (.x (.c 2) (.c 4) (.c 0))) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 1) (.x (.c (-7)) (.c 6) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c 6) (.c 0)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.x (.c 0) (.c 2) (.c 0)) (.c 0))) (.x (.c 0) (.c 0) (.x (.c 0) (.c 0) (.c 6))) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 0) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
  | .rawHcheap => (.x (.x (.x (.x (.x (.x (.c 0) (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0))) (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c (-1)) (.c 2)) (.x (.c 2) (.c 4) (.c 0))) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c 0) (.x (.c (-2)) (.c (-8)) (.c 0))) (.x (.c 0) (.c 1) (.x (.c 1) (.c 6) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.x (.c 0) (.c 0) (.c 8)))) (.x (.x (.x (.c 0) (.c 0) (.x (.c 2) (.c 4) (.c 0))) (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.x (.c 0) (.c 6) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-6)))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 0) (.c 4))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-32))) (.x (.c 0) (.c 0) (.c 32))) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c (-8))) (.x (.c 0) (.c 0) (.c 24)) (.x (.c 0) (.c 0) (.c (-16)))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 0) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
  | .rawM => (.x (.x (.x (.x (.x (.c 0) (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 1) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 1) (.x (.c (-3)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-1)) (.x (.c 3) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 1) (.c 4) (.c 0)) (.c 0))) (.x (.c 0) (.c 0) (.x (.c 0) (.c 0) (.c 2))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 0) (.c 2))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .rawRate => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.x (.c 2) (.c (-14)) (.c 0)) (.x (.x (.c (-2)) (.c (-4)) (.c 0)) (.c 16) (.c 0))) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c 0) (.c 4) (.c 0)))) (.x (.x (.x (.c 0) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.x (.c 0) (.c 10) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c (-8)) (.c 0))) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-6)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 2) (.c 0))) (.c 0) (.c 0))) (.x (.x (.c 0) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 0) (.c 16) (.c 0)) (.x (.c 0) (.c (-16)) (.c 0))) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c 0) (.c 8) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-16)) (.c 0)) (.x (.c 0) (.c 16) (.c 0))) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 8) (.c 0)) (.x (.c 0) (.c (-8)) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .rawRateP => (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 3) (.c 6) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c (-2)) (.c (-4)) (.c 0)) (.c 0))) (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.x (.c 2) (.c (-14)) (.c 0)) (.x (.x (.c (-2)) (.c (-4)) (.c 0)) (.c 16) (.c 0))) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c 0) (.c 4) (.c 0)))) (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.x (.c 0) (.c (-2)) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-6)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 2) (.c 0))) (.c 0) (.c 0))) (.x (.x (.c 0) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 0) (.c 16) (.c 0)) (.x (.c 0) (.c (-16)) (.c 0))) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c 0) (.c 8) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 6) (.c 0)) (.x (.c 3) (.c (-6)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c (-2)) (.c 4) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-16)) (.c 0)) (.x (.c 0) (.c 16) (.c 0))) (.c 0)) (.x (.x (.x (.c 0) (.c (-6)) (.c 0)) (.x (.c 0) (.c 20) (.c 0)) (.x (.c 0) (.c (-16)) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-6)) (.c 0)) (.x (.c 0) (.c 4) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
  | .rposC => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 1) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .rposK => (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c (-6)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c (-2)) (.c 8) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0)) (.c 0)) (.x (.x (.c 2) (.c (-4)) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .rposStar => (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c (-4)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c (-2)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c 2) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .sep => (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .smallH => (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c (-2)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 2) (.c (-4)) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c (-1)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .spread => (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
  | .stripHi => (.x (.c 19) (.x (.x (.x (.x (.x (.c 0) (.c (-400)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
  | .stripLo => (.x (.c (-1)) (.c 100) (.c 0))
  | .tinyT => (.x (.x (.x (.x (.x (.c 101) (.c (-200)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
  | .unequalW1 => (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0))
  | .vpair => (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 2) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0))) (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.x (.c 1) (.c (-8)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 0) (.c 8) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))

def Row.factor : Row → Nat
  | .Cp => 2
  | .E => 2
  | .GM => 2
  | .Gamma => 2
  | .J => 1
  | .K => 1
  | .P_e => 1
  | .Quad => 2
  | .U_Y => 2
  | .V => 2
  | .Vzero => 1
  | .WgeJ => 1
  | .bbase => 2
  | .cashE => 2
  | .cashY => 2
  | .chord => 2
  | .floorFlat => 2
  | .gapLimit => 2
  | .gapWing => 2
  | .highA => 2
  | .highBranch => 1
  | .highPrice => 200
  | .largeW => 1000
  | .leaf3quad => 2
  | .low => 1
  | .lowBranch => 1
  | .markedF => 2
  | .markedH => 2
  | .missingWeak => 2
  | .noCheap => 2
  | .noJlamCheap => 2
  | .noJordCheap => 2
  | .nonfork => 2
  | .ordinaryTop => 2
  | .ordinaryTop0 => 2
  | .pack => 2
  | .packedTop => 2
  | .pairTwo => 2
  | .phiHigh => 2
  | .phiW => 2
  | .quadHi => 2
  | .rawH => 2
  | .rawHcheap => 2
  | .rawM => 2
  | .rawRate => 2
  | .rawRateP => 2
  | .rposC => 1
  | .rposK => 2
  | .rposStar => 2
  | .sep => 1
  | .smallH => 1
  | .spread => 2
  | .stripHi => 400
  | .stripLo => 100
  | .tinyT => 200
  | .unequalW1 => 2
  | .vpair => 2

/-- Nonnegative source slacks, after multiplication only by positive denominators. -/
def Row.slack : Row → Point → Rat
  | .Cp, p => p.C-p.s*(p.P+p.e)
  | .E, p => p.q*p.E-p.s*p.T*p.P
  | .GM, p => p.M*p.Γ-p.A*(1/2-p.m)+p.s*(p.β-3*p.m)
  | .Gamma, p => p.Γ
  | .J, p => p.J
  | .K, p => p.k
  | .P_e, p => p.P-p.e
  | .Quad, p => p.P*(p.C-p.s*p.P)-p.s*p.e*p.U
  | .U_Y, p => p.U-p.Y
  | .V, p => p.V
  | .Vzero, p => p.V₀
  | .WgeJ, p => p.W-p.J
  | .bbase, p => p.s*p.U*(p.U-p.Y)-p.P*(p.F-2*p.s*p.W)
  | .cashE, p => p.P*(p.C-p.s*(p.P+p.e))-p.s*p.e*(p.J+p.W-p.U+p.Y)
  | .cashY, p => p.P*(p.C-p.s*(p.P+p.e))-p.s*p.J*(p.Y-p.J)-p.s*p.e*(p.W-p.U+p.Y)
  | .chord, p => p.A*(p.q-3*p.s)-p.q*p.Γ
  | .floorFlat, p => p.β*p.A*p.A-3*(p.A*(p.c-p.q+3*p.s)+p.T*p.s*p.U)
  | .gapLimit, p => 1-p.Y-2*p.P
  | .gapWing, p => p.P*(p.C-p.s*(2*p.e+p.P))-p.s*p.e*p.Y
  | .highA, p => p.s*(1-2*p.W)*(p.U-p.Y)-p.s*p.e*p.W-p.P*(p.F-2*p.s*p.W)
  | .highBranch, p => 3*p.s*(p.G-p.X)+p.d
  | .highPrice, p => p.c-(p.q-1/100)*p.D
  | .largeW, p => p.w-27/1000
  | .leaf3quad, p => p.Y*(p.s*(3/2-3*p.d-p.Y)-p.d)-p.s*p.e*(1+p.Y)
  | .low, p => 3*p.s*(p.X-p.G)-p.d
  | .lowBranch, p => 3*p.s*(p.X-p.G)-p.d
  | .markedF, p => p.s*p.A*p.V+p.F*p.be
  | .markedH, p => 2*p.s*p.A*p.V+p.F*p.be+p.s*p.T*p.U*(p.s*(1-p.Y+p.W)-p.F)
  | .missingWeak, p => p.J-p.Y
  | .noCheap, p => p.J-p.Y-p.P
  | .noJlamCheap, p => p.A*(p.q-3*p.s-p.Z-2*p.s*p.T*p.W)-p.s*p.T*(p.U+p.P)
  | .noJordCheap, p => p.A*(1-p.D-4*p.s*p.W)-p.s*(p.U+p.P)
  | .nonfork, p => p.J-p.Y
  | .ordinaryTop, p => p.A*(1-p.D-4*p.s*p.W)-p.s*p.U
  | .ordinaryTop0, p => p.q*p.A*(1-p.D-4*p.s*p.W)-p.s*(p.q*p.P+p.A*p.J)
  | .pack, p => p.q*(p.A-p.Γ-(1+4*p.A)*p.s+p.T*p.w)-p.s*p.T*p.T*p.P
  | .packedTop, p => p.A*(p.q-3*p.s-p.Z-2*p.T*p.s*p.W)-p.T*p.s*p.U
  | .pairTwo, p => 2*p.s*p.A*p.V-2*p.s*p.T*p.F*p.J+p.F*(p.q*p.E-p.s*p.T*p.P)+p.s*p.T*(p.s*p.U*(1-p.Y+p.W)-p.P*p.F)
  | .phiHigh, p => p.A*p.k-p.T*(p.J-p.Y+p.e)
  | .phiW, p => p.A*p.k-p.T*(p.J-p.Y+p.e-p.W)
  | .quadHi, p => p.P*(p.C-p.s*p.P)-p.s*p.e
  | .rawH, p => p.rawH
  | .rawHcheap, p => p.rawH-2*p.s*(2*p.X-p.G)*p.paid
  | .rawM, p => p.s*p.A*p.V₀+p.q*p.M*p.E-p.s*p.T*(p.M+p.z)
  | .rawRate, p => p.rawRate
  | .rawRateP, p => p.rawRate-p.A*p.T*p.U*(p.F-p.s*(1-p.Y+p.W))
  | .rposC, p => p.s*(3/2+3*p.d-p.Y-3*p.G)-p.d
  | .rposK, p => p.A*p.k-p.T*p.Y
  | .rposStar, p => p.s*(p.A*(3/2+p.d-(2+p.q)*p.G)-p.q*p.Y)-p.A*p.d
  | .sep, p => 2*p.X-p.G
  | .smallH, p => 2*p.A*p.k-p.T*p.U
  | .spread, p => p.s*p.U*(1-p.Y+p.W)-p.P*p.F
  | .stripHi, p => 475/10000-p.w
  | .stripLo, p => p.W-1/100
  | .tinyT, p => 505/1000-p.q
  | .unequalW1, p => p.P*(p.C-p.s*(p.P+p.e+p.W))-p.s*p.e*p.J
  | .vpair, p => p.V-p.T*p.U*(p.F-p.s*(1-p.Y+p.W))

private theorem row_value (p : Point) (r : Row) :
    val p.coord r.polynomial = (r.factor:Rat)*r.slack p := by
  cases r <;> simp only [Row.polynomial,Row.factor,Row.slack,val,Point.coord,Point.rawH,
    Point.rawRate,Point.paid,Point.w,Point.be,Point.V,Point.V₀,Point.Z,Point.E,Point.Γ,
    Point.F,Point.M,Point.z,Point.C,Point.k,Point.D,Point.t,Point.m,Point.c,
    Point.β,Point.T,Point.A,Point.J,Point.U,Point.Y,Point.e] <;> grind

def Holds (p : Point) (rows : List Row) := ∀ r ∈ rows, 0 ≤ r.slack p
def Domain (p : Point) (b : Nat → I) := ∀ i, (b i).Has (p.coord i)
private theorem impossible {p : Point} {rows : List Row} {b : Nat → I} {t : Tree}
    (box : Domain p b) (hs : Holds p rows) (verified : verify (rows.map Row.polynomial) b t = true) : False := by
  apply verify_sound (ξ := p.coord) _ t b box verified
  intro poly h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  rw [row_value]
  exact Rat.mul_nonneg Rat.natCast_nonneg (hs r hr)

private theorem combine {p : Point} {needed base extra : List Row} (hb : Holds p base) (he : Holds p extra)
    (ok : needed.all (fun r => (base++extra).contains r) = true) : Holds p needed := by
  intro r hr
  have hit := List.all_eq_true.mp ok r hr
  have mem : r ∈ base++extra := List.contains_iff_mem.mp hit
  rcases List.mem_append.mp mem with h | h
  · exact hb _ h
  · exact he _ h


set_option maxRecDepth 8192

def gapBox : Nat → I
  | 0 => ⟨9, 11, 250⟩
  | 1 => ⟨69, 500, 3000⟩
  | 2 => ⟨1, 2, 2⟩
  | 3 => ⟨0, 11, 20⟩
  | 4 => ⟨0, 109, 100⟩
  | 5 => ⟨0, 1, 1⟩
  | 6 => ⟨0, 1, 1⟩
  | _ => ⟨0,0,1⟩

def gapRows : List Row := [.K, .sep, .gapLimit, .gapWing, .highPrice, .GM]
private def gapLBox : Nat → I := put gapBox 4 (I.left ⟨0,109,100⟩)
private def gapLLBox : Nat → I := put gapLBox 3 (I.left ⟨0,11,20⟩)
private def gapLLLBox : Nat → I := put gapLLBox 4 (I.left ⟨0,109,200⟩)
private def gapLLLLBox : Nat → I := put gapLLLBox 2 (I.left ⟨1,2,2⟩)
private def gapLLLLLBox : Nat → I := put gapLLLLBox 2 (I.left ⟨2,3,4⟩)
private def gapLLLLLProof : Tree :=
  (.cut 3 ⟨0,11,40⟩ 
  (.cut 1 ⟨69,500,3000⟩ (.leaf [(5,1)]) 
  (.cut 2 ⟨4,5,8⟩ (.leaf [(4,1), (5,2500)]) 
  (.cut 1 ⟨569,1000,6000⟩ (.leaf [(4,1), (5,2000)]) (.leaf [(1,600), (4,67), (5,100000)])))) 
  (.cut 1 ⟨69,500,3000⟩ (.leaf [(5,1)]) 
  (.cut 4 ⟨0,109,400⟩ (.leaf [(0,1)]) 
  (.cut 2 ⟨4,5,8⟩ 
  (.cut 1 ⟨569,1000,6000⟩ (.leaf [(5,1)]) (.leaf [(2,20), (3,400), (4,9), (5,20000)])) 
  (.cut 4 ⟨109,218,800⟩ (.leaf [(4,3), (5,10000)]) 
  (.cut 1 ⟨569,1000,6000⟩ (.leaf [(2,350), (3,12425), (4,96), (5,250000)]) (.leaf [(2,1750), (3,37550), (4,333), (5,500000)])))))))
set_option maxHeartbeats 0 in
private theorem gapLLLLL_checked : verify (gapRows.map Row.polynomial) gapLLLLLBox gapLLLLLProof = true := by decide +kernel

private def gapLLLLRBox : Nat → I := put gapLLLLBox 2 (I.right ⟨2,3,4⟩)
private def gapLLLLRLBox : Nat → I := put gapLLLLRBox 1 (I.left ⟨69,500,3000⟩)
private def gapLLLLRLProof : Tree :=
  (.cut 2 ⟨5,6,8⟩ (.leaf [(0,50), (2,1), (3,48), (5,500)]) 
  (.cut 3 ⟨0,11,40⟩ 
  (.cut 5 ⟨0,1,1⟩ (.leaf [(0,1900), (1,75), (2,50), (3,2525), (4,2), (5,12500)]) (.leaf [(2,1)])) 
  (.cut 2 ⟨11,12,16⟩ 
  (.cut 5 ⟨0,1,1⟩ (.leaf [(0,1098), (2,24), (3,1705), (5,10000)]) (.leaf [(2,1)])) (.leaf [(0,5768), (2,86), (3,4397), (5,10000)]))))
set_option maxHeartbeats 0 in
private theorem gapLLLLRL_checked : verify (gapRows.map Row.polynomial) gapLLLLRLBox gapLLLLRLProof = true := by decide +kernel

private def gapLLLLRRBox : Nat → I := put gapLLLLRBox 1 (I.right ⟨69,500,3000⟩)
private def gapLLLLRRLBox : Nat → I := put gapLLLLRRBox 4 (I.left ⟨0,109,400⟩)
private def gapLLLLRRLProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem gapLLLLRRL_checked : verify (gapRows.map Row.polynomial) gapLLLLRRLBox gapLLLLRRLProof = true := by decide +kernel

private def gapLLLLRRRBox : Nat → I := put gapLLLLRRBox 4 (I.right ⟨0,109,400⟩)
private def gapLLLLRRRLBox : Nat → I := put gapLLLLRRRBox 1 (I.left ⟨569,1000,6000⟩)
private def gapLLLLRRRLLBox : Nat → I := put gapLLLLRRRLBox 2 (I.left ⟨5,6,8⟩)
private def gapLLLLRRRLLProof : Tree :=
  (.cut 1 ⟨1138,1569,12000⟩ 
  (.cut 3 ⟨0,11,40⟩ 
  (.cut 2 ⟨10,11,16⟩ (.leaf [(5,1)]) 
  (.cut 2 ⟨21,22,32⟩ (.leaf [(0,1500), (2,400), (3,17250), (4,261), (5,500000)]) 
  (.cut 1 ⟨2276,2707,24000⟩ (.leaf [(0,4), (2,1), (3,46), (5,1000)]) (.leaf [(0,189200), (1,22800), (2,10800), (3,479800), (4,5797), (5,10000000)])))) 
  (.cut 2 ⟨10,11,16⟩ (.leaf [(0,28400), (2,1600), (3,58900), (4,333), (5,1000000)]) 
  (.cut 4 ⟨109,218,800⟩ (.leaf [(0,1)]) 
  (.cut 3 ⟨11,22,80⟩ 
  (.cut 5 ⟨0,1,1⟩ (.leaf [(0,74240), (2,5580), (3,232980), (4,933), (5,2000000)]) (.leaf [(2,1)])) (.leaf [(0,202800), (2,20800), (3,778400), (4,4413), (5,10000000)]))))) 
  (.cut 3 ⟨0,11,40⟩ (.leaf [(1,4400), (2,600), (3,23700), (4,667), (5,1000000)]) (.leaf [(2,550), (3,19350), (4,319), (5,500000)])))
set_option maxHeartbeats 0 in
private theorem gapLLLLRRRLL_checked : verify (gapRows.map Row.polynomial) gapLLLLRRRLLBox gapLLLLRRRLLProof = true := by decide +kernel

private def gapLLLLRRRLRBox : Nat → I := put gapLLLLRRRLBox 2 (I.right ⟨5,6,8⟩)
private def gapLLLLRRRLRLBox : Nat → I := put gapLLLLRRRLRBox 4 (I.left ⟨109,218,800⟩)
private def gapLLLLRRRLRLProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem gapLLLLRRRLRL_checked : verify (gapRows.map Row.polynomial) gapLLLLRRRLRLBox gapLLLLRRRLRLProof = true := by decide +kernel

private def gapLLLLRRRLRRBox : Nat → I := put gapLLLLRRRLRBox 4 (I.right ⟨109,218,800⟩)
private def gapLLLLRRRLRRLBox : Nat → I := put gapLLLLRRRLRRBox 3 (I.left ⟨0,11,40⟩)
private def gapLLLLRRRLRRLProof : Tree :=
  (.cut 1 ⟨1138,1569,12000⟩ 
  (.cut 2 ⟨11,12,16⟩ 
  (.cut 2 ⟨22,23,32⟩ 
  (.cut 1 ⟨2276,2707,24000⟩ 
  (.cut 5 ⟨0,1,1⟩ (.leaf [(0,13400), (1,1400), (2,850), (3,42150), (4,249), (5,500000)]) (.leaf [(2,1)])) (.leaf [(0,11200), (1,2400), (2,1000), (3,48700), (4,759), (5,1000000)])) 
  (.cut 1 ⟨2276,2707,24000⟩ 
  (.cut 5 ⟨0,1,1⟩ (.leaf [(0,4800), (1,400), (2,200), (3,10300), (4,47), (5,100000)]) (.leaf [(2,1)])) (.leaf [(1,10), (4,1)]))) (.leaf [(0,24), (1,6), (4,1)])) (.leaf [(4,1)]))
set_option maxHeartbeats 0 in
private theorem gapLLLLRRRLRRL_checked : verify (gapRows.map Row.polynomial) gapLLLLRRRLRRLBox gapLLLLRRRLRRLProof = true := by decide +kernel

private def gapLLLLRRRLRRRBox : Nat → I := put gapLLLLRRRLRRBox 3 (I.right ⟨0,11,40⟩)
private def gapLLLLRRRLRRRProof : Tree :=
  (.cut 2 ⟨11,12,16⟩ 
  (.cut 1 ⟨1138,1569,12000⟩ 
  (.cut 3 ⟨11,22,80⟩ 
  (.cut 5 ⟨0,1,1⟩ (.leaf [(0,2000), (2,100), (3,5400), (4,27), (5,50000)]) (.leaf [(2,1)])) (.leaf [(0,15400), (2,850), (3,38150), (4,251), (5,500000)])) (.leaf [(4,1)])) (.leaf [(4,1)]))
set_option maxHeartbeats 0 in
private theorem gapLLLLRRRLRRR_checked : verify (gapRows.map Row.polynomial) gapLLLLRRRLRRRBox gapLLLLRRRLRRRProof = true := by decide +kernel

private def gapLLLLRRRLRRProof := Tree.cut 3 ⟨0,11,40⟩ gapLLLLRRRLRRLProof gapLLLLRRRLRRRProof
private theorem gapLLLLRRRLRR_checked : verify (gapRows.map Row.polynomial) gapLLLLRRRLRRBox gapLLLLRRRLRRProof = true := splitVerified (by decide) gapLLLLRRRLRRL_checked gapLLLLRRRLRRR_checked

private def gapLLLLRRRLRProof := Tree.cut 4 ⟨109,218,800⟩ gapLLLLRRRLRLProof gapLLLLRRRLRRProof
private theorem gapLLLLRRRLR_checked : verify (gapRows.map Row.polynomial) gapLLLLRRRLRBox gapLLLLRRRLRProof = true := splitVerified (by decide) gapLLLLRRRLRL_checked gapLLLLRRRLRR_checked

private def gapLLLLRRRLProof := Tree.cut 2 ⟨5,6,8⟩ gapLLLLRRRLLProof gapLLLLRRRLRProof
private theorem gapLLLLRRRL_checked : verify (gapRows.map Row.polynomial) gapLLLLRRRLBox gapLLLLRRRLProof = true := splitVerified (by decide) gapLLLLRRRLL_checked gapLLLLRRRLR_checked

private def gapLLLLRRRRBox : Nat → I := put gapLLLLRRRBox 1 (I.right ⟨569,1000,6000⟩)
private def gapLLLLRRRRProof : Tree :=(.leaf [(0,20), (1,8), (4,1)])
set_option maxHeartbeats 0 in
private theorem gapLLLLRRRR_checked : verify (gapRows.map Row.polynomial) gapLLLLRRRRBox gapLLLLRRRRProof = true := by decide +kernel

private def gapLLLLRRRProof := Tree.cut 1 ⟨569,1000,6000⟩ gapLLLLRRRLProof gapLLLLRRRRProof
private theorem gapLLLLRRR_checked : verify (gapRows.map Row.polynomial) gapLLLLRRRBox gapLLLLRRRProof = true := splitVerified (by decide) gapLLLLRRRL_checked gapLLLLRRRR_checked

private def gapLLLLRRProof := Tree.cut 4 ⟨0,109,400⟩ gapLLLLRRLProof gapLLLLRRRProof
private theorem gapLLLLRR_checked : verify (gapRows.map Row.polynomial) gapLLLLRRBox gapLLLLRRProof = true := splitVerified (by decide) gapLLLLRRL_checked gapLLLLRRR_checked

private def gapLLLLRProof := Tree.cut 1 ⟨69,500,3000⟩ gapLLLLRLProof gapLLLLRRProof
private theorem gapLLLLR_checked : verify (gapRows.map Row.polynomial) gapLLLLRBox gapLLLLRProof = true := splitVerified (by decide) gapLLLLRL_checked gapLLLLRR_checked

private def gapLLLLProof := Tree.cut 2 ⟨2,3,4⟩ gapLLLLLProof gapLLLLRProof
private theorem gapLLLL_checked : verify (gapRows.map Row.polynomial) gapLLLLBox gapLLLLProof = true := splitVerified (by decide) gapLLLLL_checked gapLLLLR_checked

private def gapLLLRBox : Nat → I := put gapLLLBox 2 (I.right ⟨1,2,2⟩)
private def gapLLLRProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem gapLLLR_checked : verify (gapRows.map Row.polynomial) gapLLLRBox gapLLLRProof = true := by decide +kernel

private def gapLLLProof := Tree.cut 2 ⟨1,2,2⟩ gapLLLLProof gapLLLRProof
private theorem gapLLL_checked : verify (gapRows.map Row.polynomial) gapLLLBox gapLLLProof = true := splitVerified (by decide) gapLLLL_checked gapLLLR_checked

private def gapLLRBox : Nat → I := put gapLLBox 4 (I.right ⟨0,109,200⟩)
private def gapLLRLBox : Nat → I := put gapLLRBox 1 (I.left ⟨69,500,3000⟩)
private def gapLLRLProof : Tree :=
  (.cut 2 ⟨1,2,2⟩ (.leaf [(0,90), (1,12), (2,8), (3,409), (5,1000)]) 
  (.cut 1 ⟨138,569,6000⟩ (.leaf [(3,1)]) (.leaf [(0,2127), (1,187), (2,83), (3,5000)])))
set_option maxHeartbeats 0 in
private theorem gapLLRL_checked : verify (gapRows.map Row.polynomial) gapLLRLBox gapLLRLProof = true := by decide +kernel

private def gapLLRRBox : Nat → I := put gapLLRBox 1 (I.right ⟨69,500,3000⟩)
private def gapLLRRProof : Tree :=
  (.cut 2 ⟨1,2,2⟩ 
  (.cut 2 ⟨2,3,4⟩ 
  (.cut 3 ⟨0,11,40⟩ 
  (.cut 2 ⟨4,5,8⟩ (.leaf [(1,120), (4,1), (5,2000)]) 
  (.cut 1 ⟨569,1000,6000⟩ (.leaf [(1,1000), (2,600), (3,18000), (4,41), (5,100000)]) (.leaf [(1,232), (2,8), (3,256), (4,3), (5,4000)]))) 
  (.cut 1 ⟨569,1000,6000⟩ (.leaf [(1,200), (2,350), (3,11050), (4,19), (5,50000)]) 
  (.cut 2 ⟨4,5,8⟩ (.leaf [(1,150), (2,225), (3,5525), (4,17), (5,25000)]) (.leaf [(1,9000), (2,7500), (3,221400), (4,959), (5,1000000)])))) 
  (.cut 5 ⟨0,1,1⟩ 
  (.cut 3 ⟨0,11,40⟩ (.leaf [(1,5400), (2,1700), (3,100000), (4,61)]) (.leaf [(2,1700), (3,100000), (4,59)])) (.leaf [(2,1)]))) (.leaf [(4,1)]))
set_option maxHeartbeats 0 in
private theorem gapLLRR_checked : verify (gapRows.map Row.polynomial) gapLLRRBox gapLLRRProof = true := by decide +kernel

private def gapLLRProof := Tree.cut 1 ⟨69,500,3000⟩ gapLLRLProof gapLLRRProof
private theorem gapLLR_checked : verify (gapRows.map Row.polynomial) gapLLRBox gapLLRProof = true := splitVerified (by decide) gapLLRL_checked gapLLRR_checked

private def gapLLProof := Tree.cut 4 ⟨0,109,200⟩ gapLLLProof gapLLRProof
private theorem gapLL_checked : verify (gapRows.map Row.polynomial) gapLLBox gapLLProof = true := splitVerified (by decide) gapLLL_checked gapLLR_checked

private def gapLRBox : Nat → I := put gapLBox 3 (I.right ⟨0,11,20⟩)
private def gapLRLBox : Nat → I := put gapLRBox 4 (I.left ⟨0,109,200⟩)
private def gapLRLLBox : Nat → I := put gapLRLBox 2 (I.left ⟨1,2,2⟩)
private def gapLRLLLBox : Nat → I := put gapLRLLBox 1 (I.left ⟨69,500,3000⟩)
private def gapLRLLLProof : Tree :=
  (.cut 2 ⟨2,3,4⟩ (.leaf [(0,40), (2,6), (3,107), (5,1000)]) 
  (.cut 4 ⟨0,109,400⟩ (.leaf [(0,1)]) (.leaf [(0,154), (2,13), (3,345), (5,1000)])))
set_option maxHeartbeats 0 in
private theorem gapLRLLL_checked : verify (gapRows.map Row.polynomial) gapLRLLLBox gapLRLLLProof = true := by decide +kernel

private def gapLRLLRBox : Nat → I := put gapLRLLBox 1 (I.right ⟨69,500,3000⟩)
private def gapLRLLRLBox : Nat → I := put gapLRLLRBox 2 (I.left ⟨2,3,4⟩)
private def gapLRLLRLProof : Tree :=
  (.cut 4 ⟨0,109,400⟩ (.leaf [(0,1)]) 
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 4 ⟨109,218,800⟩ (.leaf [(0,3800), (2,700), (3,12700), (4,11), (5,100000)]) (.leaf [(2,900), (3,20600), (4,29), (5,100000)])) 
  (.cut 3 ⟨11,22,40⟩ 
  (.cut 2 ⟨4,5,8⟩ (.leaf [(2,1040), (3,17360), (4,63), (5,200000)]) (.leaf [(2,500), (3,8000), (4,51), (5,100000)])) (.leaf [(0,12), (2,5), (3,62), (5,200)]))))
set_option maxHeartbeats 0 in
private theorem gapLRLLRL_checked : verify (gapRows.map Row.polynomial) gapLRLLRLBox gapLRLLRLProof = true := by decide +kernel

private def gapLRLLRRBox : Nat → I := put gapLRLLRBox 2 (I.right ⟨2,3,4⟩)
private def gapLRLLRRProof : Tree :=
  (.cut 4 ⟨0,109,400⟩ (.leaf [(0,1)]) 
  (.cut 3 ⟨11,22,40⟩ 
  (.cut 4 ⟨109,218,800⟩ 
  (.cut 1 ⟨569,1000,6000⟩ (.leaf [(0,14800), (2,600), (3,12400), (4,9), (5,100000)]) (.leaf [(4,1)])) 
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 2 ⟨5,6,8⟩ (.leaf [(0,147950), (2,28625), (3,656425), (4,631), (5,2500000)]) (.leaf [(0,1100), (2,75), (3,2500), (4,6)])) (.leaf [(4,1)]))) (.leaf [(0,14), (2,3), (3,38), (5,100)])))
set_option maxHeartbeats 0 in
private theorem gapLRLLRR_checked : verify (gapRows.map Row.polynomial) gapLRLLRRBox gapLRLLRRProof = true := by decide +kernel

private def gapLRLLRProof := Tree.cut 2 ⟨2,3,4⟩ gapLRLLRLProof gapLRLLRRProof
private theorem gapLRLLR_checked : verify (gapRows.map Row.polynomial) gapLRLLRBox gapLRLLRProof = true := splitVerified (by decide) gapLRLLRL_checked gapLRLLRR_checked

private def gapLRLLProof := Tree.cut 1 ⟨69,500,3000⟩ gapLRLLLProof gapLRLLRProof
private theorem gapLRLL_checked : verify (gapRows.map Row.polynomial) gapLRLLBox gapLRLLProof = true := splitVerified (by decide) gapLRLLL_checked gapLRLLR_checked

private def gapLRLRBox : Nat → I := put gapLRLBox 2 (I.right ⟨1,2,2⟩)
private def gapLRLRProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem gapLRLR_checked : verify (gapRows.map Row.polynomial) gapLRLRBox gapLRLRProof = true := by decide +kernel

private def gapLRLProof := Tree.cut 2 ⟨1,2,2⟩ gapLRLLProof gapLRLRProof
private theorem gapLRL_checked : verify (gapRows.map Row.polynomial) gapLRLBox gapLRLProof = true := splitVerified (by decide) gapLRLL_checked gapLRLR_checked

private def gapLRRBox : Nat → I := put gapLRBox 4 (I.right ⟨0,109,200⟩)
private def gapLRRProof : Tree :=
  (.cut 2 ⟨1,2,2⟩ 
  (.cut 1 ⟨69,500,3000⟩ (.leaf [(2,1), (3,49), (5,100)]) (.leaf [(2,875), (3,25000), (4,3)])) 
  (.cut 1 ⟨69,500,3000⟩ (.leaf [(0,138), (2,13), (3,1000), (5,970)]) (.leaf [(4,1)])))
set_option maxHeartbeats 0 in
private theorem gapLRR_checked : verify (gapRows.map Row.polynomial) gapLRRBox gapLRRProof = true := by decide +kernel

private def gapLRProof := Tree.cut 4 ⟨0,109,200⟩ gapLRLProof gapLRRProof
private theorem gapLR_checked : verify (gapRows.map Row.polynomial) gapLRBox gapLRProof = true := splitVerified (by decide) gapLRL_checked gapLRR_checked

private def gapLProof := Tree.cut 3 ⟨0,11,20⟩ gapLLProof gapLRProof
private theorem gapL_checked : verify (gapRows.map Row.polynomial) gapLBox gapLProof = true := splitVerified (by decide) gapLL_checked gapLR_checked

private def gapRBox : Nat → I := put gapBox 4 (I.right ⟨0,109,100⟩)
private def gapRProof : Tree :=(.leaf [(3,1)])
set_option maxHeartbeats 0 in
private theorem gapR_checked : verify (gapRows.map Row.polynomial) gapRBox gapRProof = true := by decide +kernel

private def gapProof := Tree.cut 4 ⟨0,109,100⟩ gapLProof gapRProof
private theorem gap_checked : verify (gapRows.map Row.polynomial) gapBox gapProof = true := splitVerified (by decide) gapL_checked gapR_checked

def leafThreeBox : Nat → I
  | 0 => ⟨36, 55, 1000⟩
  | 1 => ⟨3, 25, 150⟩
  | 2 => ⟨50, 87, 100⟩
  | 3 => ⟨35, 278, 500⟩
  | 4 => ⟨0, 139, 125⟩
  | 5 => ⟨0, 1, 1⟩
  | 6 => ⟨0, 1, 1⟩
  | _ => ⟨0,0,1⟩

def lsLowRows : List Row := [.K, .V, .Vzero, .low, .leaf3quad]
private def lsLowLBox : Nat → I := put leafThreeBox 4 (I.left ⟨0,139,125⟩)
private def lsLowLLBox : Nat → I := put lsLowLBox 4 (I.left ⟨0,139,250⟩)
private def lsLowLLLBox : Nat → I := put lsLowLLBox 4 (I.left ⟨0,139,500⟩)
private def lsLowLLLProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem lsLowLLL_checked : verify (lsLowRows.map Row.polynomial) lsLowLLLBox lsLowLLLProof = true := by decide +kernel

private def lsLowLLRBox : Nat → I := put lsLowLLBox 4 (I.right ⟨0,139,500⟩)
private def lsLowLLRLBox : Nat → I := put lsLowLLRBox 1 (I.left ⟨3,25,150⟩)
private def lsLowLLRLProof : Tree :=
  (.cut 4 ⟨139,278,1000⟩ (.leaf [(0,30), (1,31), (3,17), (4,50)]) (.leaf [(3,6), (4,25)]))
set_option maxHeartbeats 0 in
private theorem lsLowLLRL_checked : verify (lsLowRows.map Row.polynomial) lsLowLLRLBox lsLowLLRLProof = true := by decide +kernel

private def lsLowLLRRBox : Nat → I := put lsLowLLRBox 1 (I.right ⟨3,25,150⟩)
private def lsLowLLRRLBox : Nat → I := put lsLowLLRRBox 2 (I.left ⟨50,87,100⟩)
private def lsLowLLRRLLBox : Nat → I := put lsLowLLRRLBox 4 (I.left ⟨139,278,1000⟩)
private def lsLowLLRRLLProof : Tree :=
  (.cut 3 ⟨35,278,500⟩ 
  (.cut 2 ⟨100,137,200⟩ (.leaf [(1,50), (3,37)]) 
  (.cut 1 ⟨28,50,300⟩ (.leaf [(0,45), (1,50), (3,13), (4,48)]) (.leaf [(1,1)]))) 
  (.cut 1 ⟨28,50,300⟩ (.leaf [(0,78), (1,89), (4,100)]) 
  (.cut 4 ⟨278,417,2000⟩ 
  (.cut 1 ⟨78,100,600⟩ 
  (.cut 3 ⟨313,556,1000⟩ (.leaf [(1,1)]) 
  (.cut 4 ⟨556,695,4000⟩ (.leaf [(0,59), (1,47), (2,13), (4,50)]) (.leaf [(0,21), (1,50), (4,49)]))) 
  (.cut 2 ⟨100,137,200⟩ (.leaf [(0,114), (1,100), (2,32), (4,93)]) (.leaf [(0,1)]))) (.leaf [(0,2), (1,100), (4,59)]))))
set_option maxHeartbeats 0 in
private theorem lsLowLLRRLL_checked : verify (lsLowRows.map Row.polynomial) lsLowLLRRLLBox lsLowLLRRLLProof = true := by decide +kernel

private def lsLowLLRRLRBox : Nat → I := put lsLowLLRRLBox 4 (I.right ⟨139,278,1000⟩)
private def lsLowLLRRLRProof : Tree :=
  (.cut 3 ⟨35,278,500⟩ 
  (.cut 1 ⟨28,50,300⟩ 
  (.cut 4 ⟨417,556,2000⟩ (.leaf [(0,34), (1,41), (3,17), (4,50)]) (.leaf [(3,1)])) (.leaf [(0,42), (1,50), (3,13), (4,48)])) 
  (.cut 1 ⟨28,50,300⟩ (.leaf [(0,5), (1,6), (4,10)]) (.leaf [(0,72), (1,85), (4,100)])))
set_option maxHeartbeats 0 in
private theorem lsLowLLRRLR_checked : verify (lsLowRows.map Row.polynomial) lsLowLLRRLRBox lsLowLLRRLRProof = true := by decide +kernel

private def lsLowLLRRLProof := Tree.cut 4 ⟨139,278,1000⟩ lsLowLLRRLLProof lsLowLLRRLRProof
private theorem lsLowLLRRL_checked : verify (lsLowRows.map Row.polynomial) lsLowLLRRLBox lsLowLLRRLProof = true := splitVerified (by decide) lsLowLLRRLL_checked lsLowLLRRLR_checked

private def lsLowLLRRRBox : Nat → I := put lsLowLLRRBox 2 (I.right ⟨50,87,100⟩)
private def lsLowLLRRRLBox : Nat → I := put lsLowLLRRRBox 4 (I.left ⟨139,278,1000⟩)
private def lsLowLLRRRLProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem lsLowLLRRRL_checked : verify (lsLowRows.map Row.polynomial) lsLowLLRRRLBox lsLowLLRRRLProof = true := by decide +kernel

private def lsLowLLRRRRBox : Nat → I := put lsLowLLRRRBox 4 (I.right ⟨139,278,1000⟩)
private def lsLowLLRRRRLBox : Nat → I := put lsLowLLRRRRBox 1 (I.left ⟨28,50,300⟩)
private def lsLowLLRRRRLProof : Tree :=
  (.cut 4 ⟨417,556,2000⟩ 
  (.cut 2 ⟨137,174,200⟩ 
  (.cut 4 ⟨834,973,4000⟩ (.leaf [(0,1)]) 
  (.cut 3 ⟨35,278,500⟩ (.leaf [(3,1)]) (.leaf [(4,1)]))) (.leaf [(0,1)])) (.leaf [(3,37), (4,50)]))
set_option maxHeartbeats 0 in
private theorem lsLowLLRRRRL_checked : verify (lsLowRows.map Row.polynomial) lsLowLLRRRRLBox lsLowLLRRRRLProof = true := by decide +kernel

private def lsLowLLRRRRRBox : Nat → I := put lsLowLLRRRRBox 1 (I.right ⟨28,50,300⟩)
private def lsLowLLRRRRRLBox : Nat → I := put lsLowLLRRRRRBox 4 (I.left ⟨417,556,2000⟩)
private def lsLowLLRRRRRLProof : Tree :=
  (.cut 2 ⟨137,174,200⟩ 
  (.cut 2 ⟨274,311,400⟩ 
  (.cut 1 ⟨78,100,600⟩ 
  (.cut 3 ⟨35,278,500⟩ (.leaf [(0,73), (1,50), (3,77)]) (.leaf [(0,23), (1,24), (3,6), (4,25)])) (.leaf [(0,100), (1,100), (3,8), (4,63)])) (.leaf [(0,1)])) (.leaf [(0,1)]))
set_option maxHeartbeats 0 in
private theorem lsLowLLRRRRRL_checked : verify (lsLowRows.map Row.polynomial) lsLowLLRRRRRLBox lsLowLLRRRRRLProof = true := by decide +kernel

private def lsLowLLRRRRRRBox : Nat → I := put lsLowLLRRRRRBox 4 (I.right ⟨417,556,2000⟩)
private def lsLowLLRRRRRRProof : Tree :=
  (.cut 1 ⟨78,100,600⟩ 
  (.cut 2 ⟨137,174,200⟩ 
  (.cut 2 ⟨274,311,400⟩ 
  (.cut 1 ⟨156,178,1200⟩ 
  (.cut 2 ⟨548,585,800⟩ 
  (.cut 3 ⟨35,278,500⟩ (.leaf [(3,1)]) (.leaf [(4,1)])) 
  (.cut 3 ⟨35,278,500⟩ (.leaf [(3,1)]) (.leaf [(4,1)]))) 
  (.cut 2 ⟨548,585,800⟩ (.leaf [(0,126), (1,500), (3,53), (4,308)]) (.leaf [(0,100), (1,100), (3,30), (4,89)]))) (.leaf [(0,100), (3,17), (4,26)])) (.leaf [(0,1)])) (.leaf [(0,50), (1,50), (3,12), (4,41)]))
set_option maxHeartbeats 0 in
private theorem lsLowLLRRRRRR_checked : verify (lsLowRows.map Row.polynomial) lsLowLLRRRRRRBox lsLowLLRRRRRRProof = true := by decide +kernel

private def lsLowLLRRRRRProof := Tree.cut 4 ⟨417,556,2000⟩ lsLowLLRRRRRLProof lsLowLLRRRRRRProof
private theorem lsLowLLRRRRR_checked : verify (lsLowRows.map Row.polynomial) lsLowLLRRRRRBox lsLowLLRRRRRProof = true := splitVerified (by decide) lsLowLLRRRRRL_checked lsLowLLRRRRRR_checked

private def lsLowLLRRRRProof := Tree.cut 1 ⟨28,50,300⟩ lsLowLLRRRRLProof lsLowLLRRRRRProof
private theorem lsLowLLRRRR_checked : verify (lsLowRows.map Row.polynomial) lsLowLLRRRRBox lsLowLLRRRRProof = true := splitVerified (by decide) lsLowLLRRRRL_checked lsLowLLRRRRR_checked

private def lsLowLLRRRProof := Tree.cut 4 ⟨139,278,1000⟩ lsLowLLRRRLProof lsLowLLRRRRProof
private theorem lsLowLLRRR_checked : verify (lsLowRows.map Row.polynomial) lsLowLLRRRBox lsLowLLRRRProof = true := splitVerified (by decide) lsLowLLRRRL_checked lsLowLLRRRR_checked

private def lsLowLLRRProof := Tree.cut 2 ⟨50,87,100⟩ lsLowLLRRLProof lsLowLLRRRProof
private theorem lsLowLLRR_checked : verify (lsLowRows.map Row.polynomial) lsLowLLRRBox lsLowLLRRProof = true := splitVerified (by decide) lsLowLLRRL_checked lsLowLLRRR_checked

private def lsLowLLRProof := Tree.cut 1 ⟨3,25,150⟩ lsLowLLRLProof lsLowLLRRProof
private theorem lsLowLLR_checked : verify (lsLowRows.map Row.polynomial) lsLowLLRBox lsLowLLRProof = true := splitVerified (by decide) lsLowLLRL_checked lsLowLLRR_checked

private def lsLowLLProof := Tree.cut 4 ⟨0,139,500⟩ lsLowLLLProof lsLowLLRProof
private theorem lsLowLL_checked : verify (lsLowRows.map Row.polynomial) lsLowLLBox lsLowLLProof = true := splitVerified (by decide) lsLowLLL_checked lsLowLLR_checked

private def lsLowLRBox : Nat → I := put lsLowLBox 4 (I.right ⟨0,139,250⟩)
private def lsLowLRProof : Tree :=(.leaf [(3,17), (4,50)])
set_option maxHeartbeats 0 in
private theorem lsLowLR_checked : verify (lsLowRows.map Row.polynomial) lsLowLRBox lsLowLRProof = true := by decide +kernel

private def lsLowLProof := Tree.cut 4 ⟨0,139,250⟩ lsLowLLProof lsLowLRProof
private theorem lsLowL_checked : verify (lsLowRows.map Row.polynomial) lsLowLBox lsLowLProof = true := splitVerified (by decide) lsLowLL_checked lsLowLR_checked

private def lsLowRBox : Nat → I := put leafThreeBox 4 (I.right ⟨0,139,125⟩)
private def lsLowRProof : Tree :=(.leaf [(4,1)])
set_option maxHeartbeats 0 in
private theorem lsLowR_checked : verify (lsLowRows.map Row.polynomial) lsLowRBox lsLowRProof = true := by decide +kernel

private def lsLowProof := Tree.cut 4 ⟨0,139,125⟩ lsLowLProof lsLowRProof
private theorem lsLow_checked : verify (lsLowRows.map Row.polynomial) leafThreeBox lsLowProof = true := splitVerified (by decide) lsLowL_checked lsLowR_checked

def lsRRows : List Row := [.K, .sep, .V, .rposK, .rposC, .rposStar]
private def lsRProof : Tree :=
  (.cut 4 ⟨0,139,125⟩ 
  (.cut 4 ⟨0,139,250⟩ 
  (.cut 4 ⟨0,139,500⟩ (.leaf [(0,1)]) 
  (.cut 1 ⟨3,25,150⟩ 
  (.cut 4 ⟨139,278,1000⟩ (.leaf [(2,83), (3,8), (5,100)]) (.leaf [(1,2), (2,93), (3,11), (4,200)])) (.leaf [(2,100), (3,5), (5,81)]))) (.leaf [(1,4), (2,33), (3,4), (4,200)])) (.leaf [(4,1)]))
set_option maxHeartbeats 0 in
private theorem lsR_checked : verify (lsRRows.map Row.polynomial) leafThreeBox lsRProof = true := by decide +kernel

def wingsMissBox : Nat → I
  | 0 => ⟨9, 11, 250⟩
  | 1 => ⟨69, 500, 3000⟩
  | 2 => ⟨25, 47, 50⟩
  | 3 => ⟨15, 272, 500⟩
  | 4 => ⟨9, 136, 125⟩
  | 5 => ⟨7, 100, 100⟩
  | 6 => ⟨0, 1, 1000⟩
  | _ => ⟨0,0,1⟩

def wingsMissRows : List Row := [.K, .sep, .P_e, .Quad, .vpair, .Gamma, .GM, .pairTwo, .noCheap]
private def wingsMissLBox : Nat → I := put wingsMissBox 2 (I.left ⟨25,47,50⟩)
private def wingsMissLProof : Tree :=
  (.cut 1 ⟨69,500,3000⟩ 
  (.cut 4 ⟨9,136,125⟩ (.leaf [(0,36), (1,2), (3,117), (7,1000), (8,5)]) (.leaf [(3,1)])) 
  (.cut 4 ⟨9,136,125⟩ 
  (.cut 4 ⟨18,145,250⟩ 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 4 ⟨36,163,500⟩ (.leaf [(4,1)]) 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 3 ⟨30,287,1000⟩ 
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 4 ⟨199,326,1000⟩ (.leaf [(1,6), (3,57), (4,106), (7,1000), (8,2)]) (.leaf [(1,4), (3,100), (4,35), (8,3)])) (.leaf [(4,1)])) 
  (.cut 1 ⟨569,1000,6000⟩ (.leaf [(3,77), (4,47), (7,1000), (8,4)]) (.leaf [(4,1)]))) (.leaf [(8,1)]))) (.leaf [(0,22), (2,12), (4,15), (6,100), (8,3)])) (.leaf [(1,44), (2,200), (4,59), (8,48)])) (.leaf [(3,1)])))
set_option maxHeartbeats 0 in
private theorem wingsMissL_checked : verify (wingsMissRows.map Row.polynomial) wingsMissLBox wingsMissLProof = true := by decide +kernel

private def wingsMissRBox : Nat → I := put wingsMissBox 2 (I.right ⟨25,47,50⟩)
private def wingsMissRProof : Tree :=
  (.cut 4 ⟨9,136,125⟩ 
  (.cut 4 ⟨18,145,250⟩ 
  (.cut 1 ⟨69,500,3000⟩ (.leaf [(0,2360), (1,30), (3,1790), (7,10000), (8,53)]) 
  (.cut 4 ⟨36,163,500⟩ (.leaf [(0,1)]) 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 3 ⟨30,287,1000⟩ 
  (.cut 4 ⟨199,326,1000⟩ (.leaf [(0,222), (1,9), (3,211), (4,117), (7,500), (8,7)]) (.leaf [(0,1), (1,1), (3,25), (4,2), (8,1)])) (.leaf [(0,115), (3,166), (7,500), (8,9)])) (.leaf [(3,49), (4,100), (5,16)])) (.leaf [(8,1)])) (.leaf [(0,100), (2,28), (8,7)])))) (.leaf [(1,42), (2,200), (3,84), (8,49)])) (.leaf [(3,1)]))
set_option maxHeartbeats 0 in
private theorem wingsMissR_checked : verify (wingsMissRows.map Row.polynomial) wingsMissRBox wingsMissRProof = true := by decide +kernel

private def wingsMissProof := Tree.cut 2 ⟨25,47,50⟩ wingsMissLProof wingsMissRProof
private theorem wingsMiss_checked : verify (wingsMissRows.map Row.polynomial) wingsMissBox wingsMissProof = true := splitVerified (by decide) wingsMissL_checked wingsMissR_checked

def wingsShortBox : Nat → I
  | 0 => ⟨37, 44, 1000⟩
  | 1 => ⟨69, 500, 3000⟩
  | 2 => ⟨25, 47, 50⟩
  | 3 => ⟨15, 272, 500⟩
  | 4 => ⟨9, 136, 125⟩
  | 5 => ⟨7, 100, 100⟩
  | 6 => ⟨0, 1, 1000⟩
  | _ => ⟨0,0,1⟩

def wingsShortRows : List Row := [.K, .sep, .U_Y, .Quad, .bbase, .spread, .vpair, .Gamma, .chord, .GM, .pairTwo]
private def wingsShortLBox : Nat → I := put wingsShortBox 1 (I.left ⟨69,500,3000⟩)
private def wingsShortLLBox : Nat → I := put wingsShortLBox 2 (I.left ⟨25,47,50⟩)
private def wingsShortLLProof : Tree :=
  (.cut 4 ⟨9,136,125⟩ 
  (.cut 4 ⟨18,145,250⟩ (.leaf [(3,1), (4,1), (10,100)]) (.leaf [(1,14), (3,945), (4,568), (10,10000)])) (.leaf [(3,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortLLBox wingsShortLLProof = true := by decide +kernel

private def wingsShortLRBox : Nat → I := put wingsShortLBox 2 (I.right ⟨25,47,50⟩)
private def wingsShortLRLBox : Nat → I := put wingsShortLRBox 4 (I.left ⟨9,136,125⟩)
private def wingsShortLRLLBox : Nat → I := put wingsShortLRLBox 4 (I.left ⟨18,145,250⟩)
private def wingsShortLRLLLBox : Nat → I := put wingsShortLRLLBox 3 (I.left ⟨15,272,500⟩)
private def wingsShortLRLLLProof : Tree :=
  (.cut 2 ⟨72,94,100⟩ 
  (.cut 2 ⟨144,166,200⟩ 
  (.cut 4 ⟨36,163,500⟩ (.leaf [(0,1)]) 
  (.cut 3 ⟨30,287,1000⟩ 
  (.cut 4 ⟨199,326,1000⟩ (.leaf [(0,1)]) 
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(1,1), (3,5), (10,250)]) (.leaf [(3,1)])) 
  (.cut 4 ⟨525,652,2000⟩ (.leaf [(0,13), (10,25)]) 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))) 
  (.cut 4 ⟨199,326,1000⟩ (.leaf [(0,1)]) 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(0,6), (3,9), (10,50)]) (.leaf [(3,1)]))))) (.leaf [(0,1)])) (.leaf [(0,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortLRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortLRLLLBox wingsShortLRLLLProof = true := by decide +kernel

private def wingsShortLRLLRBox : Nat → I := put wingsShortLRLLBox 3 (I.right ⟨15,272,500⟩)
private def wingsShortLRLLRProof : Tree :=
  (.cut 4 ⟨36,163,500⟩ (.leaf [(0,1)]) 
  (.cut 2 ⟨72,94,100⟩ 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(0,10), (3,13), (4,3), (10,100)]) (.leaf [(4,1)])) (.leaf [(0,1)])))
set_option maxHeartbeats 0 in
private theorem wingsShortLRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortLRLLRBox wingsShortLRLLRProof = true := by decide +kernel

private def wingsShortLRLLProof := Tree.cut 3 ⟨15,272,500⟩ wingsShortLRLLLProof wingsShortLRLLRProof
private theorem wingsShortLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortLRLLBox wingsShortLRLLProof = true := splitVerified (by decide) wingsShortLRLLL_checked wingsShortLRLLR_checked

private def wingsShortLRLRBox : Nat → I := put wingsShortLRLBox 4 (I.right ⟨18,145,250⟩)
private def wingsShortLRLRProof : Tree :=
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) (.leaf [(3,5), (4,4)]))
set_option maxHeartbeats 0 in
private theorem wingsShortLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortLRLRBox wingsShortLRLRProof = true := by decide +kernel

private def wingsShortLRLProof := Tree.cut 4 ⟨18,145,250⟩ wingsShortLRLLProof wingsShortLRLRProof
private theorem wingsShortLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortLRLBox wingsShortLRLProof = true := splitVerified (by decide) wingsShortLRLL_checked wingsShortLRLR_checked

private def wingsShortLRRBox : Nat → I := put wingsShortLRBox 4 (I.right ⟨9,136,125⟩)
private def wingsShortLRRProof : Tree :=(.leaf [(3,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortLRRBox wingsShortLRRProof = true := by decide +kernel

private def wingsShortLRProof := Tree.cut 4 ⟨9,136,125⟩ wingsShortLRLProof wingsShortLRRProof
private theorem wingsShortLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortLRBox wingsShortLRProof = true := splitVerified (by decide) wingsShortLRL_checked wingsShortLRR_checked

private def wingsShortLProof := Tree.cut 2 ⟨25,47,50⟩ wingsShortLLProof wingsShortLRProof
private theorem wingsShortL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortLBox wingsShortLProof = true := splitVerified (by decide) wingsShortLL_checked wingsShortLR_checked

private def wingsShortRBox : Nat → I := put wingsShortBox 1 (I.right ⟨69,500,3000⟩)
private def wingsShortRLBox : Nat → I := put wingsShortRBox 4 (I.left ⟨9,136,125⟩)
private def wingsShortRLLBox : Nat → I := put wingsShortRLBox 4 (I.left ⟨18,145,250⟩)
private def wingsShortRLLLBox : Nat → I := put wingsShortRLLBox 2 (I.left ⟨25,47,50⟩)
private def wingsShortRLLLLBox : Nat → I := put wingsShortRLLLBox 3 (I.left ⟨15,272,500⟩)
private def wingsShortRLLLLLBox : Nat → I := put wingsShortRLLLLBox 1 (I.left ⟨569,1000,6000⟩)
private def wingsShortRLLLLLLBox : Nat → I := put wingsShortRLLLLLBox 1 (I.left ⟨1138,1569,12000⟩)
private def wingsShortRLLLLLLLBox : Nat → I := put wingsShortRLLLLLLBox 3 (I.left ⟨30,287,1000⟩)
private def wingsShortRLLLLLLLLBox : Nat → I := put wingsShortRLLLLLLLBox 4 (I.left ⟨36,163,500⟩)
private def wingsShortRLLLLLLLLProof : Tree :=(.leaf [(6,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLLLLBox wingsShortRLLLLLLLLProof = true := by decide +kernel

private def wingsShortRLLLLLLLRBox : Nat → I := put wingsShortRLLLLLLLBox 4 (I.right ⟨36,163,500⟩)
private def wingsShortRLLLLLLLRLBox : Nat → I := put wingsShortRLLLLLLLRBox 4 (I.left ⟨199,326,1000⟩)
private def wingsShortRLLLLLLLRLProof : Tree :=(.leaf [(10,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLLLRLBox wingsShortRLLLLLLLRLProof = true := by decide +kernel

private def wingsShortRLLLLLLLRRBox : Nat → I := put wingsShortRLLLLLLLRBox 4 (I.right ⟨199,326,1000⟩)
private def wingsShortRLLLLLLLRRLBox : Nat → I := put wingsShortRLLLLLLLRRBox 4 (I.left ⟨525,652,2000⟩)
private def wingsShortRLLLLLLLRRLProof : Tree :=
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 3 ⟨1011,1268,8000⟩ (.leaf [(1,2), (6,5), (10,100)]) 
  (.cut 4 ⟨1050,1177,4000⟩ (.leaf [(10,1)]) 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 4 ⟨2227,2354,8000⟩ (.leaf [(10,1)]) 
  (.cut 4 ⟨4581,4708,16000⟩ 
  (.cut 2 ⟨122,144,200⟩ (.leaf [(10,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))))))) (.leaf [(3,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLLLRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLLLRRLBox wingsShortRLLLLLLLRRLProof = true := by decide +kernel

private def wingsShortRLLLLLLLRRRBox : Nat → I := put wingsShortRLLLLLLLRRBox 4 (I.right ⟨525,652,2000⟩)
private def wingsShortRLLLLLLLRRRProof : Tree :=
  (.cut 5 ⟨7,100,100⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLLLRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLLLRRRBox wingsShortRLLLLLLLRRRProof = true := by decide +kernel

private def wingsShortRLLLLLLLRRProof := Tree.cut 4 ⟨525,652,2000⟩ wingsShortRLLLLLLLRRLProof wingsShortRLLLLLLLRRRProof
private theorem wingsShortRLLLLLLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLLLRRBox wingsShortRLLLLLLLRRProof = true := splitVerified (by decide) wingsShortRLLLLLLLRRL_checked wingsShortRLLLLLLLRRR_checked

private def wingsShortRLLLLLLLRProof := Tree.cut 4 ⟨199,326,1000⟩ wingsShortRLLLLLLLRLProof wingsShortRLLLLLLLRRProof
private theorem wingsShortRLLLLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLLLRBox wingsShortRLLLLLLLRProof = true := splitVerified (by decide) wingsShortRLLLLLLLRL_checked wingsShortRLLLLLLLRR_checked

private def wingsShortRLLLLLLLProof := Tree.cut 4 ⟨36,163,500⟩ wingsShortRLLLLLLLLProof wingsShortRLLLLLLLRProof
private theorem wingsShortRLLLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLLLBox wingsShortRLLLLLLLProof = true := splitVerified (by decide) wingsShortRLLLLLLLL_checked wingsShortRLLLLLLLR_checked

private def wingsShortRLLLLLLRBox : Nat → I := put wingsShortRLLLLLLBox 3 (I.right ⟨30,287,1000⟩)
private def wingsShortRLLLLLLRProof : Tree :=
  (.cut 3 ⟨317,574,2000⟩ 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 4 ⟨36,163,500⟩ (.leaf [(10,1)]) 
  (.cut 4 ⟨199,326,1000⟩ (.leaf [(10,1)]) 
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 4 ⟨1050,1177,4000⟩ (.leaf [(10,1)]) (.leaf [(3,137), (10,2500)]))) (.leaf [(3,1)])))) (.leaf [(3,7), (4,1), (6,8), (10,100)])) 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 4 ⟨36,163,500⟩ (.leaf [(10,1)]) (.leaf [(3,9), (10,200)])) (.leaf [(0,6), (4,13), (10,100)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLLRBox wingsShortRLLLLLLRProof = true := by decide +kernel

private def wingsShortRLLLLLLProof := Tree.cut 3 ⟨30,287,1000⟩ wingsShortRLLLLLLLProof wingsShortRLLLLLLRProof
private theorem wingsShortRLLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLLBox wingsShortRLLLLLLProof = true := splitVerified (by decide) wingsShortRLLLLLLL_checked wingsShortRLLLLLLR_checked

private def wingsShortRLLLLLRBox : Nat → I := put wingsShortRLLLLLBox 1 (I.right ⟨1138,1569,12000⟩)
private def wingsShortRLLLLLRLBox : Nat → I := put wingsShortRLLLLLRBox 3 (I.left ⟨30,287,1000⟩)
private def wingsShortRLLLLLRLLBox : Nat → I := put wingsShortRLLLLLRLBox 4 (I.left ⟨36,163,500⟩)
private def wingsShortRLLLLLRLLProof : Tree :=(.leaf [(6,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRLLBox wingsShortRLLLLLRLLProof = true := by decide +kernel

private def wingsShortRLLLLLRLRBox : Nat → I := put wingsShortRLLLLLRLBox 4 (I.right ⟨36,163,500⟩)
private def wingsShortRLLLLLRLRLBox : Nat → I := put wingsShortRLLLLLRLRBox 4 (I.left ⟨199,326,1000⟩)
private def wingsShortRLLLLLRLRLProof : Tree :=(.leaf [(6,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRLRLBox wingsShortRLLLLLRLRLProof = true := by decide +kernel

private def wingsShortRLLLLLRLRRBox : Nat → I := put wingsShortRLLLLLRLRBox 4 (I.right ⟨199,326,1000⟩)
private def wingsShortRLLLLLRLRRLBox : Nat → I := put wingsShortRLLLLLRLRRBox 4 (I.left ⟨525,652,2000⟩)
private def wingsShortRLLLLLRLRRLProof : Tree :=
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 4 ⟨1050,1177,4000⟩ (.leaf [(6,1)]) 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 4 ⟨2227,2354,8000⟩ (.leaf [(6,1)]) 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,20), (6,3)]))))))) (.leaf [(3,1), (6,4)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRLRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRLRRLBox wingsShortRLLLLLRLRRLProof = true := by decide +kernel

private def wingsShortRLLLLLRLRRRBox : Nat → I := put wingsShortRLLLLLRLRRBox 4 (I.right ⟨525,652,2000⟩)
private def wingsShortRLLLLLRLRRRProof : Tree :=
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 4 ⟨1177,1304,4000⟩ 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(3,100), (6,21)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) (.leaf [(6,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRLRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRLRRRBox wingsShortRLLLLLRLRRRProof = true := by decide +kernel

private def wingsShortRLLLLLRLRRProof := Tree.cut 4 ⟨525,652,2000⟩ wingsShortRLLLLLRLRRLProof wingsShortRLLLLLRLRRRProof
private theorem wingsShortRLLLLLRLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRLRRBox wingsShortRLLLLLRLRRProof = true := splitVerified (by decide) wingsShortRLLLLLRLRRL_checked wingsShortRLLLLLRLRRR_checked

private def wingsShortRLLLLLRLRProof := Tree.cut 4 ⟨199,326,1000⟩ wingsShortRLLLLLRLRLProof wingsShortRLLLLLRLRRProof
private theorem wingsShortRLLLLLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRLRBox wingsShortRLLLLLRLRProof = true := splitVerified (by decide) wingsShortRLLLLLRLRL_checked wingsShortRLLLLLRLRR_checked

private def wingsShortRLLLLLRLProof := Tree.cut 4 ⟨36,163,500⟩ wingsShortRLLLLLRLLProof wingsShortRLLLLLRLRProof
private theorem wingsShortRLLLLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRLBox wingsShortRLLLLLRLProof = true := splitVerified (by decide) wingsShortRLLLLLRLL_checked wingsShortRLLLLLRLR_checked

private def wingsShortRLLLLLRRBox : Nat → I := put wingsShortRLLLLLRBox 3 (I.right ⟨30,287,1000⟩)
private def wingsShortRLLLLLRRLBox : Nat → I := put wingsShortRLLLLLRRBox 5 (I.left ⟨7,100,100⟩)
private def wingsShortRLLLLLRRLLBox : Nat → I := put wingsShortRLLLLLRRLBox 4 (I.left ⟨36,163,500⟩)
private def wingsShortRLLLLLRRLLProof : Tree :=(.leaf [(6,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLLBox wingsShortRLLLLLRRLLProof = true := by decide +kernel

private def wingsShortRLLLLLRRLRBox : Nat → I := put wingsShortRLLLLLRRLBox 4 (I.right ⟨36,163,500⟩)
private def wingsShortRLLLLLRRLRLBox : Nat → I := put wingsShortRLLLLLRRLRBox 4 (I.left ⟨199,326,1000⟩)
private def wingsShortRLLLLLRRLRLProof : Tree :=(.leaf [(6,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRRLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRLBox wingsShortRLLLLLRRLRLProof = true := by decide +kernel

private def wingsShortRLLLLLRRLRRBox : Nat → I := put wingsShortRLLLLLRRLRBox 4 (I.right ⟨199,326,1000⟩)
private def wingsShortRLLLLLRRLRRLBox : Nat → I := put wingsShortRLLLLLRRLRRBox 4 (I.left ⟨525,652,2000⟩)
private def wingsShortRLLLLLRRLRRLLBox : Nat → I := put wingsShortRLLLLLRRLRRLBox 1 (I.left ⟨2707,3138,24000⟩)
private def wingsShortRLLLLLRRLRRLLLBox : Nat → I := put wingsShortRLLLLLRRLRRLLBox 3 (I.left ⟨317,574,2000⟩)
private def wingsShortRLLLLLRRLRRLLLLBox : Nat → I := put wingsShortRLLLLLRRLRRLLLBox 1 (I.left ⟨5414,5845,48000⟩)
private def wingsShortRLLLLLRRLRRLLLLLBox : Nat → I := put wingsShortRLLLLLRRLRRLLLLBox 3 (I.left ⟨634,891,4000⟩)
private def wingsShortRLLLLLRRLRRLLLLLProof : Tree :=
  (.cut 4 ⟨1050,1177,4000⟩ (.leaf [(6,1)]) 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 1 ⟨10828,11259,96000⟩ 
  (.cut 3 ⟨1268,1525,8000⟩ 
  (.cut 4 ⟨2227,2354,8000⟩ (.leaf [(6,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 4 ⟨2227,2354,8000⟩ (.leaf [(6,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))) (.leaf [(6,1)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRRLRRLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLLLLLBox wingsShortRLLLLLRRLRRLLLLLProof = true := by decide +kernel

private def wingsShortRLLLLLRRLRRLLLLRBox : Nat → I := put wingsShortRLLLLLRRLRRLLLLBox 3 (I.right ⟨634,891,4000⟩)
private def wingsShortRLLLLLRRLRRLLLLRProof : Tree :=
  (.cut 1 ⟨10828,11259,96000⟩ 
  (.cut 3 ⟨1525,1782,8000⟩ 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 4 ⟨1050,1177,4000⟩ (.leaf [(6,1)]) 
  (.cut 4 ⟨2227,2354,8000⟩ (.leaf [(6,1)]) 
  (.cut 1 ⟨21656,22087,192000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) (.leaf [(3,29), (6,50)]))))) 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 4 ⟨1050,1177,4000⟩ (.leaf [(6,1)]) 
  (.cut 1 ⟨21656,22087,192000⟩ (.leaf [(3,43), (6,29), (10,500)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))))) (.leaf [(6,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRRLRRLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLLLLRBox wingsShortRLLLLLRRLRRLLLLRProof = true := by decide +kernel

private def wingsShortRLLLLLRRLRRLLLLProof := Tree.cut 3 ⟨634,891,4000⟩ wingsShortRLLLLLRRLRRLLLLLProof wingsShortRLLLLLRRLRRLLLLRProof
private theorem wingsShortRLLLLLRRLRRLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLLLLBox wingsShortRLLLLLRRLRRLLLLProof = true := splitVerified (by decide) wingsShortRLLLLLRRLRRLLLLL_checked wingsShortRLLLLLRRLRRLLLLR_checked

private def wingsShortRLLLLLRRLRRLLLRBox : Nat → I := put wingsShortRLLLLLRRLRRLLLBox 1 (I.right ⟨5414,5845,48000⟩)
private def wingsShortRLLLLLRRLRRLLLRProof : Tree :=(.leaf [(6,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRRLRRLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLLLRBox wingsShortRLLLLLRRLRRLLLRProof = true := by decide +kernel

private def wingsShortRLLLLLRRLRRLLLProof := Tree.cut 1 ⟨5414,5845,48000⟩ wingsShortRLLLLLRRLRRLLLLProof wingsShortRLLLLLRRLRRLLLRProof
private theorem wingsShortRLLLLLRRLRRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLLLBox wingsShortRLLLLLRRLRRLLLProof = true := splitVerified (by decide) wingsShortRLLLLLRRLRRLLLL_checked wingsShortRLLLLLRRLRRLLLR_checked

private def wingsShortRLLLLLRRLRRLLRBox : Nat → I := put wingsShortRLLLLLRRLRRLLBox 3 (I.right ⟨317,574,2000⟩)
private def wingsShortRLLLLLRRLRRLLRLBox : Nat → I := put wingsShortRLLLLLRRLRRLLRBox 3 (I.left ⟨891,1148,4000⟩)
private def wingsShortRLLLLLRRLRRLLRLProof : Tree :=
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 3 ⟨1782,2039,8000⟩ 
  (.cut 1 ⟨10828,11259,96000⟩ 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 4 ⟨1050,1177,4000⟩ (.leaf [(10,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))) (.leaf [(6,1)])) 
  (.cut 1 ⟨10828,11259,96000⟩ 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,18), (6,25)]))) 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,67), (6,100)]))))) (.leaf [(6,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRRLRRLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLLRLBox wingsShortRLLLLLRRLRRLLRLProof = true := by decide +kernel

private def wingsShortRLLLLLRRLRRLLRRBox : Nat → I := put wingsShortRLLLLLRRLRRLLRBox 3 (I.right ⟨891,1148,4000⟩)
private def wingsShortRLLLLLRRLRRLLRRLBox : Nat → I := put wingsShortRLLLLLRRLRRLLRRBox 1 (I.left ⟨5414,5845,48000⟩)
private def wingsShortRLLLLLRRLRRLLRRLLBox : Nat → I := put wingsShortRLLLLLRRLRRLLRRLBox 3 (I.left ⟨2039,2296,8000⟩)
private def wingsShortRLLLLLRRLRRLLRRLLProof : Tree :=
  (.cut 1 ⟨10828,11259,96000⟩ 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,3), (10,100)]))) 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,67), (6,100)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRRLRRLLRRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLLRRLLBox wingsShortRLLLLLRRLRRLLRRLLProof = true := by decide +kernel

private def wingsShortRLLLLLRRLRRLLRRLRBox : Nat → I := put wingsShortRLLLLLRRLRRLLRRLBox 3 (I.right ⟨2039,2296,8000⟩)
private def wingsShortRLLLLLRRLRRLLRRLRProof : Tree :=
  (.cut 1 ⟨10828,11259,96000⟩ 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,3), (10,100)]))) 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 3 ⟨4335,4592,16000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,13), (6,20)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,13), (6,20)])))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRRLRRLLRRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLLRRLRBox wingsShortRLLLLLRRLRRLLRRLRProof = true := by decide +kernel

private def wingsShortRLLLLLRRLRRLLRRLProof := Tree.cut 3 ⟨2039,2296,8000⟩ wingsShortRLLLLLRRLRRLLRRLLProof wingsShortRLLLLLRRLRRLLRRLRProof
private theorem wingsShortRLLLLLRRLRRLLRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLLRRLBox wingsShortRLLLLLRRLRRLLRRLProof = true := splitVerified (by decide) wingsShortRLLLLLRRLRRLLRRLL_checked wingsShortRLLLLLRRLRRLLRRLR_checked

private def wingsShortRLLLLLRRLRRLLRRRBox : Nat → I := put wingsShortRLLLLLRRLRRLLRRBox 1 (I.right ⟨5414,5845,48000⟩)
private def wingsShortRLLLLLRRLRRLLRRRProof : Tree :=(.leaf [(6,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRRLRRLLRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLLRRRBox wingsShortRLLLLLRRLRRLLRRRProof = true := by decide +kernel

private def wingsShortRLLLLLRRLRRLLRRProof := Tree.cut 1 ⟨5414,5845,48000⟩ wingsShortRLLLLLRRLRRLLRRLProof wingsShortRLLLLLRRLRRLLRRRProof
private theorem wingsShortRLLLLLRRLRRLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLLRRBox wingsShortRLLLLLRRLRRLLRRProof = true := splitVerified (by decide) wingsShortRLLLLLRRLRRLLRRL_checked wingsShortRLLLLLRRLRRLLRRR_checked

private def wingsShortRLLLLLRRLRRLLRProof := Tree.cut 3 ⟨891,1148,4000⟩ wingsShortRLLLLLRRLRRLLRLProof wingsShortRLLLLLRRLRRLLRRProof
private theorem wingsShortRLLLLLRRLRRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLLRBox wingsShortRLLLLLRRLRRLLRProof = true := splitVerified (by decide) wingsShortRLLLLLRRLRRLLRL_checked wingsShortRLLLLLRRLRRLLRR_checked

private def wingsShortRLLLLLRRLRRLLProof := Tree.cut 3 ⟨317,574,2000⟩ wingsShortRLLLLLRRLRRLLLProof wingsShortRLLLLLRRLRRLLRProof
private theorem wingsShortRLLLLLRRLRRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLLBox wingsShortRLLLLLRRLRRLLProof = true := splitVerified (by decide) wingsShortRLLLLLRRLRRLLL_checked wingsShortRLLLLLRRLRRLLR_checked

private def wingsShortRLLLLLRRLRRLRBox : Nat → I := put wingsShortRLLLLLRRLRRLBox 1 (I.right ⟨2707,3138,24000⟩)
private def wingsShortRLLLLLRRLRRLRProof : Tree :=(.leaf [(6,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRRLRRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLRBox wingsShortRLLLLLRRLRRLRProof = true := by decide +kernel

private def wingsShortRLLLLLRRLRRLProof := Tree.cut 1 ⟨2707,3138,24000⟩ wingsShortRLLLLLRRLRRLLProof wingsShortRLLLLLRRLRRLRProof
private theorem wingsShortRLLLLLRRLRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRLBox wingsShortRLLLLLRRLRRLProof = true := splitVerified (by decide) wingsShortRLLLLLRRLRRLL_checked wingsShortRLLLLLRRLRRLR_checked

private def wingsShortRLLLLLRRLRRRBox : Nat → I := put wingsShortRLLLLLRRLRRBox 4 (I.right ⟨525,652,2000⟩)
private def wingsShortRLLLLLRRLRRRProof : Tree :=
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) (.leaf [(3,1), (6,2)])) (.leaf [(6,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRRLRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRRBox wingsShortRLLLLLRRLRRRProof = true := by decide +kernel

private def wingsShortRLLLLLRRLRRProof := Tree.cut 4 ⟨525,652,2000⟩ wingsShortRLLLLLRRLRRLProof wingsShortRLLLLLRRLRRRProof
private theorem wingsShortRLLLLLRRLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRRBox wingsShortRLLLLLRRLRRProof = true := splitVerified (by decide) wingsShortRLLLLLRRLRRL_checked wingsShortRLLLLLRRLRRR_checked

private def wingsShortRLLLLLRRLRProof := Tree.cut 4 ⟨199,326,1000⟩ wingsShortRLLLLLRRLRLProof wingsShortRLLLLLRRLRRProof
private theorem wingsShortRLLLLLRRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLRBox wingsShortRLLLLLRRLRProof = true := splitVerified (by decide) wingsShortRLLLLLRRLRL_checked wingsShortRLLLLLRRLRR_checked

private def wingsShortRLLLLLRRLProof := Tree.cut 4 ⟨36,163,500⟩ wingsShortRLLLLLRRLLProof wingsShortRLLLLLRRLRProof
private theorem wingsShortRLLLLLRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRLBox wingsShortRLLLLLRRLProof = true := splitVerified (by decide) wingsShortRLLLLLRRLL_checked wingsShortRLLLLLRRLR_checked

private def wingsShortRLLLLLRRRBox : Nat → I := put wingsShortRLLLLLRRBox 5 (I.right ⟨7,100,100⟩)
private def wingsShortRLLLLLRRRProof : Tree :=(.leaf [(3,25), (4,24), (6,100)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLLRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRRBox wingsShortRLLLLLRRRProof = true := by decide +kernel

private def wingsShortRLLLLLRRProof := Tree.cut 5 ⟨7,100,100⟩ wingsShortRLLLLLRRLProof wingsShortRLLLLLRRRProof
private theorem wingsShortRLLLLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRRBox wingsShortRLLLLLRRProof = true := splitVerified (by decide) wingsShortRLLLLLRRL_checked wingsShortRLLLLLRRR_checked

private def wingsShortRLLLLLRProof := Tree.cut 3 ⟨30,287,1000⟩ wingsShortRLLLLLRLProof wingsShortRLLLLLRRProof
private theorem wingsShortRLLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLRBox wingsShortRLLLLLRProof = true := splitVerified (by decide) wingsShortRLLLLLRL_checked wingsShortRLLLLLRR_checked

private def wingsShortRLLLLLProof := Tree.cut 1 ⟨1138,1569,12000⟩ wingsShortRLLLLLLProof wingsShortRLLLLLRProof
private theorem wingsShortRLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLLBox wingsShortRLLLLLProof = true := splitVerified (by decide) wingsShortRLLLLLL_checked wingsShortRLLLLLR_checked

private def wingsShortRLLLLRBox : Nat → I := put wingsShortRLLLLBox 1 (I.right ⟨569,1000,6000⟩)
private def wingsShortRLLLLRProof : Tree :=(.leaf [(6,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLRBox wingsShortRLLLLRProof = true := by decide +kernel

private def wingsShortRLLLLProof := Tree.cut 1 ⟨569,1000,6000⟩ wingsShortRLLLLLProof wingsShortRLLLLRProof
private theorem wingsShortRLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLLBox wingsShortRLLLLProof = true := splitVerified (by decide) wingsShortRLLLLL_checked wingsShortRLLLLR_checked

private def wingsShortRLLLRBox : Nat → I := put wingsShortRLLLBox 3 (I.right ⟨15,272,500⟩)
private def wingsShortRLLLRLBox : Nat → I := put wingsShortRLLLRBox 4 (I.left ⟨36,163,500⟩)
private def wingsShortRLLLRLLBox : Nat → I := put wingsShortRLLLRLBox 2 (I.left ⟨50,72,100⟩)
private def wingsShortRLLLRLLProof : Tree :=
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 2 ⟨100,122,200⟩ 
  (.cut 3 ⟨287,544,1000⟩ (.leaf [(10,1)]) 
  (.cut 4 ⟨72,199,1000⟩ (.leaf [(0,1)]) 
  (.cut 5 ⟨14,107,200⟩ 
  (.cut 5 ⟨28,121,400⟩ (.leaf [(4,1856), (6,1212), (8,15), (10,10000)]) (.leaf [(0,6), (2,10), (4,108), (6,113), (8,3), (10,1000)])) (.leaf [(0,4), (2,15), (4,48), (6,82), (10,1000)])))) 
  (.cut 4 ⟨72,199,1000⟩ (.leaf [(0,1)]) 
  (.cut 1 ⟨569,1000,6000⟩ (.leaf [(10,1)]) (.leaf [(2,1), (6,5), (10,100)])))) 
  (.cut 4 ⟨72,199,1000⟩ (.leaf [(0,1)]) 
  (.cut 5 ⟨107,200,200⟩ (.leaf [(0,1462), (2,987), (4,4506), (6,7534), (8,267), (10,100000)]) (.leaf [(0,52), (2,15), (5,87), (6,127), (8,9), (9,217), (10,1000)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRLLBox wingsShortRLLLRLLProof = true := by decide +kernel

private def wingsShortRLLLRLRBox : Nat → I := put wingsShortRLLLRLBox 2 (I.right ⟨50,72,100⟩)
private def wingsShortRLLLRLRProof : Tree :=
  (.cut 3 ⟨287,544,1000⟩ (.leaf [(0,8), (6,1), (10,100)]) 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 3 ⟨831,1088,2000⟩ (.leaf [(6,3), (10,100)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,148), (3,31), (4,190), (6,163), (10,1000)]) (.leaf [(0,32), (4,37), (6,21), (10,100)]))) (.leaf [(0,164), (4,100), (6,70), (10,53)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRLRBox wingsShortRLLLRLRProof = true := by decide +kernel

private def wingsShortRLLLRLProof := Tree.cut 2 ⟨50,72,100⟩ wingsShortRLLLRLLProof wingsShortRLLLRLRProof
private theorem wingsShortRLLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRLBox wingsShortRLLLRLProof = true := splitVerified (by decide) wingsShortRLLLRLL_checked wingsShortRLLLRLR_checked

private def wingsShortRLLLRRBox : Nat → I := put wingsShortRLLLRBox 4 (I.right ⟨36,163,500⟩)
private def wingsShortRLLLRRLBox : Nat → I := put wingsShortRLLLRRBox 2 (I.left ⟨50,72,100⟩)
private def wingsShortRLLLRRLProof : Tree :=
  (.cut 3 ⟨287,544,1000⟩ (.leaf [(10,1)]) 
  (.cut 4 ⟨199,326,1000⟩ (.leaf [(3,16), (4,105), (6,65), (10,1000)]) (.leaf [(3,3), (4,10), (6,2), (10,100)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRLBox wingsShortRLLLRRLProof = true := by decide +kernel

private def wingsShortRLLLRRRBox : Nat → I := put wingsShortRLLLRRBox 2 (I.right ⟨50,72,100⟩)
private def wingsShortRLLLRRRLBox : Nat → I := put wingsShortRLLLRRRBox 3 (I.left ⟨287,544,1000⟩)
private def wingsShortRLLLRRRLLBox : Nat → I := put wingsShortRLLLRRRLBox 1 (I.left ⟨569,1000,6000⟩)
private def wingsShortRLLLRRRLLLBox : Nat → I := put wingsShortRLLLRRRLLBox 5 (I.left ⟨7,100,100⟩)
private def wingsShortRLLLRRRLLLLBox : Nat → I := put wingsShortRLLLRRRLLLBox 4 (I.left ⟨199,326,1000⟩)
private def wingsShortRLLLRRRLLLLProof : Tree :=(.leaf [(6,1), (10,25)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLLBox wingsShortRLLLRRRLLLLProof = true := by decide +kernel

private def wingsShortRLLLRRRLLLRBox : Nat → I := put wingsShortRLLLRRRLLLBox 4 (I.right ⟨199,326,1000⟩)
private def wingsShortRLLLRRRLLLRLBox : Nat → I := put wingsShortRLLLRRRLLLRBox 1 (I.left ⟨1138,1569,12000⟩)
private def wingsShortRLLLRRRLLLRLProof : Tree :=(.leaf [(3,401), (4,25), (10,10000)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRLBox wingsShortRLLLRRRLLLRLProof = true := by decide +kernel

private def wingsShortRLLLRRRLLLRRBox : Nat → I := put wingsShortRLLLRRRLLLRBox 1 (I.right ⟨1138,1569,12000⟩)
private def wingsShortRLLLRRRLLLRRLBox : Nat → I := put wingsShortRLLLRRRLLLRRBox 3 (I.left ⟨574,831,2000⟩)
private def wingsShortRLLLRRRLLLRRLLBox : Nat → I := put wingsShortRLLLRRRLLLRRLBox 4 (I.left ⟨525,652,2000⟩)
private def wingsShortRLLLRRRLLLRRLLLBox : Nat → I := put wingsShortRLLLRRRLLLRRLLBox 1 (I.left ⟨2707,3138,24000⟩)
private def wingsShortRLLLRRRLLLRRLLLLBox : Nat → I := put wingsShortRLLLRRRLLLRRLLLBox 3 (I.left ⟨1148,1405,4000⟩)
private def wingsShortRLLLRRRLLLRRLLLLProof : Tree :=
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 3 ⟨2296,2553,8000⟩ 
  (.cut 1 ⟨10828,11259,96000⟩ (.leaf [(3,23), (10,500)]) 
  (.cut 3 ⟨4592,4849,16000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,13), (6,20)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,5), (4,2), (6,10)])))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,2), (4,1), (10,100)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,14), (4,6), (6,25)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLLLRRLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRLLLLBox wingsShortRLLLRRRLLLRRLLLLProof = true := by decide +kernel

private def wingsShortRLLLRRRLLLRRLLLRBox : Nat → I := put wingsShortRLLLRRRLLLRRLLLBox 3 (I.right ⟨1148,1405,4000⟩)
private def wingsShortRLLLRRRLLLRRLLLRLBox : Nat → I := put wingsShortRLLLRRRLLLRRLLLRBox 1 (I.left ⟨5414,5845,48000⟩)
private def wingsShortRLLLRRRLLLRRLLLRLProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,2), (4,1), (10,100)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLLLRRLLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRLLLRLBox wingsShortRLLLRRRLLLRRLLLRLProof = true := by decide +kernel

private def wingsShortRLLLRRRLLLRRLLLRRBox : Nat → I := put wingsShortRLLLRRRLLLRRLLLRBox 1 (I.right ⟨5414,5845,48000⟩)
private def wingsShortRLLLRRRLLLRRLLLRRProof : Tree :=
  (.cut 3 ⟨2553,2810,8000⟩ 
  (.cut 1 ⟨11259,11690,96000⟩ 
  (.cut 3 ⟨5106,5363,16000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,23), (4,10), (6,50)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,9), (4,4), (6,20)]))) (.leaf [(6,1)])) 
  (.cut 1 ⟨11259,11690,96000⟩ 
  (.cut 3 ⟨5363,5620,16000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,11), (4,5), (6,25)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,11), (4,5), (6,25)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,11), (4,5), (6,25)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLLLRRLLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRLLLRRBox wingsShortRLLLRRRLLLRRLLLRRProof = true := by decide +kernel

private def wingsShortRLLLRRRLLLRRLLLRProof := Tree.cut 1 ⟨5414,5845,48000⟩ wingsShortRLLLRRRLLLRRLLLRLProof wingsShortRLLLRRRLLLRRLLLRRProof
private theorem wingsShortRLLLRRRLLLRRLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRLLLRBox wingsShortRLLLRRRLLLRRLLLRProof = true := splitVerified (by decide) wingsShortRLLLRRRLLLRRLLLRL_checked wingsShortRLLLRRRLLLRRLLLRR_checked

private def wingsShortRLLLRRRLLLRRLLLProof := Tree.cut 3 ⟨1148,1405,4000⟩ wingsShortRLLLRRRLLLRRLLLLProof wingsShortRLLLRRRLLLRRLLLRProof
private theorem wingsShortRLLLRRRLLLRRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRLLLBox wingsShortRLLLRRRLLLRRLLLProof = true := splitVerified (by decide) wingsShortRLLLRRRLLLRRLLLL_checked wingsShortRLLLRRRLLLRRLLLR_checked

private def wingsShortRLLLRRRLLLRRLLRBox : Nat → I := put wingsShortRLLLRRRLLLRRLLBox 1 (I.right ⟨2707,3138,24000⟩)
private def wingsShortRLLLRRRLLLRRLLRProof : Tree :=(.leaf [(6,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLLLRRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRLLRBox wingsShortRLLLRRRLLLRRLLRProof = true := by decide +kernel

private def wingsShortRLLLRRRLLLRRLLProof := Tree.cut 1 ⟨2707,3138,24000⟩ wingsShortRLLLRRRLLLRRLLLProof wingsShortRLLLRRRLLLRRLLRProof
private theorem wingsShortRLLLRRRLLLRRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRLLBox wingsShortRLLLRRRLLLRRLLProof = true := splitVerified (by decide) wingsShortRLLLRRRLLLRRLLL_checked wingsShortRLLLRRRLLLRRLLR_checked

private def wingsShortRLLLRRRLLLRRLRBox : Nat → I := put wingsShortRLLLRRRLLLRRLBox 4 (I.right ⟨525,652,2000⟩)
private def wingsShortRLLLRRRLLLRRLRProof : Tree :=
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 3 ⟨1148,1405,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 1 ⟨11259,11690,96000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))) (.leaf [(3,2), (6,5)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLLLRRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRLRBox wingsShortRLLLRRRLLLRRLRProof = true := by decide +kernel

private def wingsShortRLLLRRRLLLRRLProof := Tree.cut 4 ⟨525,652,2000⟩ wingsShortRLLLRRRLLLRRLLProof wingsShortRLLLRRRLLLRRLRProof
private theorem wingsShortRLLLRRRLLLRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRLBox wingsShortRLLLRRRLLLRRLProof = true := splitVerified (by decide) wingsShortRLLLRRRLLLRRLL_checked wingsShortRLLLRRRLLLRRLR_checked

private def wingsShortRLLLRRRLLLRRRBox : Nat → I := put wingsShortRLLLRRRLLLRRBox 3 (I.right ⟨574,831,2000⟩)
private def wingsShortRLLLRRRLLLRRRLBox : Nat → I := put wingsShortRLLLRRRLLLRRRBox 4 (I.left ⟨525,652,2000⟩)
private def wingsShortRLLLRRRLLLRRRLLBox : Nat → I := put wingsShortRLLLRRRLLLRRRLBox 4 (I.left ⟨1050,1177,4000⟩)
private def wingsShortRLLLRRRLLLRRRLLProof : Tree :=
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,4), (4,3), (6,5), (10,100)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,24), (4,15), (6,50)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLLLRRRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRRLLBox wingsShortRLLLRRRLLLRRRLLProof = true := by decide +kernel

private def wingsShortRLLLRRRLLLRRRLRBox : Nat → I := put wingsShortRLLLRRRLLLRRRLBox 4 (I.right ⟨1050,1177,4000⟩)
private def wingsShortRLLLRRRLLLRRRLRLBox : Nat → I := put wingsShortRLLLRRRLLLRRRLRBox 1 (I.left ⟨2707,3138,24000⟩)
private def wingsShortRLLLRRRLLLRRRLRLLBox : Nat → I := put wingsShortRLLLRRRLLLRRRLRLBox 3 (I.left ⟨1405,1662,4000⟩)
private def wingsShortRLLLRRRLLLRRRLRLLProof : Tree :=
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 3 ⟨2810,3067,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,100), (4,31), (6,72)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,25), (4,12)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLLLRRRLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRRLRLLBox wingsShortRLLLRRRLLLRRRLRLLProof = true := by decide +kernel

private def wingsShortRLLLRRRLLLRRRLRLRBox : Nat → I := put wingsShortRLLLRRRLLLRRRLRLBox 3 (I.right ⟨1405,1662,4000⟩)
private def wingsShortRLLLRRRLLLRRRLRLRProof : Tree :=
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 2 ⟨122,144,200⟩ (.leaf [(10,1)]) 
  (.cut 3 ⟨3067,3324,8000⟩ 
  (.cut 4 ⟨2227,2354,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(4,1)])))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,100), (4,43)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLLLRRRLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRRLRLRBox wingsShortRLLLRRRLLLRRRLRLRProof = true := by decide +kernel

private def wingsShortRLLLRRRLLLRRRLRLProof := Tree.cut 3 ⟨1405,1662,4000⟩ wingsShortRLLLRRRLLLRRRLRLLProof wingsShortRLLLRRRLLLRRRLRLRProof
private theorem wingsShortRLLLRRRLLLRRRLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRRLRLBox wingsShortRLLLRRRLLLRRRLRLProof = true := splitVerified (by decide) wingsShortRLLLRRRLLLRRRLRLL_checked wingsShortRLLLRRRLLLRRRLRLR_checked

private def wingsShortRLLLRRRLLLRRRLRRBox : Nat → I := put wingsShortRLLLRRRLLLRRRLRBox 1 (I.right ⟨2707,3138,24000⟩)
private def wingsShortRLLLRRRLLLRRRLRRProof : Tree :=
  (.cut 3 ⟨1405,1662,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,100), (4,51), (6,81)])) 
  (.cut 3 ⟨3067,3324,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,50), (4,34), (6,37)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,50), (4,34), (6,39)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLLLRRRLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRRLRRBox wingsShortRLLLRRRLLLRRRLRRProof = true := by decide +kernel

private def wingsShortRLLLRRRLLLRRRLRProof := Tree.cut 1 ⟨2707,3138,24000⟩ wingsShortRLLLRRRLLLRRRLRLProof wingsShortRLLLRRRLLLRRRLRRProof
private theorem wingsShortRLLLRRRLLLRRRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRRLRBox wingsShortRLLLRRRLLLRRRLRProof = true := splitVerified (by decide) wingsShortRLLLRRRLLLRRRLRL_checked wingsShortRLLLRRRLLLRRRLRR_checked

private def wingsShortRLLLRRRLLLRRRLProof := Tree.cut 4 ⟨1050,1177,4000⟩ wingsShortRLLLRRRLLLRRRLLProof wingsShortRLLLRRRLLLRRRLRProof
private theorem wingsShortRLLLRRRLLLRRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRRLBox wingsShortRLLLRRRLLLRRRLProof = true := splitVerified (by decide) wingsShortRLLLRRRLLLRRRLL_checked wingsShortRLLLRRRLLLRRRLR_checked

private def wingsShortRLLLRRRLLLRRRRBox : Nat → I := put wingsShortRLLLRRRLLLRRRBox 4 (I.right ⟨525,652,2000⟩)
private def wingsShortRLLLRRRLLLRRRRProof : Tree :=
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 3 ⟨1405,1662,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))) 
  (.cut 3 ⟨1405,1662,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLLLRRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRRRBox wingsShortRLLLRRRLLLRRRRProof = true := by decide +kernel

private def wingsShortRLLLRRRLLLRRRProof := Tree.cut 4 ⟨525,652,2000⟩ wingsShortRLLLRRRLLLRRRLProof wingsShortRLLLRRRLLLRRRRProof
private theorem wingsShortRLLLRRRLLLRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRRBox wingsShortRLLLRRRLLLRRRProof = true := splitVerified (by decide) wingsShortRLLLRRRLLLRRRL_checked wingsShortRLLLRRRLLLRRRR_checked

private def wingsShortRLLLRRRLLLRRProof := Tree.cut 3 ⟨574,831,2000⟩ wingsShortRLLLRRRLLLRRLProof wingsShortRLLLRRRLLLRRRProof
private theorem wingsShortRLLLRRRLLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRRBox wingsShortRLLLRRRLLLRRProof = true := splitVerified (by decide) wingsShortRLLLRRRLLLRRL_checked wingsShortRLLLRRRLLLRRR_checked

private def wingsShortRLLLRRRLLLRProof := Tree.cut 1 ⟨1138,1569,12000⟩ wingsShortRLLLRRRLLLRLProof wingsShortRLLLRRRLLLRRProof
private theorem wingsShortRLLLRRRLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLRBox wingsShortRLLLRRRLLLRProof = true := splitVerified (by decide) wingsShortRLLLRRRLLLRL_checked wingsShortRLLLRRRLLLRR_checked

private def wingsShortRLLLRRRLLLProof := Tree.cut 4 ⟨199,326,1000⟩ wingsShortRLLLRRRLLLLProof wingsShortRLLLRRRLLLRProof
private theorem wingsShortRLLLRRRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLLBox wingsShortRLLLRRRLLLProof = true := splitVerified (by decide) wingsShortRLLLRRRLLLL_checked wingsShortRLLLRRRLLLR_checked

private def wingsShortRLLLRRRLLRBox : Nat → I := put wingsShortRLLLRRRLLBox 5 (I.right ⟨7,100,100⟩)
private def wingsShortRLLLRRRLLRProof : Tree :=(.leaf [(0,24), (4,100), (6,63)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLRBox wingsShortRLLLRRRLLRProof = true := by decide +kernel

private def wingsShortRLLLRRRLLProof := Tree.cut 5 ⟨7,100,100⟩ wingsShortRLLLRRRLLLProof wingsShortRLLLRRRLLRProof
private theorem wingsShortRLLLRRRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLLBox wingsShortRLLLRRRLLProof = true := splitVerified (by decide) wingsShortRLLLRRRLLL_checked wingsShortRLLLRRRLLR_checked

private def wingsShortRLLLRRRLRBox : Nat → I := put wingsShortRLLLRRRLBox 1 (I.right ⟨569,1000,6000⟩)
private def wingsShortRLLLRRRLRProof : Tree :=(.leaf [(6,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLRBox wingsShortRLLLRRRLRProof = true := by decide +kernel

private def wingsShortRLLLRRRLProof := Tree.cut 1 ⟨569,1000,6000⟩ wingsShortRLLLRRRLLProof wingsShortRLLLRRRLRProof
private theorem wingsShortRLLLRRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRLBox wingsShortRLLLRRRLProof = true := splitVerified (by decide) wingsShortRLLLRRRLL_checked wingsShortRLLLRRRLR_checked

private def wingsShortRLLLRRRRBox : Nat → I := put wingsShortRLLLRRRBox 3 (I.right ⟨287,544,1000⟩)
private def wingsShortRLLLRRRRLBox : Nat → I := put wingsShortRLLLRRRRBox 4 (I.left ⟨199,326,1000⟩)
private def wingsShortRLLLRRRRLProof : Tree :=
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 2 ⟨122,144,200⟩ (.leaf [(3,7), (4,34), (10,1000)]) 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 3 ⟨831,1088,2000⟩ 
  (.cut 3 ⟨1662,1919,4000⟩ (.leaf [(0,2), (6,1), (10,50)]) (.leaf [(0,360), (3,151), (4,298), (6,308), (10,10000)])) (.leaf [(0,46), (3,33), (4,85), (6,29), (10,1000)])) (.leaf [(4,1)]))) 
  (.cut 3 ⟨831,1088,2000⟩ (.leaf [(6,1)]) (.leaf [(3,9), (4,46), (6,100)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRRLBox wingsShortRLLLRRRRLProof = true := by decide +kernel

private def wingsShortRLLLRRRRRBox : Nat → I := put wingsShortRLLLRRRRBox 4 (I.right ⟨199,326,1000⟩)
private def wingsShortRLLLRRRRRProof : Tree :=
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 3 ⟨831,1088,2000⟩ 
  (.cut 1 ⟨1138,1569,12000⟩ (.leaf [(3,1), (4,1), (10,50)]) 
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 4 ⟨1050,1177,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(4,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(4,1)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(4,9), (6,10)])))) (.leaf [(3,21), (4,50)])) (.leaf [(3,62), (4,100), (6,9)])) (.leaf [(4,1)])) (.leaf [(3,21), (4,52), (6,100)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLLRRRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRRRBox wingsShortRLLLRRRRRProof = true := by decide +kernel

private def wingsShortRLLLRRRRProof := Tree.cut 4 ⟨199,326,1000⟩ wingsShortRLLLRRRRLProof wingsShortRLLLRRRRRProof
private theorem wingsShortRLLLRRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRRBox wingsShortRLLLRRRRProof = true := splitVerified (by decide) wingsShortRLLLRRRRL_checked wingsShortRLLLRRRRR_checked

private def wingsShortRLLLRRRProof := Tree.cut 3 ⟨287,544,1000⟩ wingsShortRLLLRRRLProof wingsShortRLLLRRRRProof
private theorem wingsShortRLLLRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRRBox wingsShortRLLLRRRProof = true := splitVerified (by decide) wingsShortRLLLRRRL_checked wingsShortRLLLRRRR_checked

private def wingsShortRLLLRRProof := Tree.cut 2 ⟨50,72,100⟩ wingsShortRLLLRRLProof wingsShortRLLLRRRProof
private theorem wingsShortRLLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRRBox wingsShortRLLLRRProof = true := splitVerified (by decide) wingsShortRLLLRRL_checked wingsShortRLLLRRR_checked

private def wingsShortRLLLRProof := Tree.cut 4 ⟨36,163,500⟩ wingsShortRLLLRLProof wingsShortRLLLRRProof
private theorem wingsShortRLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLRBox wingsShortRLLLRProof = true := splitVerified (by decide) wingsShortRLLLRL_checked wingsShortRLLLRR_checked

private def wingsShortRLLLProof := Tree.cut 3 ⟨15,272,500⟩ wingsShortRLLLLProof wingsShortRLLLRProof
private theorem wingsShortRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLLBox wingsShortRLLLProof = true := splitVerified (by decide) wingsShortRLLLL_checked wingsShortRLLLR_checked

private def wingsShortRLLRBox : Nat → I := put wingsShortRLLBox 2 (I.right ⟨25,47,50⟩)
private def wingsShortRLLRLBox : Nat → I := put wingsShortRLLRBox 4 (I.left ⟨36,163,500⟩)
private def wingsShortRLLRLProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRLBox wingsShortRLLRLProof = true := by decide +kernel

private def wingsShortRLLRRBox : Nat → I := put wingsShortRLLRBox 4 (I.right ⟨36,163,500⟩)
private def wingsShortRLLRRLBox : Nat → I := put wingsShortRLLRRBox 4 (I.left ⟨199,326,1000⟩)
private def wingsShortRLLRRLProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRLBox wingsShortRLLRRLProof = true := by decide +kernel

private def wingsShortRLLRRRBox : Nat → I := put wingsShortRLLRRBox 4 (I.right ⟨199,326,1000⟩)
private def wingsShortRLLRRRLBox : Nat → I := put wingsShortRLLRRRBox 3 (I.left ⟨15,272,500⟩)
private def wingsShortRLLRRRLLBox : Nat → I := put wingsShortRLLRRRLBox 1 (I.left ⟨569,1000,6000⟩)
private def wingsShortRLLRRRLLLBox : Nat → I := put wingsShortRLLRRRLLBox 1 (I.left ⟨1138,1569,12000⟩)
private def wingsShortRLLRRRLLLLBox : Nat → I := put wingsShortRLLRRRLLLBox 4 (I.left ⟨525,652,2000⟩)
private def wingsShortRLLRRRLLLLLBox : Nat → I := put wingsShortRLLRRRLLLLBox 3 (I.left ⟨30,287,1000⟩)
private def wingsShortRLLRRRLLLLLLBox : Nat → I := put wingsShortRLLRRRLLLLLBox 2 (I.left ⟨72,94,100⟩)
private def wingsShortRLLRRRLLLLLLLBox : Nat → I := put wingsShortRLLRRRLLLLLLBox 2 (I.left ⟨144,166,200⟩)
private def wingsShortRLLRRRLLLLLLLLBox : Nat → I := put wingsShortRLLRRRLLLLLLLBox 1 (I.left ⟨2276,2707,24000⟩)
private def wingsShortRLLRRRLLLLLLLLProof : Tree :=
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 4 ⟨1050,1177,4000⟩ (.leaf [(0,62), (1,1), (10,500)]) 
  (.cut 2 ⟨576,598,800⟩ (.leaf [(1,1), (10,500)]) 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 4 ⟨2227,2354,8000⟩ 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 2 ⟨1174,1196,1600⟩ 
  (.cut 3 ⟨1011,1268,8000⟩ (.leaf [(0,3), (1,1), (10,25)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) (.leaf [(0,26), (3,25)]))) (.leaf [(3,1)]))))) (.leaf [(3,1)])) 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(0,100), (3,21)]) (.leaf [(3,1)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLLLBox wingsShortRLLRRRLLLLLLLLProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLLLLRBox : Nat → I := put wingsShortRLLRRRLLLLLLLBox 1 (I.right ⟨2276,2707,24000⟩)
private def wingsShortRLLRRRLLLLLLLRLBox : Nat → I := put wingsShortRLLRRRLLLLLLLRBox 2 (I.left ⟨288,310,400⟩)
private def wingsShortRLLRRRLLLLLLLRLLBox : Nat → I := put wingsShortRLLRRRLLLLLLLRLBox 5 (I.left ⟨7,100,100⟩)
private def wingsShortRLLRRRLLLLLLLRLLLBox : Nat → I := put wingsShortRLLRRRLLLLLLLRLLBox 4 (I.left ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRLLLLLLLRLLLProof : Tree :=
  (.cut 2 ⟨576,598,800⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 1 ⟨4983,5414,48000⟩ (.leaf [(1,53), (10,50000)]) 
  (.cut 1 ⟨10397,10828,96000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,7), (3,9), (10,50)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,19), (3,50), (6,42)])))))) 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,51), (3,50)])))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLLLLRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLLRLLLBox wingsShortRLLRRRLLLLLLLRLLLProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLLLLRLLRBox : Nat → I := put wingsShortRLLRRRLLLLLLLRLLBox 4 (I.right ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRLLLLLLLRLLRLBox : Nat → I := put wingsShortRLLRRRLLLLLLLRLLRBox 4 (I.left ⟨2227,2354,8000⟩)
private def wingsShortRLLRRRLLLLLLLRLLRLLBox : Nat → I := put wingsShortRLLRRRLLLLLLLRLLRLBox 2 (I.left ⟨576,598,800⟩)
private def wingsShortRLLRRRLLLLLLLRLLRLLProof : Tree :=
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLLLLRLLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLLRLLRLLBox wingsShortRLLRRRLLLLLLLRLLRLLProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLLLLRLLRLRBox : Nat → I := put wingsShortRLLRRRLLLLLLLRLLRLBox 2 (I.right ⟨576,598,800⟩)
private def wingsShortRLLRRRLLLLLLLRLLRLRProof : Tree :=
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 2 ⟨1174,1196,1600⟩ 
  (.cut 4 ⟨4454,4581,16000⟩ 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 0 ⟨37,44,1000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) (.leaf [(0,1)])))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLLLLRLLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLLRLLRLRBox wingsShortRLLRRRLLLLLLLRLLRLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLLLLRLLRLProof := Tree.cut 2 ⟨576,598,800⟩ wingsShortRLLRRRLLLLLLLRLLRLLProof wingsShortRLLRRRLLLLLLLRLLRLRProof
private theorem wingsShortRLLRRRLLLLLLLRLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLLRLLRLBox wingsShortRLLRRRLLLLLLLRLLRLProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLLLLRLLRLL_checked wingsShortRLLRRRLLLLLLLRLLRLR_checked

private def wingsShortRLLRRRLLLLLLLRLLRRBox : Nat → I := put wingsShortRLLRRRLLLLLLLRLLRBox 4 (I.right ⟨2227,2354,8000⟩)
private def wingsShortRLLRRRLLLLLLLRLLRRProof : Tree :=
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLLLLRLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLLRLLRRBox wingsShortRLLRRRLLLLLLLRLLRRProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLLLLRLLRProof := Tree.cut 4 ⟨2227,2354,8000⟩ wingsShortRLLRRRLLLLLLLRLLRLProof wingsShortRLLRRRLLLLLLLRLLRRProof
private theorem wingsShortRLLRRRLLLLLLLRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLLRLLRBox wingsShortRLLRRRLLLLLLLRLLRProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLLLLRLLRL_checked wingsShortRLLRRRLLLLLLLRLLRR_checked

private def wingsShortRLLRRRLLLLLLLRLLProof := Tree.cut 4 ⟨1050,1177,4000⟩ wingsShortRLLRRRLLLLLLLRLLLProof wingsShortRLLRRRLLLLLLLRLLRProof
private theorem wingsShortRLLRRRLLLLLLLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLLRLLBox wingsShortRLLRRRLLLLLLLRLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLLLLRLLL_checked wingsShortRLLRRRLLLLLLLRLLR_checked

private def wingsShortRLLRRRLLLLLLLRLRBox : Nat → I := put wingsShortRLLRRRLLLLLLLRLBox 5 (I.right ⟨7,100,100⟩)
private def wingsShortRLLRRRLLLLLLLRLRProof : Tree :=(.leaf [(3,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLLLLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLLRLRBox wingsShortRLLRRRLLLLLLLRLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLLLLRLProof := Tree.cut 5 ⟨7,100,100⟩ wingsShortRLLRRRLLLLLLLRLLProof wingsShortRLLRRRLLLLLLLRLRProof
private theorem wingsShortRLLRRRLLLLLLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLLRLBox wingsShortRLLRRRLLLLLLLRLProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLLLLRLL_checked wingsShortRLLRRRLLLLLLLRLR_checked

private def wingsShortRLLRRRLLLLLLLRRBox : Nat → I := put wingsShortRLLRRRLLLLLLLRBox 2 (I.right ⟨288,310,400⟩)
private def wingsShortRLLRRRLLLLLLLRRProof : Tree :=
  (.cut 5 ⟨7,100,100⟩ (.leaf [(0,29), (3,25)]) (.leaf [(3,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLLLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLLRRBox wingsShortRLLRRRLLLLLLLRRProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLLLLRProof := Tree.cut 2 ⟨288,310,400⟩ wingsShortRLLRRRLLLLLLLRLProof wingsShortRLLRRRLLLLLLLRRProof
private theorem wingsShortRLLRRRLLLLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLLRBox wingsShortRLLRRRLLLLLLLRProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLLLLRL_checked wingsShortRLLRRRLLLLLLLRR_checked

private def wingsShortRLLRRRLLLLLLLProof := Tree.cut 1 ⟨2276,2707,24000⟩ wingsShortRLLRRRLLLLLLLLProof wingsShortRLLRRRLLLLLLLRProof
private theorem wingsShortRLLRRRLLLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLLBox wingsShortRLLRRRLLLLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLLLLL_checked wingsShortRLLRRRLLLLLLLR_checked

private def wingsShortRLLRRRLLLLLLRBox : Nat → I := put wingsShortRLLRRRLLLLLLBox 2 (I.right ⟨144,166,200⟩)
private def wingsShortRLLRRRLLLLLLRProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLRBox wingsShortRLLRRRLLLLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLLLProof := Tree.cut 2 ⟨144,166,200⟩ wingsShortRLLRRRLLLLLLLProof wingsShortRLLRRRLLLLLLRProof
private theorem wingsShortRLLRRRLLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLLBox wingsShortRLLRRRLLLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLLLL_checked wingsShortRLLRRRLLLLLLR_checked

private def wingsShortRLLRRRLLLLLRBox : Nat → I := put wingsShortRLLRRRLLLLLBox 2 (I.right ⟨72,94,100⟩)
private def wingsShortRLLRRRLLLLLRProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLRBox wingsShortRLLRRRLLLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLLProof := Tree.cut 2 ⟨72,94,100⟩ wingsShortRLLRRRLLLLLLProof wingsShortRLLRRRLLLLLRProof
private theorem wingsShortRLLRRRLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLLBox wingsShortRLLRRRLLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLLL_checked wingsShortRLLRRRLLLLLR_checked

private def wingsShortRLLRRRLLLLRBox : Nat → I := put wingsShortRLLRRRLLLLBox 3 (I.right ⟨30,287,1000⟩)
private def wingsShortRLLRRRLLLLRLBox : Nat → I := put wingsShortRLLRRRLLLLRBox 2 (I.left ⟨72,94,100⟩)
private def wingsShortRLLRRRLLLLRLLBox : Nat → I := put wingsShortRLLRRRLLLLRLBox 2 (I.left ⟨144,166,200⟩)
private def wingsShortRLLRRRLLLLRLLLBox : Nat → I := put wingsShortRLLRRRLLLLRLLBox 5 (I.left ⟨7,100,100⟩)
private def wingsShortRLLRRRLLLLRLLLLBox : Nat → I := put wingsShortRLLRRRLLLLRLLLBox 2 (I.left ⟨288,310,400⟩)
private def wingsShortRLLRRRLLLLRLLLLLBox : Nat → I := put wingsShortRLLRRRLLLLRLLLLBox 4 (I.left ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRLLLLRLLLLLProof : Tree :=
  (.cut 2 ⟨576,598,800⟩ 
  (.cut 3 ⟨317,574,2000⟩ 
  (.cut 1 ⟨2276,2707,24000⟩ (.leaf [(10,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,20), (3,32), (6,17), (10,100)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,3), (3,4), (6,1), (10,25)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,200), (3,61)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLRLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLRLLLLLBox wingsShortRLLRRRLLLLRLLLLLProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLRLLLLRBox : Nat → I := put wingsShortRLLRRRLLLLRLLLLBox 4 (I.right ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRLLLLRLLLLRLBox : Nat → I := put wingsShortRLLRRRLLLLRLLLLRBox 4 (I.left ⟨2227,2354,8000⟩)
private def wingsShortRLLRRRLLLLRLLLLRLProof : Tree :=
  (.cut 2 ⟨576,598,800⟩ 
  (.cut 1 ⟨2276,2707,24000⟩ (.leaf [(10,1)]) 
  (.cut 3 ⟨317,574,2000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))) 
  (.cut 3 ⟨317,574,2000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLRLLLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLRLLLLRLBox wingsShortRLLRRRLLLLRLLLLRLProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLRLLLLRRBox : Nat → I := put wingsShortRLLRRRLLLLRLLLLRBox 4 (I.right ⟨2227,2354,8000⟩)
private def wingsShortRLLRRRLLLLRLLLLRRProof : Tree :=
  (.cut 2 ⟨576,598,800⟩ 
  (.cut 1 ⟨2276,2707,24000⟩ (.leaf [(10,1)]) 
  (.cut 4 ⟨4581,4708,16000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLRLLLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLRLLLLRRBox wingsShortRLLRRRLLLLRLLLLRRProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLRLLLLRProof := Tree.cut 4 ⟨2227,2354,8000⟩ wingsShortRLLRRRLLLLRLLLLRLProof wingsShortRLLRRRLLLLRLLLLRRProof
private theorem wingsShortRLLRRRLLLLRLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLRLLLLRBox wingsShortRLLRRRLLLLRLLLLRProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLRLLLLRL_checked wingsShortRLLRRRLLLLRLLLLRR_checked

private def wingsShortRLLRRRLLLLRLLLLProof := Tree.cut 4 ⟨1050,1177,4000⟩ wingsShortRLLRRRLLLLRLLLLLProof wingsShortRLLRRRLLLLRLLLLRProof
private theorem wingsShortRLLRRRLLLLRLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLRLLLLBox wingsShortRLLRRRLLLLRLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLRLLLLL_checked wingsShortRLLRRRLLLLRLLLLR_checked

private def wingsShortRLLRRRLLLLRLLLRBox : Nat → I := put wingsShortRLLRRRLLLLRLLLBox 2 (I.right ⟨288,310,400⟩)
private def wingsShortRLLRRRLLLLRLLLRProof : Tree :=(.leaf [(0,8), (3,5)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLRLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLRLLLRBox wingsShortRLLRRRLLLLRLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLRLLLProof := Tree.cut 2 ⟨288,310,400⟩ wingsShortRLLRRRLLLLRLLLLProof wingsShortRLLRRRLLLLRLLLRProof
private theorem wingsShortRLLRRRLLLLRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLRLLLBox wingsShortRLLRRRLLLLRLLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLRLLLL_checked wingsShortRLLRRRLLLLRLLLR_checked

private def wingsShortRLLRRRLLLLRLLRBox : Nat → I := put wingsShortRLLRRRLLLLRLLBox 5 (I.right ⟨7,100,100⟩)
private def wingsShortRLLRRRLLLLRLLRProof : Tree :=(.leaf [(3,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLRLLRBox wingsShortRLLRRRLLLLRLLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLRLLProof := Tree.cut 5 ⟨7,100,100⟩ wingsShortRLLRRRLLLLRLLLProof wingsShortRLLRRRLLLLRLLRProof
private theorem wingsShortRLLRRRLLLLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLRLLBox wingsShortRLLRRRLLLLRLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLRLLL_checked wingsShortRLLRRRLLLLRLLR_checked

private def wingsShortRLLRRRLLLLRLRBox : Nat → I := put wingsShortRLLRRRLLLLRLBox 2 (I.right ⟨144,166,200⟩)
private def wingsShortRLLRRRLLLLRLRProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLRLRBox wingsShortRLLRRRLLLLRLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLRLProof := Tree.cut 2 ⟨144,166,200⟩ wingsShortRLLRRRLLLLRLLProof wingsShortRLLRRRLLLLRLRProof
private theorem wingsShortRLLRRRLLLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLRLBox wingsShortRLLRRRLLLLRLProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLRLL_checked wingsShortRLLRRRLLLLRLR_checked

private def wingsShortRLLRRRLLLLRRBox : Nat → I := put wingsShortRLLRRRLLLLRBox 2 (I.right ⟨72,94,100⟩)
private def wingsShortRLLRRRLLLLRRProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLRRBox wingsShortRLLRRRLLLLRRProof = true := by decide +kernel

private def wingsShortRLLRRRLLLLRProof := Tree.cut 2 ⟨72,94,100⟩ wingsShortRLLRRRLLLLRLProof wingsShortRLLRRRLLLLRRProof
private theorem wingsShortRLLRRRLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLRBox wingsShortRLLRRRLLLLRProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLRL_checked wingsShortRLLRRRLLLLRR_checked

private def wingsShortRLLRRRLLLLProof := Tree.cut 3 ⟨30,287,1000⟩ wingsShortRLLRRRLLLLLProof wingsShortRLLRRRLLLLRProof
private theorem wingsShortRLLRRRLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLLBox wingsShortRLLRRRLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLLLL_checked wingsShortRLLRRRLLLLR_checked

private def wingsShortRLLRRRLLLRBox : Nat → I := put wingsShortRLLRRRLLLBox 4 (I.right ⟨525,652,2000⟩)
private def wingsShortRLLRRRLLLRProof : Tree :=
  (.cut 2 ⟨72,94,100⟩ 
  (.cut 3 ⟨30,287,1000⟩ 
  (.cut 2 ⟨144,166,200⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) (.leaf [(0,1)])) 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) (.leaf [(0,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLRBox wingsShortRLLRRRLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLLProof := Tree.cut 4 ⟨525,652,2000⟩ wingsShortRLLRRRLLLLProof wingsShortRLLRRRLLLRProof
private theorem wingsShortRLLRRRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLLBox wingsShortRLLRRRLLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLLL_checked wingsShortRLLRRRLLLR_checked

private def wingsShortRLLRRRLLRBox : Nat → I := put wingsShortRLLRRRLLBox 1 (I.right ⟨1138,1569,12000⟩)
private def wingsShortRLLRRRLLRLBox : Nat → I := put wingsShortRLLRRRLLRBox 5 (I.left ⟨7,100,100⟩)
private def wingsShortRLLRRRLLRLLBox : Nat → I := put wingsShortRLLRRRLLRLBox 4 (I.left ⟨525,652,2000⟩)
private def wingsShortRLLRRRLLRLLLBox : Nat → I := put wingsShortRLLRRRLLRLLBox 2 (I.left ⟨72,94,100⟩)
private def wingsShortRLLRRRLLRLLLLBox : Nat → I := put wingsShortRLLRRRLLRLLLBox 2 (I.left ⟨144,166,200⟩)
private def wingsShortRLLRRRLLRLLLLLBox : Nat → I := put wingsShortRLLRRRLLRLLLLBox 3 (I.left ⟨30,287,1000⟩)
private def wingsShortRLLRRRLLRLLLLLLBox : Nat → I := put wingsShortRLLRRRLLRLLLLLBox 3 (I.left ⟨60,317,2000⟩)
private def wingsShortRLLRRRLLRLLLLLLProof : Tree :=(.leaf [(1,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLLLBox wingsShortRLLRRRLLRLLLLLLProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLLRBox : Nat → I := put wingsShortRLLRRRLLRLLLLLBox 3 (I.right ⟨60,317,2000⟩)
private def wingsShortRLLRRRLLRLLLLLRLBox : Nat → I := put wingsShortRLLRRRLLRLLLLLRBox 2 (I.left ⟨288,310,400⟩)
private def wingsShortRLLRRRLLRLLLLLRLLBox : Nat → I := put wingsShortRLLRRRLLRLLLLLRLBox 4 (I.left ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRLLRLLLLLRLLProof : Tree :=(.leaf [(0,12), (6,25)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLLRLLBox wingsShortRLLRRRLLRLLLLLRLLProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLLRLRBox : Nat → I := put wingsShortRLLRRRLLRLLLLLRLBox 4 (I.right ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRLLRLLLLLRLRLBox : Nat → I := put wingsShortRLLRRRLLRLLLLLRLRBox 2 (I.left ⟨576,598,800⟩)
private def wingsShortRLLRRRLLRLLLLLRLRLProof : Tree :=
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 4 ⟨2227,2354,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,100), (6,79)])) 
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) (.leaf [(6,1)])) (.leaf [(6,1)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLLRLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLLRLRLBox wingsShortRLLRRRLLRLLLLLRLRLProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLLRLRRBox : Nat → I := put wingsShortRLLRRRLLRLLLLLRLRBox 2 (I.right ⟨576,598,800⟩)
private def wingsShortRLLRRRLLRLLLLLRLRRProof : Tree :=
  (.cut 4 ⟨2227,2354,8000⟩ 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 2 ⟨1174,1196,1600⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,100), (6,77)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,100), (6,77)])))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,100), (6,23)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLLRLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLLRLRRBox wingsShortRLLRRRLLRLLLLLRLRRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLLRLRProof := Tree.cut 2 ⟨576,598,800⟩ wingsShortRLLRRRLLRLLLLLRLRLProof wingsShortRLLRRRLLRLLLLLRLRRProof
private theorem wingsShortRLLRRRLLRLLLLLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLLRLRBox wingsShortRLLRRRLLRLLLLLRLRProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLLRLRL_checked wingsShortRLLRRRLLRLLLLLRLRR_checked

private def wingsShortRLLRRRLLRLLLLLRLProof := Tree.cut 4 ⟨1050,1177,4000⟩ wingsShortRLLRRRLLRLLLLLRLLProof wingsShortRLLRRRLLRLLLLLRLRProof
private theorem wingsShortRLLRRRLLRLLLLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLLRLBox wingsShortRLLRRRLLRLLLLLRLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLLRLL_checked wingsShortRLLRRRLLRLLLLLRLR_checked

private def wingsShortRLLRRRLLRLLLLLRRBox : Nat → I := put wingsShortRLLRRRLLRLLLLLRBox 2 (I.right ⟨288,310,400⟩)
private def wingsShortRLLRRRLLRLLLLLRRProof : Tree :=
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 3 ⟨1011,1268,8000⟩ (.leaf [(0,4), (1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,29), (3,25)])))) 
  (.cut 2 ⟨598,620,800⟩ 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,6), (3,5)]))) (.leaf [(0,1)]))) (.leaf [(6,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLLRRBox wingsShortRLLRRRLLRLLLLLRRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLLRProof := Tree.cut 2 ⟨288,310,400⟩ wingsShortRLLRRRLLRLLLLLRLProof wingsShortRLLRRRLLRLLLLLRRProof
private theorem wingsShortRLLRRRLLRLLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLLRBox wingsShortRLLRRRLLRLLLLLRProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLLRL_checked wingsShortRLLRRRLLRLLLLLRR_checked

private def wingsShortRLLRRRLLRLLLLLProof := Tree.cut 3 ⟨60,317,2000⟩ wingsShortRLLRRRLLRLLLLLLProof wingsShortRLLRRRLLRLLLLLRProof
private theorem wingsShortRLLRRRLLRLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLLBox wingsShortRLLRRRLLRLLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLLL_checked wingsShortRLLRRRLLRLLLLLR_checked

private def wingsShortRLLRRRLLRLLLLRBox : Nat → I := put wingsShortRLLRRRLLRLLLLBox 3 (I.right ⟨30,287,1000⟩)
private def wingsShortRLLRRRLLRLLLLRLBox : Nat → I := put wingsShortRLLRRRLLRLLLLRBox 2 (I.left ⟨288,310,400⟩)
private def wingsShortRLLRRRLLRLLLLRLLBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLBox 1 (I.left ⟨2707,3138,24000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLBox 1 (I.left ⟨5414,5845,48000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLLBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLBox 4 (I.left ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLLProof : Tree :=
  (.cut 2 ⟨576,598,800⟩ 
  (.cut 3 ⟨317,574,2000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,4), (3,9), (6,10)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,142), (3,210), (6,123), (10,1000)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,100), (3,43), (6,24)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLLBox wingsShortRLLRRRLLRLLLLRLLLLProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRLLLRBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLBox 4 (I.right ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRLBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRBox 2 (I.left ⟨576,598,800⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRLProof : Tree :=
  (.cut 3 ⟨317,574,2000⟩ 
  (.cut 4 ⟨2227,2354,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 4 ⟨2227,2354,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRLLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRLBox wingsShortRLLRRRLLRLLLLRLLLRLProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRLLLRRBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRBox 2 (I.right ⟨576,598,800⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRLBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRBox 3 (I.left ⟨317,574,2000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRLLBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRLBox 4 (I.left ⟨2227,2354,8000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRLLLBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRLLBox 2 (I.left ⟨1174,1196,1600⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRLLLLBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRLLLBox 1 (I.left ⟨10828,11259,96000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRLLLLLBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRLLLLBox 2 (I.left ⟨2348,2370,3200⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRLLLLLProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRLLLRRLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRLLLLLBox wingsShortRLLRRRLLRLLLLRLLLRRLLLLLProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRLLLRRLLLLRBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRLLLLBox 2 (I.right ⟨2348,2370,3200⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRLLLLRProof : Tree :=
  (.cut 3 ⟨634,891,4000⟩ 
  (.cut 1 ⟨21656,22087,192000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 1 ⟨21656,22087,192000⟩ 
  (.cut 2 ⟨4718,4740,6400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 2 ⟨4718,4740,6400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRLLLRRLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRLLLLRBox wingsShortRLLRRRLLRLLLLRLLLRRLLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRLLLRRLLLLProof := Tree.cut 2 ⟨2348,2370,3200⟩ wingsShortRLLRRRLLRLLLLRLLLRRLLLLLProof wingsShortRLLRRRLLRLLLLRLLLRRLLLLRProof
private theorem wingsShortRLLRRRLLRLLLLRLLLRRLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRLLLLBox wingsShortRLLRRRLLRLLLLRLLLRRLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLRLLLRRLLLLL_checked wingsShortRLLRRRLLRLLLLRLLLRRLLLLR_checked

private def wingsShortRLLRRRLLRLLLLRLLLRRLLLRBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRLLLBox 1 (I.right ⟨10828,11259,96000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRLLLRProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRLLLRRLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRLLLRBox wingsShortRLLRRRLLRLLLLRLLLRRLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRLLLRRLLLProof := Tree.cut 1 ⟨10828,11259,96000⟩ wingsShortRLLRRRLLRLLLLRLLLRRLLLLProof wingsShortRLLRRRLLRLLLLRLLLRRLLLRProof
private theorem wingsShortRLLRRRLLRLLLLRLLLRRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRLLLBox wingsShortRLLRRRLLRLLLLRLLLRRLLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLRLLLRRLLLL_checked wingsShortRLLRRRLLRLLLLRLLLRRLLLR_checked

private def wingsShortRLLRRRLLRLLLLRLLLRRLLRBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRLLBox 2 (I.right ⟨1174,1196,1600⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRLLRProof : Tree :=
  (.cut 1 ⟨10828,11259,96000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRLLLRRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRLLRBox wingsShortRLLRRRLLRLLLLRLLLRRLLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRLLLRRLLProof := Tree.cut 2 ⟨1174,1196,1600⟩ wingsShortRLLRRRLLRLLLLRLLLRRLLLProof wingsShortRLLRRRLLRLLLLRLLLRRLLRProof
private theorem wingsShortRLLRRRLLRLLLLRLLLRRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRLLBox wingsShortRLLRRRLLRLLLLRLLLRRLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLRLLLRRLLL_checked wingsShortRLLRRRLLRLLLLRLLLRRLLR_checked

private def wingsShortRLLRRRLLRLLLLRLLLRRLRBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRLBox 4 (I.right ⟨2227,2354,8000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRLRProof : Tree :=
  (.cut 4 ⟨4581,4708,16000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRLLLRRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRLRBox wingsShortRLLRRRLLRLLLLRLLLRRLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRLLLRRLProof := Tree.cut 4 ⟨2227,2354,8000⟩ wingsShortRLLRRRLLRLLLLRLLLRRLLProof wingsShortRLLRRRLLRLLLLRLLLRRLRProof
private theorem wingsShortRLLRRRLLRLLLLRLLLRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRLBox wingsShortRLLRRRLLRLLLLRLLLRRLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLRLLLRRLL_checked wingsShortRLLRRRLLRLLLLRLLLRRLR_checked

private def wingsShortRLLRRRLLRLLLLRLLLRRRBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRBox 3 (I.right ⟨317,574,2000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRRLBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRRBox 4 (I.left ⟨2227,2354,8000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRRLProof : Tree :=
  (.cut 2 ⟨1174,1196,1600⟩ 
  (.cut 1 ⟨10828,11259,96000⟩ 
  (.cut 3 ⟨891,1148,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 1 ⟨10828,11259,96000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRLLLRRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRRLBox wingsShortRLLRRRLLRLLLLRLLLRRRLProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRLLLRRRRBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRRBox 4 (I.right ⟨2227,2354,8000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRRRLBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRRRBox 4 (I.left ⟨4581,4708,16000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRRRLLBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRRRLBox 2 (I.left ⟨1174,1196,1600⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRRRLLProof : Tree :=
  (.cut 3 ⟨891,1148,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRLLLRRRRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRRRLLBox wingsShortRLLRRRLLRLLLLRLLLRRRRLLProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRLLLRRRRLRBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRRRLBox 2 (I.right ⟨1174,1196,1600⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRRRLRProof : Tree :=
  (.cut 1 ⟨10828,11259,96000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 3 ⟨891,1148,4000⟩ 
  (.cut 2 ⟨2370,2392,3200⟩ 
  (.cut 1 ⟨22087,22518,192000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 2 ⟨2370,2392,3200⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRLLLRRRRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRRRLRBox wingsShortRLLRRRLLRLLLLRLLLRRRRLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRLLLRRRRLProof := Tree.cut 2 ⟨1174,1196,1600⟩ wingsShortRLLRRRLLRLLLLRLLLRRRRLLProof wingsShortRLLRRRLLRLLLLRLLLRRRRLRProof
private theorem wingsShortRLLRRRLLRLLLLRLLLRRRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRRRLBox wingsShortRLLRRRLLRLLLLRLLLRRRRLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLRLLLRRRRLL_checked wingsShortRLLRRRLLRLLLLRLLLRRRRLR_checked

private def wingsShortRLLRRRLLRLLLLRLLLRRRRRBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLLRRRRBox 4 (I.right ⟨4581,4708,16000⟩)
private def wingsShortRLLRRRLLRLLLLRLLLRRRRRProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRLLLRRRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRRRRBox wingsShortRLLRRRLLRLLLLRLLLRRRRRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRLLLRRRRProof := Tree.cut 4 ⟨4581,4708,16000⟩ wingsShortRLLRRRLLRLLLLRLLLRRRRLProof wingsShortRLLRRRLLRLLLLRLLLRRRRRProof
private theorem wingsShortRLLRRRLLRLLLLRLLLRRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRRRBox wingsShortRLLRRRLLRLLLLRLLLRRRRProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLRLLLRRRRL_checked wingsShortRLLRRRLLRLLLLRLLLRRRRR_checked

private def wingsShortRLLRRRLLRLLLLRLLLRRRProof := Tree.cut 4 ⟨2227,2354,8000⟩ wingsShortRLLRRRLLRLLLLRLLLRRRLProof wingsShortRLLRRRLLRLLLLRLLLRRRRProof
private theorem wingsShortRLLRRRLLRLLLLRLLLRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRRBox wingsShortRLLRRRLLRLLLLRLLLRRRProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLRLLLRRRL_checked wingsShortRLLRRRLLRLLLLRLLLRRRR_checked

private def wingsShortRLLRRRLLRLLLLRLLLRRProof := Tree.cut 3 ⟨317,574,2000⟩ wingsShortRLLRRRLLRLLLLRLLLRRLProof wingsShortRLLRRRLLRLLLLRLLLRRRProof
private theorem wingsShortRLLRRRLLRLLLLRLLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRRBox wingsShortRLLRRRLLRLLLLRLLLRRProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLRLLLRRL_checked wingsShortRLLRRRLLRLLLLRLLLRRR_checked

private def wingsShortRLLRRRLLRLLLLRLLLRProof := Tree.cut 2 ⟨576,598,800⟩ wingsShortRLLRRRLLRLLLLRLLLRLProof wingsShortRLLRRRLLRLLLLRLLLRRProof
private theorem wingsShortRLLRRRLLRLLLLRLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLRBox wingsShortRLLRRRLLRLLLLRLLLRProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLRLLLRL_checked wingsShortRLLRRRLLRLLLLRLLLRR_checked

private def wingsShortRLLRRRLLRLLLLRLLLProof := Tree.cut 4 ⟨1050,1177,4000⟩ wingsShortRLLRRRLLRLLLLRLLLLProof wingsShortRLLRRRLLRLLLLRLLLRProof
private theorem wingsShortRLLRRRLLRLLLLRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLLBox wingsShortRLLRRRLLRLLLLRLLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLRLLLL_checked wingsShortRLLRRRLLRLLLLRLLLR_checked

private def wingsShortRLLRRRLLRLLLLRLLRBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLLBox 1 (I.right ⟨5414,5845,48000⟩)
private def wingsShortRLLRRRLLRLLLLRLLRProof : Tree :=
  (.cut 4 ⟨1050,1177,4000⟩ (.leaf [(6,1)]) 
  (.cut 4 ⟨2227,2354,8000⟩ 
  (.cut 2 ⟨576,598,800⟩ (.leaf [(6,1)]) 
  (.cut 2 ⟨1174,1196,1600⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,2), (6,5)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,2), (6,5)])))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLRBox wingsShortRLLRRRLLRLLLLRLLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRLLProof := Tree.cut 1 ⟨5414,5845,48000⟩ wingsShortRLLRRRLLRLLLLRLLLProof wingsShortRLLRRRLLRLLLLRLLRProof
private theorem wingsShortRLLRRRLLRLLLLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLLBox wingsShortRLLRRRLLRLLLLRLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLRLLL_checked wingsShortRLLRRRLLRLLLLRLLR_checked

private def wingsShortRLLRRRLLRLLLLRLRBox : Nat → I := put wingsShortRLLRRRLLRLLLLRLBox 1 (I.right ⟨2707,3138,24000⟩)
private def wingsShortRLLRRRLLRLLLLRLRProof : Tree :=(.leaf [(6,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLRBox wingsShortRLLRRRLLRLLLLRLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRLProof := Tree.cut 1 ⟨2707,3138,24000⟩ wingsShortRLLRRRLLRLLLLRLLProof wingsShortRLLRRRLLRLLLLRLRProof
private theorem wingsShortRLLRRRLLRLLLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRLBox wingsShortRLLRRRLLRLLLLRLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLRLL_checked wingsShortRLLRRRLLRLLLLRLR_checked

private def wingsShortRLLRRRLLRLLLLRRBox : Nat → I := put wingsShortRLLRRRLLRLLLLRBox 2 (I.right ⟨288,310,400⟩)
private def wingsShortRLLRRRLLRLLLLRRProof : Tree :=
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,29), (3,25)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,6), (3,5)]))) (.leaf [(0,17), (6,50)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRRBox wingsShortRLLRRRLLRLLLLRRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLLRProof := Tree.cut 2 ⟨288,310,400⟩ wingsShortRLLRRRLLRLLLLRLProof wingsShortRLLRRRLLRLLLLRRProof
private theorem wingsShortRLLRRRLLRLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLRBox wingsShortRLLRRRLLRLLLLRProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLRL_checked wingsShortRLLRRRLLRLLLLRR_checked

private def wingsShortRLLRRRLLRLLLLProof := Tree.cut 3 ⟨30,287,1000⟩ wingsShortRLLRRRLLRLLLLLProof wingsShortRLLRRRLLRLLLLRProof
private theorem wingsShortRLLRRRLLRLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLLBox wingsShortRLLRRRLLRLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLLL_checked wingsShortRLLRRRLLRLLLLR_checked

private def wingsShortRLLRRRLLRLLLRBox : Nat → I := put wingsShortRLLRRRLLRLLLBox 2 (I.right ⟨144,166,200⟩)
private def wingsShortRLLRRRLLRLLLRProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLRBox wingsShortRLLRRRLLRLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLLProof := Tree.cut 2 ⟨144,166,200⟩ wingsShortRLLRRRLLRLLLLProof wingsShortRLLRRRLLRLLLRProof
private theorem wingsShortRLLRRRLLRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLLBox wingsShortRLLRRRLLRLLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLLL_checked wingsShortRLLRRRLLRLLLR_checked

private def wingsShortRLLRRRLLRLLRBox : Nat → I := put wingsShortRLLRRRLLRLLBox 2 (I.right ⟨72,94,100⟩)
private def wingsShortRLLRRRLLRLLRProof : Tree :=(.leaf [(7,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLRBox wingsShortRLLRRRLLRLLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLLProof := Tree.cut 2 ⟨72,94,100⟩ wingsShortRLLRRRLLRLLLProof wingsShortRLLRRRLLRLLRProof
private theorem wingsShortRLLRRRLLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLLBox wingsShortRLLRRRLLRLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLLL_checked wingsShortRLLRRRLLRLLR_checked

private def wingsShortRLLRRRLLRLRBox : Nat → I := put wingsShortRLLRRRLLRLBox 4 (I.right ⟨525,652,2000⟩)
private def wingsShortRLLRRRLLRLRLBox : Nat → I := put wingsShortRLLRRRLLRLRBox 1 (I.left ⟨2707,3138,24000⟩)
private def wingsShortRLLRRRLLRLRLLBox : Nat → I := put wingsShortRLLRRRLLRLRLBox 3 (I.left ⟨30,287,1000⟩)
private def wingsShortRLLRRRLLRLRLLProof : Tree :=
  (.cut 2 ⟨72,94,100⟩ 
  (.cut 2 ⟨144,166,200⟩ 
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))) (.leaf [(0,1)])) (.leaf [(7,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLRLLBox wingsShortRLLRRRLLRLRLLProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLRLRBox : Nat → I := put wingsShortRLLRRRLLRLRLBox 3 (I.right ⟨30,287,1000⟩)
private def wingsShortRLLRRRLLRLRLRLBox : Nat → I := put wingsShortRLLRRRLLRLRLRBox 2 (I.left ⟨72,94,100⟩)
private def wingsShortRLLRRRLLRLRLRLLBox : Nat → I := put wingsShortRLLRRRLLRLRLRLBox 2 (I.left ⟨144,166,200⟩)
private def wingsShortRLLRRRLLRLRLRLLLBox : Nat → I := put wingsShortRLLRRRLLRLRLRLLBox 1 (I.left ⟨5414,5845,48000⟩)
private def wingsShortRLLRRRLLRLRLRLLLProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLRLRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLRLRLLLBox wingsShortRLLRRRLLRLRLRLLLProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLRLRLLRBox : Nat → I := put wingsShortRLLRRRLLRLRLRLLBox 1 (I.right ⟨5414,5845,48000⟩)
private def wingsShortRLLRRRLLRLRLRLLRLBox : Nat → I := put wingsShortRLLRRRLLRLRLRLLRBox 3 (I.left ⟨317,574,2000⟩)
private def wingsShortRLLRRRLLRLRLRLLRLProof : Tree :=
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLRLRLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLRLRLLRLBox wingsShortRLLRRRLLRLRLRLLRLProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLRLRLLRRBox : Nat → I := put wingsShortRLLRRRLLRLRLRLLRBox 3 (I.right ⟨317,574,2000⟩)
private def wingsShortRLLRRRLLRLRLRLLRRProof : Tree :=
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 1 ⟨11259,11690,96000⟩ 
  (.cut 3 ⟨891,1148,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 3 ⟨2039,2296,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 3 ⟨4335,4592,16000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLRLRLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLRLRLLRRBox wingsShortRLLRRRLLRLRLRLLRRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLRLRLLRProof := Tree.cut 3 ⟨317,574,2000⟩ wingsShortRLLRRRLLRLRLRLLRLProof wingsShortRLLRRRLLRLRLRLLRRProof
private theorem wingsShortRLLRRRLLRLRLRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLRLRLLRBox wingsShortRLLRRRLLRLRLRLLRProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLRLRLLRL_checked wingsShortRLLRRRLLRLRLRLLRR_checked

private def wingsShortRLLRRRLLRLRLRLLProof := Tree.cut 1 ⟨5414,5845,48000⟩ wingsShortRLLRRRLLRLRLRLLLProof wingsShortRLLRRRLLRLRLRLLRProof
private theorem wingsShortRLLRRRLLRLRLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLRLRLLBox wingsShortRLLRRRLLRLRLRLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLRLRLLL_checked wingsShortRLLRRRLLRLRLRLLR_checked

private def wingsShortRLLRRRLLRLRLRLRBox : Nat → I := put wingsShortRLLRRRLLRLRLRLBox 2 (I.right ⟨144,166,200⟩)
private def wingsShortRLLRRRLLRLRLRLRProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLRLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLRLRLRBox wingsShortRLLRRRLLRLRLRLRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLRLRLProof := Tree.cut 2 ⟨144,166,200⟩ wingsShortRLLRRRLLRLRLRLLProof wingsShortRLLRRRLLRLRLRLRProof
private theorem wingsShortRLLRRRLLRLRLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLRLRLBox wingsShortRLLRRRLLRLRLRLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLRLRLL_checked wingsShortRLLRRRLLRLRLRLR_checked

private def wingsShortRLLRRRLLRLRLRRBox : Nat → I := put wingsShortRLLRRRLLRLRLRBox 2 (I.right ⟨72,94,100⟩)
private def wingsShortRLLRRRLLRLRLRRProof : Tree :=(.leaf [(7,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLRLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLRLRRBox wingsShortRLLRRRLLRLRLRRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLRLRProof := Tree.cut 2 ⟨72,94,100⟩ wingsShortRLLRRRLLRLRLRLProof wingsShortRLLRRRLLRLRLRRProof
private theorem wingsShortRLLRRRLLRLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLRLRBox wingsShortRLLRRRLLRLRLRProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLRLRL_checked wingsShortRLLRRRLLRLRLRR_checked

private def wingsShortRLLRRRLLRLRLProof := Tree.cut 3 ⟨30,287,1000⟩ wingsShortRLLRRRLLRLRLLProof wingsShortRLLRRRLLRLRLRProof
private theorem wingsShortRLLRRRLLRLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLRLBox wingsShortRLLRRRLLRLRLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLRLL_checked wingsShortRLLRRRLLRLRLR_checked

private def wingsShortRLLRRRLLRLRRBox : Nat → I := put wingsShortRLLRRRLLRLRBox 1 (I.right ⟨2707,3138,24000⟩)
private def wingsShortRLLRRRLLRLRRProof : Tree :=(.leaf [(0,10), (3,19), (6,25)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLRRBox wingsShortRLLRRRLLRLRRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRLRProof := Tree.cut 1 ⟨2707,3138,24000⟩ wingsShortRLLRRRLLRLRLProof wingsShortRLLRRRLLRLRRProof
private theorem wingsShortRLLRRRLLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLRBox wingsShortRLLRRRLLRLRProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLRL_checked wingsShortRLLRRRLLRLRR_checked

private def wingsShortRLLRRRLLRLProof := Tree.cut 4 ⟨525,652,2000⟩ wingsShortRLLRRRLLRLLProof wingsShortRLLRRRLLRLRProof
private theorem wingsShortRLLRRRLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRLBox wingsShortRLLRRRLLRLProof = true := splitVerified (by decide) wingsShortRLLRRRLLRLL_checked wingsShortRLLRRRLLRLR_checked

private def wingsShortRLLRRRLLRRBox : Nat → I := put wingsShortRLLRRRLLRBox 5 (I.right ⟨7,100,100⟩)
private def wingsShortRLLRRRLLRRProof : Tree :=(.leaf [(0,46), (3,83), (4,7), (6,100)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRRBox wingsShortRLLRRRLLRRProof = true := by decide +kernel

private def wingsShortRLLRRRLLRProof := Tree.cut 5 ⟨7,100,100⟩ wingsShortRLLRRRLLRLProof wingsShortRLLRRRLLRRProof
private theorem wingsShortRLLRRRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLRBox wingsShortRLLRRRLLRProof = true := splitVerified (by decide) wingsShortRLLRRRLLRL_checked wingsShortRLLRRRLLRR_checked

private def wingsShortRLLRRRLLProof := Tree.cut 1 ⟨1138,1569,12000⟩ wingsShortRLLRRRLLLProof wingsShortRLLRRRLLRProof
private theorem wingsShortRLLRRRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLLBox wingsShortRLLRRRLLProof = true := splitVerified (by decide) wingsShortRLLRRRLLL_checked wingsShortRLLRRRLLR_checked

private def wingsShortRLLRRRLRBox : Nat → I := put wingsShortRLLRRRLBox 1 (I.right ⟨569,1000,6000⟩)
private def wingsShortRLLRRRLRProof : Tree :=(.leaf [(4,7), (6,100), (7,19)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLRBox wingsShortRLLRRRLRProof = true := by decide +kernel

private def wingsShortRLLRRRLProof := Tree.cut 1 ⟨569,1000,6000⟩ wingsShortRLLRRRLLProof wingsShortRLLRRRLRProof
private theorem wingsShortRLLRRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRLBox wingsShortRLLRRRLProof = true := splitVerified (by decide) wingsShortRLLRRRLL_checked wingsShortRLLRRRLR_checked

private def wingsShortRLLRRRRBox : Nat → I := put wingsShortRLLRRRBox 3 (I.right ⟨15,272,500⟩)
private def wingsShortRLLRRRRLBox : Nat → I := put wingsShortRLLRRRRBox 3 (I.left ⟨287,544,1000⟩)
private def wingsShortRLLRRRRLLBox : Nat → I := put wingsShortRLLRRRRLBox 1 (I.left ⟨569,1000,6000⟩)
private def wingsShortRLLRRRRLLLBox : Nat → I := put wingsShortRLLRRRRLLBox 2 (I.left ⟨72,94,100⟩)
private def wingsShortRLLRRRRLLLLBox : Nat → I := put wingsShortRLLRRRRLLLBox 5 (I.left ⟨7,100,100⟩)
private def wingsShortRLLRRRRLLLLLBox : Nat → I := put wingsShortRLLRRRRLLLLBox 1 (I.left ⟨1138,1569,12000⟩)
private def wingsShortRLLRRRRLLLLLLBox : Nat → I := put wingsShortRLLRRRRLLLLLBox 4 (I.left ⟨525,652,2000⟩)
private def wingsShortRLLRRRRLLLLLLLBox : Nat → I := put wingsShortRLLRRRRLLLLLLBox 2 (I.left ⟨144,166,200⟩)
private def wingsShortRLLRRRRLLLLLLLLBox : Nat → I := put wingsShortRLLRRRRLLLLLLLBox 2 (I.left ⟨288,310,400⟩)
private def wingsShortRLLRRRRLLLLLLLLLBox : Nat → I := put wingsShortRLLRRRRLLLLLLLLBox 4 (I.left ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRRLLLLLLLLLProof : Tree :=
  (.cut 3 ⟨574,831,2000⟩ 
  (.cut 2 ⟨576,598,800⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,10), (3,12), (4,1), (10,100)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,200), (3,61)]))) 
  (.cut 2 ⟨576,598,800⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,5), (4,1), (10,100)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,200), (3,61)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLLLLBox wingsShortRLLRRRRLLLLLLLLLProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLLLLLRBox : Nat → I := put wingsShortRLLRRRRLLLLLLLLBox 4 (I.right ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRRLLLLLLLLRLBox : Nat → I := put wingsShortRLLRRRRLLLLLLLLRBox 2 (I.left ⟨576,598,800⟩)
private def wingsShortRLLRRRRLLLLLLLLRLLBox : Nat → I := put wingsShortRLLRRRRLLLLLLLLRLBox 4 (I.left ⟨2227,2354,8000⟩)
private def wingsShortRLLRRRRLLLLLLLLRLLProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLLLLLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLLLRLLBox wingsShortRLLRRRRLLLLLLLLRLLProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLLLLLRLRBox : Nat → I := put wingsShortRLLRRRRLLLLLLLLRLBox 4 (I.right ⟨2227,2354,8000⟩)
private def wingsShortRLLRRRRLLLLLLLLRLRLBox : Nat → I := put wingsShortRLLRRRRLLLLLLLLRLRBox 3 (I.left ⟨574,831,2000⟩)
private def wingsShortRLLRRRRLLLLLLLLRLRLProof : Tree :=
  (.cut 2 ⟨1152,1174,1600⟩ 
  (.cut 4 ⟨4581,4708,16000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 4 ⟨4581,4708,16000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLLLLLRLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLLLRLRLBox wingsShortRLLRRRRLLLLLLLLRLRLProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLLLLLRLRRBox : Nat → I := put wingsShortRLLRRRRLLLLLLLLRLRBox 3 (I.right ⟨574,831,2000⟩)
private def wingsShortRLLRRRRLLLLLLLLRLRRLBox : Nat → I := put wingsShortRLLRRRRLLLLLLLLRLRRBox 2 (I.left ⟨1152,1174,1600⟩)
private def wingsShortRLLRRRRLLLLLLLLRLRRLProof : Tree :=
  (.cut 4 ⟨4581,4708,16000⟩ 
  (.cut 3 ⟨1405,1662,4000⟩ 
  (.cut 3 ⟨2810,3067,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 3 ⟨1405,1662,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) (.leaf [(3,81), (4,100)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLLLLLRLRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLLLRLRRLBox wingsShortRLLRRRRLLLLLLLLRLRRLProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLLLLLRLRRRBox : Nat → I := put wingsShortRLLRRRRLLLLLLLLRLRRBox 2 (I.right ⟨1152,1174,1600⟩)
private def wingsShortRLLRRRRLLLLLLLLRLRRRProof : Tree :=
  (.cut 4 ⟨4581,4708,16000⟩ 
  (.cut 3 ⟨1405,1662,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLLLLLRLRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLLLRLRRRBox wingsShortRLLRRRRLLLLLLLLRLRRRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLLLLLRLRRProof := Tree.cut 2 ⟨1152,1174,1600⟩ wingsShortRLLRRRRLLLLLLLLRLRRLProof wingsShortRLLRRRRLLLLLLLLRLRRRProof
private theorem wingsShortRLLRRRRLLLLLLLLRLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLLLRLRRBox wingsShortRLLRRRRLLLLLLLLRLRRProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLLLLLRLRRL_checked wingsShortRLLRRRRLLLLLLLLRLRRR_checked

private def wingsShortRLLRRRRLLLLLLLLRLRProof := Tree.cut 3 ⟨574,831,2000⟩ wingsShortRLLRRRRLLLLLLLLRLRLProof wingsShortRLLRRRRLLLLLLLLRLRRProof
private theorem wingsShortRLLRRRRLLLLLLLLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLLLRLRBox wingsShortRLLRRRRLLLLLLLLRLRProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLLLLLRLRL_checked wingsShortRLLRRRRLLLLLLLLRLRR_checked

private def wingsShortRLLRRRRLLLLLLLLRLProof := Tree.cut 4 ⟨2227,2354,8000⟩ wingsShortRLLRRRRLLLLLLLLRLLProof wingsShortRLLRRRRLLLLLLLLRLRProof
private theorem wingsShortRLLRRRRLLLLLLLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLLLRLBox wingsShortRLLRRRRLLLLLLLLRLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLLLLLRLL_checked wingsShortRLLRRRRLLLLLLLLRLR_checked

private def wingsShortRLLRRRRLLLLLLLLRRBox : Nat → I := put wingsShortRLLRRRRLLLLLLLLRBox 2 (I.right ⟨576,598,800⟩)
private def wingsShortRLLRRRRLLLLLLLLRRProof : Tree :=
  (.cut 4 ⟨2227,2354,8000⟩ 
  (.cut 2 ⟨1174,1196,1600⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLLLLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLLLRRBox wingsShortRLLRRRRLLLLLLLLRRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLLLLLRProof := Tree.cut 2 ⟨576,598,800⟩ wingsShortRLLRRRRLLLLLLLLRLProof wingsShortRLLRRRRLLLLLLLLRRProof
private theorem wingsShortRLLRRRRLLLLLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLLLRBox wingsShortRLLRRRRLLLLLLLLRProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLLLLLRL_checked wingsShortRLLRRRRLLLLLLLLRR_checked

private def wingsShortRLLRRRRLLLLLLLLProof := Tree.cut 4 ⟨1050,1177,4000⟩ wingsShortRLLRRRRLLLLLLLLLProof wingsShortRLLRRRRLLLLLLLLRProof
private theorem wingsShortRLLRRRRLLLLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLLLBox wingsShortRLLRRRRLLLLLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLLLLLL_checked wingsShortRLLRRRRLLLLLLLLR_checked

private def wingsShortRLLRRRRLLLLLLLRBox : Nat → I := put wingsShortRLLRRRRLLLLLLLBox 2 (I.right ⟨288,310,400⟩)
private def wingsShortRLLRRRRLLLLLLLRProof : Tree :=(.leaf [(0,29), (3,25)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLLRBox wingsShortRLLRRRRLLLLLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLLLLProof := Tree.cut 2 ⟨288,310,400⟩ wingsShortRLLRRRRLLLLLLLLProof wingsShortRLLRRRRLLLLLLLRProof
private theorem wingsShortRLLRRRRLLLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLLBox wingsShortRLLRRRRLLLLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLLLLL_checked wingsShortRLLRRRRLLLLLLLR_checked

private def wingsShortRLLRRRRLLLLLLRBox : Nat → I := put wingsShortRLLRRRRLLLLLLBox 2 (I.right ⟨144,166,200⟩)
private def wingsShortRLLRRRRLLLLLLRProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLRBox wingsShortRLLRRRRLLLLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLLLProof := Tree.cut 2 ⟨144,166,200⟩ wingsShortRLLRRRRLLLLLLLProof wingsShortRLLRRRRLLLLLLRProof
private theorem wingsShortRLLRRRRLLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLLBox wingsShortRLLRRRRLLLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLLLL_checked wingsShortRLLRRRRLLLLLLR_checked

private def wingsShortRLLRRRRLLLLLRBox : Nat → I := put wingsShortRLLRRRRLLLLLBox 4 (I.right ⟨525,652,2000⟩)
private def wingsShortRLLRRRRLLLLLRProof : Tree :=(.leaf [(3,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLRBox wingsShortRLLRRRRLLLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLLProof := Tree.cut 4 ⟨525,652,2000⟩ wingsShortRLLRRRRLLLLLLProof wingsShortRLLRRRRLLLLLRProof
private theorem wingsShortRLLRRRRLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLLBox wingsShortRLLRRRRLLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLLL_checked wingsShortRLLRRRRLLLLLR_checked

private def wingsShortRLLRRRRLLLLRBox : Nat → I := put wingsShortRLLRRRRLLLLBox 1 (I.right ⟨1138,1569,12000⟩)
private def wingsShortRLLRRRRLLLLRLBox : Nat → I := put wingsShortRLLRRRRLLLLRBox 4 (I.left ⟨525,652,2000⟩)
private def wingsShortRLLRRRRLLLLRLLBox : Nat → I := put wingsShortRLLRRRRLLLLRLBox 1 (I.left ⟨2707,3138,24000⟩)
private def wingsShortRLLRRRRLLLLRLLLBox : Nat → I := put wingsShortRLLRRRRLLLLRLLBox 3 (I.left ⟨574,831,2000⟩)
private def wingsShortRLLRRRRLLLLRLLLLBox : Nat → I := put wingsShortRLLRRRRLLLLRLLLBox 2 (I.left ⟨144,166,200⟩)
private def wingsShortRLLRRRRLLLLRLLLLLBox : Nat → I := put wingsShortRLLRRRRLLLLRLLLLBox 2 (I.left ⟨288,310,400⟩)
private def wingsShortRLLRRRRLLLLRLLLLLLBox : Nat → I := put wingsShortRLLRRRRLLLLRLLLLLBox 1 (I.left ⟨5414,5845,48000⟩)
private def wingsShortRLLRRRRLLLLRLLLLLLLBox : Nat → I := put wingsShortRLLRRRRLLLLRLLLLLLBox 4 (I.left ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRRLLLLRLLLLLLLProof : Tree :=
  (.cut 2 ⟨576,598,800⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) 
  (.cut 4 ⟨2100,2227,8000⟩ (.leaf [(0,2), (6,1), (10,25)]) 
  (.cut 1 ⟨10828,11259,96000⟩ 
  (.cut 3 ⟨1148,1405,4000⟩ 
  (.cut 4 ⟨4327,4454,16000⟩ (.leaf [(0,112), (3,26), (4,12), (6,65), (10,1000)]) 
  (.cut 2 ⟨1152,1174,1600⟩ (.leaf [(10,1)]) 
  (.cut 3 ⟨2296,2553,8000⟩ 
  (.cut 2 ⟨2326,2348,3200⟩ (.leaf [(3,9), (4,2), (6,10), (10,100)]) 
  (.cut 3 ⟨4592,4849,16000⟩ (.leaf [(0,760), (3,1159), (4,162), (6,738), (10,5000)]) (.leaf [(0,78), (3,105), (4,45), (6,80), (10,500)]))) (.leaf [(3,50), (4,23)])))) (.leaf [(0,10), (3,9), (4,4), (10,100)])) (.leaf [(0,30), (3,44), (4,19), (6,53), (10,100)])))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,110), (3,100), (4,36), (6,71)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRLLLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLLLLLLLBox wingsShortRLLRRRRLLLLRLLLLLLLProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRLLLLLLRBox : Nat → I := put wingsShortRLLRRRRLLLLRLLLLLLBox 4 (I.right ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRRLLLLRLLLLLLRProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRLLLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLLLLLLRBox wingsShortRLLRRRRLLLLRLLLLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRLLLLLLProof := Tree.cut 4 ⟨1050,1177,4000⟩ wingsShortRLLRRRRLLLLRLLLLLLLProof wingsShortRLLRRRRLLLLRLLLLLLRProof
private theorem wingsShortRLLRRRRLLLLRLLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLLLLLLBox wingsShortRLLRRRRLLLLRLLLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLRLLLLLLL_checked wingsShortRLLRRRRLLLLRLLLLLLR_checked

private def wingsShortRLLRRRRLLLLRLLLLLRBox : Nat → I := put wingsShortRLLRRRRLLLLRLLLLLBox 1 (I.right ⟨5414,5845,48000⟩)
private def wingsShortRLLRRRRLLLLRLLLLLRProof : Tree :=
  (.cut 3 ⟨1148,1405,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,36), (3,58), (4,25), (6,100)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,36), (3,60), (4,35), (6,100)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRLLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLLLLLRBox wingsShortRLLRRRRLLLLRLLLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRLLLLLProof := Tree.cut 1 ⟨5414,5845,48000⟩ wingsShortRLLRRRRLLLLRLLLLLLProof wingsShortRLLRRRRLLLLRLLLLLRProof
private theorem wingsShortRLLRRRRLLLLRLLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLLLLLBox wingsShortRLLRRRRLLLLRLLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLRLLLLLL_checked wingsShortRLLRRRRLLLLRLLLLLR_checked

private def wingsShortRLLRRRRLLLLRLLLLRBox : Nat → I := put wingsShortRLLRRRRLLLLRLLLLBox 2 (I.right ⟨288,310,400⟩)
private def wingsShortRLLRRRRLLLLRLLLLRProof : Tree :=
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,29), (3,25)])) 
  (.cut 3 ⟨1148,1405,4000⟩ 
  (.cut 1 ⟨11259,11690,96000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,6), (3,5)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,61), (3,50)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,6), (3,5)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLLLLRBox wingsShortRLLRRRRLLLLRLLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRLLLLProof := Tree.cut 2 ⟨288,310,400⟩ wingsShortRLLRRRRLLLLRLLLLLProof wingsShortRLLRRRRLLLLRLLLLRProof
private theorem wingsShortRLLRRRRLLLLRLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLLLLBox wingsShortRLLRRRRLLLLRLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLRLLLLL_checked wingsShortRLLRRRRLLLLRLLLLR_checked

private def wingsShortRLLRRRRLLLLRLLLRBox : Nat → I := put wingsShortRLLRRRRLLLLRLLLBox 2 (I.right ⟨144,166,200⟩)
private def wingsShortRLLRRRRLLLLRLLLRProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLLLRBox wingsShortRLLRRRRLLLLRLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRLLLProof := Tree.cut 2 ⟨144,166,200⟩ wingsShortRLLRRRRLLLLRLLLLProof wingsShortRLLRRRRLLLLRLLLRProof
private theorem wingsShortRLLRRRRLLLLRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLLLBox wingsShortRLLRRRRLLLLRLLLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLRLLLL_checked wingsShortRLLRRRRLLLLRLLLR_checked

private def wingsShortRLLRRRRLLLLRLLRBox : Nat → I := put wingsShortRLLRRRRLLLLRLLBox 3 (I.right ⟨574,831,2000⟩)
private def wingsShortRLLRRRRLLLLRLLRProof : Tree :=
  (.cut 2 ⟨144,166,200⟩ 
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,3), (3,5), (4,3), (6,4), (10,25)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,29), (3,25)]))) (.leaf [(0,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLLRBox wingsShortRLLRRRRLLLLRLLRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRLLProof := Tree.cut 3 ⟨574,831,2000⟩ wingsShortRLLRRRRLLLLRLLLProof wingsShortRLLRRRRLLLLRLLRProof
private theorem wingsShortRLLRRRRLLLLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLLBox wingsShortRLLRRRRLLLLRLLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLRLLL_checked wingsShortRLLRRRRLLLLRLLR_checked

private def wingsShortRLLRRRRLLLLRLRBox : Nat → I := put wingsShortRLLRRRRLLLLRLBox 1 (I.right ⟨2707,3138,24000⟩)
private def wingsShortRLLRRRRLLLLRLRLBox : Nat → I := put wingsShortRLLRRRRLLLLRLRBox 2 (I.left ⟨144,166,200⟩)
private def wingsShortRLLRRRRLLLLRLRLLBox : Nat → I := put wingsShortRLLRRRRLLLLRLRLBox 4 (I.left ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRRLLLLRLRLLProof : Tree :=
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 3 ⟨574,831,2000⟩ (.leaf [(6,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,24), (3,56), (4,35), (6,100)]))) (.leaf [(0,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRLRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLRLLBox wingsShortRLLRRRRLLLLRLRLLProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRLRLRBox : Nat → I := put wingsShortRLLRRRRLLLLRLRLBox 4 (I.right ⟨1050,1177,4000⟩)
private def wingsShortRLLRRRRLLLLRLRLRLBox : Nat → I := put wingsShortRLLRRRRLLLLRLRLRBox 3 (I.left ⟨574,831,2000⟩)
private def wingsShortRLLRRRRLLLLRLRLRLProof : Tree :=
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,57), (6,100)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,1), (3,3), (6,5)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRLRLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLRLRLBox wingsShortRLLRRRRLLLLRLRLRLProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRLRLRRBox : Nat → I := put wingsShortRLLRRRRLLLLRLRLRBox 3 (I.right ⟨574,831,2000⟩)
private def wingsShortRLLRRRRLLLLRLRLRRProof : Tree :=
  (.cut 3 ⟨1405,1662,4000⟩ 
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 2 ⟨576,598,800⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,50), (4,25), (6,27)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,50), (4,25), (6,27)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,92), (3,100), (7,45)]))) 
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,50), (4,19), (6,40)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,92), (3,100), (7,45)]))))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRLRLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLRLRRBox wingsShortRLLRRRRLLLLRLRLRRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRLRLRProof := Tree.cut 3 ⟨574,831,2000⟩ wingsShortRLLRRRRLLLLRLRLRLProof wingsShortRLLRRRRLLLLRLRLRRProof
private theorem wingsShortRLLRRRRLLLLRLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLRLRBox wingsShortRLLRRRRLLLLRLRLRProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLRLRLRL_checked wingsShortRLLRRRRLLLLRLRLRR_checked

private def wingsShortRLLRRRRLLLLRLRLProof := Tree.cut 4 ⟨1050,1177,4000⟩ wingsShortRLLRRRRLLLLRLRLLProof wingsShortRLLRRRRLLLLRLRLRProof
private theorem wingsShortRLLRRRRLLLLRLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLRLBox wingsShortRLLRRRRLLLLRLRLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLRLRLL_checked wingsShortRLLRRRRLLLLRLRLR_checked

private def wingsShortRLLRRRRLLLLRLRRBox : Nat → I := put wingsShortRLLRRRRLLLLRLRBox 2 (I.right ⟨144,166,200⟩)
private def wingsShortRLLRRRRLLLLRLRRProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLRRBox wingsShortRLLRRRRLLLLRLRRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRLRProof := Tree.cut 2 ⟨144,166,200⟩ wingsShortRLLRRRRLLLLRLRLProof wingsShortRLLRRRRLLLLRLRRProof
private theorem wingsShortRLLRRRRLLLLRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLRBox wingsShortRLLRRRRLLLLRLRProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLRLRL_checked wingsShortRLLRRRRLLLLRLRR_checked

private def wingsShortRLLRRRRLLLLRLProof := Tree.cut 1 ⟨2707,3138,24000⟩ wingsShortRLLRRRRLLLLRLLProof wingsShortRLLRRRRLLLLRLRProof
private theorem wingsShortRLLRRRRLLLLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRLBox wingsShortRLLRRRRLLLLRLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLRLL_checked wingsShortRLLRRRRLLLLRLR_checked

private def wingsShortRLLRRRRLLLLRRBox : Nat → I := put wingsShortRLLRRRRLLLLRBox 4 (I.right ⟨525,652,2000⟩)
private def wingsShortRLLRRRRLLLLRRLBox : Nat → I := put wingsShortRLLRRRRLLLLRRBox 1 (I.left ⟨2707,3138,24000⟩)
private def wingsShortRLLRRRRLLLLRRLLBox : Nat → I := put wingsShortRLLRRRRLLLLRRLBox 3 (I.left ⟨574,831,2000⟩)
private def wingsShortRLLRRRRLLLLRRLLProof : Tree :=
  (.cut 2 ⟨144,166,200⟩ 
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 2 ⟨576,598,800⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) (.leaf [(0,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRRLLBox wingsShortRLLRRRRLLLLRRLLProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRRLRBox : Nat → I := put wingsShortRLLRRRRLLLLRRLBox 3 (I.right ⟨574,831,2000⟩)
private def wingsShortRLLRRRRLLLLRRLRProof : Tree :=
  (.cut 2 ⟨144,166,200⟩ 
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) (.leaf [(0,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRRLRBox wingsShortRLLRRRRLLLLRRLRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRRLProof := Tree.cut 3 ⟨574,831,2000⟩ wingsShortRLLRRRRLLLLRRLLProof wingsShortRLLRRRRLLLLRRLRProof
private theorem wingsShortRLLRRRRLLLLRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRRLBox wingsShortRLLRRRRLLLLRRLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLRRLL_checked wingsShortRLLRRRRLLLLRRLR_checked

private def wingsShortRLLRRRRLLLLRRRBox : Nat → I := put wingsShortRLLRRRRLLLLRRBox 1 (I.right ⟨2707,3138,24000⟩)
private def wingsShortRLLRRRRLLLLRRRLBox : Nat → I := put wingsShortRLLRRRRLLLLRRRBox 3 (I.left ⟨574,831,2000⟩)
private def wingsShortRLLRRRRLLLLRRRLProof : Tree :=
  (.cut 2 ⟨144,166,200⟩ 
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) (.leaf [(0,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRRRLBox wingsShortRLLRRRRLLLLRRRLProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRRRRBox : Nat → I := put wingsShortRLLRRRRLLLLRRRBox 3 (I.right ⟨574,831,2000⟩)
private def wingsShortRLLRRRRLLLLRRRRProof : Tree :=
  (.cut 2 ⟨144,166,200⟩ 
  (.cut 3 ⟨1405,1662,4000⟩ 
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 1 ⟨5845,6276,48000⟩ 
  (.cut 3 ⟨2810,3067,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) (.leaf [(3,37), (6,100), (7,9)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(3,1)])))) (.leaf [(0,1)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLLRRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRRRRBox wingsShortRLLRRRRLLLLRRRRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLLRRRProof := Tree.cut 3 ⟨574,831,2000⟩ wingsShortRLLRRRRLLLLRRRLProof wingsShortRLLRRRRLLLLRRRRProof
private theorem wingsShortRLLRRRRLLLLRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRRRBox wingsShortRLLRRRRLLLLRRRProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLRRRL_checked wingsShortRLLRRRRLLLLRRRR_checked

private def wingsShortRLLRRRRLLLLRRProof := Tree.cut 1 ⟨2707,3138,24000⟩ wingsShortRLLRRRRLLLLRRLProof wingsShortRLLRRRRLLLLRRRProof
private theorem wingsShortRLLRRRRLLLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRRBox wingsShortRLLRRRRLLLLRRProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLRRL_checked wingsShortRLLRRRRLLLLRRR_checked

private def wingsShortRLLRRRRLLLLRProof := Tree.cut 4 ⟨525,652,2000⟩ wingsShortRLLRRRRLLLLRLProof wingsShortRLLRRRRLLLLRRProof
private theorem wingsShortRLLRRRRLLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLRBox wingsShortRLLRRRRLLLLRProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLRL_checked wingsShortRLLRRRRLLLLRR_checked

private def wingsShortRLLRRRRLLLLProof := Tree.cut 1 ⟨1138,1569,12000⟩ wingsShortRLLRRRRLLLLLProof wingsShortRLLRRRRLLLLRProof
private theorem wingsShortRLLRRRRLLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLLBox wingsShortRLLRRRRLLLLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLLL_checked wingsShortRLLRRRRLLLLR_checked

private def wingsShortRLLRRRRLLLRBox : Nat → I := put wingsShortRLLRRRRLLLBox 5 (I.right ⟨7,100,100⟩)
private def wingsShortRLLRRRRLLLRProof : Tree :=(.leaf [(4,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLRBox wingsShortRLLRRRRLLLRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLLProof := Tree.cut 5 ⟨7,100,100⟩ wingsShortRLLRRRRLLLLProof wingsShortRLLRRRRLLLRProof
private theorem wingsShortRLLRRRRLLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLLBox wingsShortRLLRRRRLLLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLLL_checked wingsShortRLLRRRRLLLR_checked

private def wingsShortRLLRRRRLLRBox : Nat → I := put wingsShortRLLRRRRLLBox 2 (I.right ⟨72,94,100⟩)
private def wingsShortRLLRRRRLLRProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLRBox wingsShortRLLRRRRLLRProof = true := by decide +kernel

private def wingsShortRLLRRRRLLProof := Tree.cut 2 ⟨72,94,100⟩ wingsShortRLLRRRRLLLProof wingsShortRLLRRRRLLRProof
private theorem wingsShortRLLRRRRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLLBox wingsShortRLLRRRRLLProof = true := splitVerified (by decide) wingsShortRLLRRRRLLL_checked wingsShortRLLRRRRLLR_checked

private def wingsShortRLLRRRRLRBox : Nat → I := put wingsShortRLLRRRRLBox 1 (I.right ⟨569,1000,6000⟩)
private def wingsShortRLLRRRRLRProof : Tree :=(.leaf [(3,23), (4,32), (6,100), (7,12)])
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLRBox wingsShortRLLRRRRLRProof = true := by decide +kernel

private def wingsShortRLLRRRRLProof := Tree.cut 1 ⟨569,1000,6000⟩ wingsShortRLLRRRRLLProof wingsShortRLLRRRRLRProof
private theorem wingsShortRLLRRRRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRLBox wingsShortRLLRRRRLProof = true := splitVerified (by decide) wingsShortRLLRRRRLL_checked wingsShortRLLRRRRLR_checked

private def wingsShortRLLRRRRRBox : Nat → I := put wingsShortRLLRRRRBox 3 (I.right ⟨287,544,1000⟩)
private def wingsShortRLLRRRRRProof : Tree :=
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 1 ⟨1138,1569,12000⟩ (.leaf [(0,648), (3,668), (4,795), (10,10000)]) 
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 3 ⟨831,1088,2000⟩ 
  (.cut 2 ⟨72,94,100⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(4,1)])) (.leaf [(7,1)])) (.leaf [(3,23), (5,50)])) (.leaf [(3,13), (5,20)])) 
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 3 ⟨831,1088,2000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(3,1)]) (.leaf [(0,2), (3,20), (4,16), (6,9)])) (.leaf [(3,21), (5,50)])) (.leaf [(3,33), (4,50), (6,13), (7,1)])))) (.leaf [(4,1)])) (.leaf [(3,25), (4,58), (6,100), (7,8)]))
set_option maxHeartbeats 0 in
private theorem wingsShortRLLRRRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRRBox wingsShortRLLRRRRRProof = true := by decide +kernel

private def wingsShortRLLRRRRProof := Tree.cut 3 ⟨287,544,1000⟩ wingsShortRLLRRRRLProof wingsShortRLLRRRRRProof
private theorem wingsShortRLLRRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRRBox wingsShortRLLRRRRProof = true := splitVerified (by decide) wingsShortRLLRRRRL_checked wingsShortRLLRRRRR_checked

private def wingsShortRLLRRRProof := Tree.cut 3 ⟨15,272,500⟩ wingsShortRLLRRRLProof wingsShortRLLRRRRProof
private theorem wingsShortRLLRRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRRBox wingsShortRLLRRRProof = true := splitVerified (by decide) wingsShortRLLRRRL_checked wingsShortRLLRRRR_checked

private def wingsShortRLLRRProof := Tree.cut 4 ⟨199,326,1000⟩ wingsShortRLLRRLProof wingsShortRLLRRRProof
private theorem wingsShortRLLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRRBox wingsShortRLLRRProof = true := splitVerified (by decide) wingsShortRLLRRL_checked wingsShortRLLRRR_checked

private def wingsShortRLLRProof := Tree.cut 4 ⟨36,163,500⟩ wingsShortRLLRLProof wingsShortRLLRRProof
private theorem wingsShortRLLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLRBox wingsShortRLLRProof = true := splitVerified (by decide) wingsShortRLLRL_checked wingsShortRLLRR_checked

private def wingsShortRLLProof := Tree.cut 2 ⟨25,47,50⟩ wingsShortRLLLProof wingsShortRLLRProof
private theorem wingsShortRLL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLLBox wingsShortRLLProof = true := splitVerified (by decide) wingsShortRLLL_checked wingsShortRLLR_checked

private def wingsShortRLRBox : Nat → I := put wingsShortRLBox 4 (I.right ⟨18,145,250⟩)
private def wingsShortRLRLBox : Nat → I := put wingsShortRLRBox 1 (I.left ⟨569,1000,6000⟩)
private def wingsShortRLRLProof : Tree :=
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 2 ⟨25,47,50⟩ 
  (.cut 4 ⟨163,290,500⟩ 
  (.cut 4 ⟨326,453,1000⟩ 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(10,1)]) 
  (.cut 3 ⟨30,287,1000⟩ (.leaf [(1,1)]) 
  (.cut 1 ⟨1138,1569,12000⟩ 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(3,1)]) (.leaf [(3,1)])) 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))))) (.leaf [(1,2), (3,50), (4,33)])) (.leaf [(3,1)])) 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(3,1)]) (.leaf [(3,1)]))) 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(3,1)]) (.leaf [(4,1)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLRLBox wingsShortRLRLProof = true := by decide +kernel

private def wingsShortRLRRBox : Nat → I := put wingsShortRLRBox 1 (I.right ⟨569,1000,6000⟩)
private def wingsShortRLRRProof : Tree :=
  (.cut 2 ⟨25,47,50⟩ 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(3,1), (6,4)]) (.leaf [(3,31), (4,41), (6,100)])) 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(1,4), (3,262), (4,85), (6,1000), (7,144)]) (.leaf [(3,58), (4,65), (6,100), (7,12)])))
set_option maxHeartbeats 0 in
private theorem wingsShortRLRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLRRBox wingsShortRLRRProof = true := by decide +kernel

private def wingsShortRLRProof := Tree.cut 1 ⟨569,1000,6000⟩ wingsShortRLRLProof wingsShortRLRRProof
private theorem wingsShortRLR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLRBox wingsShortRLRProof = true := splitVerified (by decide) wingsShortRLRL_checked wingsShortRLRR_checked

private def wingsShortRLProof := Tree.cut 4 ⟨18,145,250⟩ wingsShortRLLProof wingsShortRLRProof
private theorem wingsShortRL_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRLBox wingsShortRLProof = true := splitVerified (by decide) wingsShortRLL_checked wingsShortRLR_checked

private def wingsShortRRBox : Nat → I := put wingsShortRBox 4 (I.right ⟨9,136,125⟩)
private def wingsShortRRProof : Tree :=(.leaf [(3,1)])
set_option maxHeartbeats 0 in
private theorem wingsShortRR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRRBox wingsShortRRProof = true := by decide +kernel

private def wingsShortRProof := Tree.cut 4 ⟨9,136,125⟩ wingsShortRLProof wingsShortRRProof
private theorem wingsShortR_checked : verify (wingsShortRows.map Row.polynomial) wingsShortRBox wingsShortRProof = true := splitVerified (by decide) wingsShortRL_checked wingsShortRR_checked

private def wingsShortProof := Tree.cut 1 ⟨69,500,3000⟩ wingsShortLProof wingsShortRProof
private theorem wingsShort_checked : verify (wingsShortRows.map Row.polynomial) wingsShortBox wingsShortProof = true := splitVerified (by decide) wingsShortL_checked wingsShortR_checked

def lowBox : Nat → I
  | 0 => ⟨18061, 22000, 500000⟩
  | 1 => ⟨69, 500, 3000⟩
  | 2 => ⟨25, 47, 50⟩
  | 3 => ⟨15, 272, 500⟩
  | 4 => ⟨9, 136, 125⟩
  | 5 => ⟨7, 100, 100⟩
  | 6 => ⟨0, 1, 2⟩
  | _ => ⟨0,0,1⟩

def low_cheapRows : List Row := [.K, .J, .U_Y, .Cp, .V, .spread, .vpair, .Gamma, .GM, .E, .ordinaryTop0, .low, .largeW, .cashY, .ordinaryTop, .cashE]
private def low_cheapLBox : Nat → I := put lowBox 1 (I.left ⟨69,500,3000⟩)
private def low_cheapLProof : Tree :=
  (.cut 2 ⟨25,47,50⟩ (.leaf [(0,1120), (2,560), (8,20000), (11,3480), (12,11)]) 
  (.cut 4 ⟨9,136,125⟩ (.leaf [(0,64000), (2,13500), (8,500000), (11,109000), (12,281)]) (.leaf [(11,1)])))
set_option maxHeartbeats 0 in
private theorem low_cheapL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapLBox low_cheapLProof = true := by decide +kernel

private def low_cheapRBox : Nat → I := put lowBox 1 (I.right ⟨69,500,3000⟩)
private def low_cheapRLBox : Nat → I := put low_cheapRBox 5 (I.left ⟨7,100,100⟩)
private def low_cheapRLLBox : Nat → I := put low_cheapRLBox 4 (I.left ⟨9,136,125⟩)
private def low_cheapRLLLBox : Nat → I := put low_cheapRLLBox 4 (I.left ⟨18,145,250⟩)
private def low_cheapRLLLLBox : Nat → I := put low_cheapRLLLBox 2 (I.left ⟨25,47,50⟩)
private def low_cheapRLLLLLBox : Nat → I := put low_cheapRLLLLBox 3 (I.left ⟨15,272,500⟩)
private def low_cheapRLLLLLProof : Tree :=
  (.cut 4 ⟨36,163,500⟩ (.leaf [(0,30), (4,22), (6,1), (8,50), (11,33)]) (.leaf [(0,68), (4,88), (7,1), (11,200)]))
set_option maxHeartbeats 0 in
private theorem low_cheapRLLLLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLLLLBox low_cheapRLLLLLProof = true := by decide +kernel

private def low_cheapRLLLLRBox : Nat → I := put low_cheapRLLLLBox 3 (I.right ⟨15,272,500⟩)
private def low_cheapRLLLLRLBox : Nat → I := put low_cheapRLLLLRBox 6 (I.left ⟨0,1,2⟩)
private def low_cheapRLLLLRLLBox : Nat → I := put low_cheapRLLLLRLBox 4 (I.left ⟨36,163,500⟩)
private def low_cheapRLLLLRLLProof : Tree :=(.leaf [(0,390), (2,50), (4,410), (6,65), (12,1)])
set_option maxHeartbeats 0 in
private theorem low_cheapRLLLLRLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLLLRLLBox low_cheapRLLLLRLLProof = true := by decide +kernel

private def low_cheapRLLLLRLRBox : Nat → I := put low_cheapRLLLLRLBox 4 (I.right ⟨36,163,500⟩)
private def low_cheapRLLLLRLRLBox : Nat → I := put low_cheapRLLLLRLRBox 1 (I.left ⟨569,1000,6000⟩)
private def low_cheapRLLLLRLRLLBox : Nat → I := put low_cheapRLLLLRLRLBox 6 (I.left ⟨0,1,4⟩)
private def low_cheapRLLLLRLRLLProof : Tree :=(.leaf [(12,1)])
set_option maxHeartbeats 0 in
private theorem low_cheapRLLLLRLRLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLLLRLRLLBox low_cheapRLLLLRLRLLProof = true := by decide +kernel

private def low_cheapRLLLLRLRLRBox : Nat → I := put low_cheapRLLLLRLRLBox 6 (I.right ⟨0,1,4⟩)
private def low_cheapRLLLLRLRLRProof : Tree :=
  (.cut 2 ⟨50,72,100⟩ (.leaf [(2,500), (6,2600), (8,10000), (11,1400), (12,7)]) 
  (.cut 3 ⟨287,544,1000⟩ 
  (.cut 6 ⟨1,2,8⟩ (.leaf [(12,1)]) 
  (.cut 3 ⟨574,831,2000⟩ 
  (.cut 4 ⟨199,326,1000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,29800), (4,34800), (11,30400), (12,93), (13,100000), (15,1900)]) 
  (.cut 1 ⟨1138,1569,12000⟩ (.leaf [(0,140), (2,55), (4,160), (11,300), (12,1)]) 
  (.cut 4 ⟨398,525,2000⟩ 
  (.cut 2 ⟨122,144,200⟩ 
  (.cut 1 ⟨2707,3138,24000⟩ (.leaf [(0,8250), (2,500), (4,10500), (11,4000), (12,21), (13,12500)]) (.leaf [(4,25000), (12,19), (13,23000)])) 
  (.cut 1 ⟨2707,3138,24000⟩ (.leaf [(0,30000), (4,32000), (11,5000), (12,47), (13,50000)]) (.leaf [(0,333000), (4,371500), (11,57000), (12,411), (13,500000)]))) (.leaf [(11,12000), (12,7), (13,50000)])))) (.leaf [(11,1)])) (.leaf [(2,65), (4,15), (6,15), (12,1)]))) (.leaf [(13,1)])))
set_option maxHeartbeats 0 in
private theorem low_cheapRLLLLRLRLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLLLRLRLRBox low_cheapRLLLLRLRLRProof = true := by decide +kernel

private def low_cheapRLLLLRLRLProof := Tree.cut 6 ⟨0,1,4⟩ low_cheapRLLLLRLRLLProof low_cheapRLLLLRLRLRProof
private theorem low_cheapRLLLLRLRL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLLLRLRLBox low_cheapRLLLLRLRLProof = true := splitVerified (by decide) low_cheapRLLLLRLRLL_checked low_cheapRLLLLRLRLR_checked

private def low_cheapRLLLLRLRRBox : Nat → I := put low_cheapRLLLLRLRBox 1 (I.right ⟨569,1000,6000⟩)
private def low_cheapRLLLLRLRRProof : Tree :=
  (.cut 6 ⟨0,1,4⟩ (.leaf [(12,1)]) 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(2,1400), (6,10000), (11,2400), (12,17)]) 
  (.cut 3 ⟨287,544,1000⟩ 
  (.cut 4 ⟨199,326,1000⟩ 
  (.cut 6 ⟨1,2,8⟩ (.leaf [(4,130), (12,1), (13,60), (14,45)]) 
  (.cut 4 ⟨398,525,2000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,7600), (4,8500), (11,2600), (12,7), (13,10000), (15,1300)]) 
  (.cut 2 ⟨122,144,200⟩ (.leaf [(4,50000), (12,33), (13,34500)]) (.leaf [(0,37), (4,41), (11,9), (13,50)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(4,4750), (6,97750), (11,102500), (12,213), (13,250000), (14,28000), (15,32500)]) (.leaf [(4,29), (11,32), (13,100), (14,8)])))) (.leaf [(6,28000), (11,16000), (12,51), (13,50000), (14,6000), (15,17000)])) (.leaf [(2,65), (12,1)]))))
set_option maxHeartbeats 0 in
private theorem low_cheapRLLLLRLRR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLLLRLRRBox low_cheapRLLLLRLRRProof = true := by decide +kernel

private def low_cheapRLLLLRLRProof := Tree.cut 1 ⟨569,1000,6000⟩ low_cheapRLLLLRLRLProof low_cheapRLLLLRLRRProof
private theorem low_cheapRLLLLRLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLLLRLRBox low_cheapRLLLLRLRProof = true := splitVerified (by decide) low_cheapRLLLLRLRL_checked low_cheapRLLLLRLRR_checked

private def low_cheapRLLLLRLProof := Tree.cut 4 ⟨36,163,500⟩ low_cheapRLLLLRLLProof low_cheapRLLLLRLRProof
private theorem low_cheapRLLLLRL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLLLRLBox low_cheapRLLLLRLProof = true := splitVerified (by decide) low_cheapRLLLLRLL_checked low_cheapRLLLLRLR_checked

private def low_cheapRLLLLRRBox : Nat → I := put low_cheapRLLLLRBox 6 (I.right ⟨0,1,2⟩)
private def low_cheapRLLLLRRProof : Tree :=
  (.cut 4 ⟨36,163,500⟩ (.leaf [(0,60), (2,22), (4,35), (6,11), (8,100), (11,62)]) (.leaf [(0,3), (2,6), (4,8), (11,20)]))
set_option maxHeartbeats 0 in
private theorem low_cheapRLLLLRR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLLLRRBox low_cheapRLLLLRRProof = true := by decide +kernel

private def low_cheapRLLLLRProof := Tree.cut 6 ⟨0,1,2⟩ low_cheapRLLLLRLProof low_cheapRLLLLRRProof
private theorem low_cheapRLLLLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLLLRBox low_cheapRLLLLRProof = true := splitVerified (by decide) low_cheapRLLLLRL_checked low_cheapRLLLLRR_checked

private def low_cheapRLLLLProof := Tree.cut 3 ⟨15,272,500⟩ low_cheapRLLLLLProof low_cheapRLLLLRProof
private theorem low_cheapRLLLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLLLBox low_cheapRLLLLProof = true := splitVerified (by decide) low_cheapRLLLLL_checked low_cheapRLLLLR_checked

private def low_cheapRLLLRBox : Nat → I := put low_cheapRLLLBox 2 (I.right ⟨25,47,50⟩)
private def low_cheapRLLLRProof : Tree :=
  (.cut 6 ⟨0,1,2⟩ 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(0,5), (11,3)]) 
  (.cut 1 ⟨569,1000,6000⟩ (.leaf [(0,450), (2,65), (11,320), (12,1)]) (.leaf [(14,1)]))) 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(0,5), (11,3)]) (.leaf [(0,20), (2,3), (11,12)])))
set_option maxHeartbeats 0 in
private theorem low_cheapRLLLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLLRBox low_cheapRLLLRProof = true := by decide +kernel

private def low_cheapRLLLProof := Tree.cut 2 ⟨25,47,50⟩ low_cheapRLLLLProof low_cheapRLLLRProof
private theorem low_cheapRLLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLLBox low_cheapRLLLProof = true := splitVerified (by decide) low_cheapRLLLL_checked low_cheapRLLLR_checked

private def low_cheapRLLRBox : Nat → I := put low_cheapRLLBox 4 (I.right ⟨18,145,250⟩)
private def low_cheapRLLRProof : Tree :=(.leaf [(2,2000), (11,16000), (12,41), (13,5500), (15,25000)])
set_option maxHeartbeats 0 in
private theorem low_cheapRLLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLRBox low_cheapRLLRProof = true := by decide +kernel

private def low_cheapRLLProof := Tree.cut 4 ⟨18,145,250⟩ low_cheapRLLLProof low_cheapRLLRProof
private theorem low_cheapRLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLLBox low_cheapRLLProof = true := splitVerified (by decide) low_cheapRLLL_checked low_cheapRLLR_checked

private def low_cheapRLRBox : Nat → I := put low_cheapRLBox 4 (I.right ⟨9,136,125⟩)
private def low_cheapRLRProof : Tree :=(.leaf [(11,1)])
set_option maxHeartbeats 0 in
private theorem low_cheapRLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLRBox low_cheapRLRProof = true := by decide +kernel

private def low_cheapRLProof := Tree.cut 4 ⟨9,136,125⟩ low_cheapRLLProof low_cheapRLRProof
private theorem low_cheapRL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRLBox low_cheapRLProof = true := splitVerified (by decide) low_cheapRLL_checked low_cheapRLR_checked

private def low_cheapRRBox : Nat → I := put low_cheapRBox 5 (I.right ⟨7,100,100⟩)
private def low_cheapRRLBox : Nat → I := put low_cheapRRBox 1 (I.left ⟨569,1000,6000⟩)
private def low_cheapRRLLBox : Nat → I := put low_cheapRRLBox 4 (I.left ⟨9,136,125⟩)
private def low_cheapRRLLLBox : Nat → I := put low_cheapRRLLBox 4 (I.left ⟨18,145,250⟩)
private def low_cheapRRLLLLBox : Nat → I := put low_cheapRRLLLBox 6 (I.left ⟨0,1,2⟩)
private def low_cheapRRLLLLLBox : Nat → I := put low_cheapRRLLLLBox 2 (I.left ⟨25,47,50⟩)
private def low_cheapRRLLLLLLBox : Nat → I := put low_cheapRRLLLLLBox 3 (I.left ⟨15,272,500⟩)
private def low_cheapRRLLLLLLProof : Tree :=(.leaf [(0,28), (4,13), (8,100), (11,44)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRLLLLLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLLBox low_cheapRRLLLLLLProof = true := by decide +kernel

private def low_cheapRRLLLLLRBox : Nat → I := put low_cheapRRLLLLLBox 3 (I.right ⟨15,272,500⟩)
private def low_cheapRRLLLLLRLBox : Nat → I := put low_cheapRRLLLLLRBox 4 (I.left ⟨36,163,500⟩)
private def low_cheapRRLLLLLRLProof : Tree :=(.leaf [(0,500), (2,45), (4,495), (8,385), (12,1)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRLLLLLRL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLRLBox low_cheapRRLLLLLRLProof = true := by decide +kernel

private def low_cheapRRLLLLLRRBox : Nat → I := put low_cheapRRLLLLLRBox 4 (I.right ⟨36,163,500⟩)
private def low_cheapRRLLLLLRRLBox : Nat → I := put low_cheapRRLLLLLRRBox 2 (I.left ⟨50,72,100⟩)
private def low_cheapRRLLLLLRRLProof : Tree :=(.leaf [(2,4500), (6,29500), (8,50000), (11,12000), (12,81)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRLLLLLRRL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLRRLBox low_cheapRRLLLLLRRLProof = true := by decide +kernel

private def low_cheapRRLLLLLRRRBox : Nat → I := put low_cheapRRLLLLLRRBox 2 (I.right ⟨50,72,100⟩)
private def low_cheapRRLLLLLRRRLBox : Nat → I := put low_cheapRRLLLLLRRRBox 6 (I.left ⟨0,1,4⟩)
private def low_cheapRRLLLLLRRRLProof : Tree :=(.leaf [(12,1)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRLLLLLRRRL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLRRRLBox low_cheapRRLLLLLRRRLProof = true := by decide +kernel

private def low_cheapRRLLLLLRRRRBox : Nat → I := put low_cheapRRLLLLLRRRBox 6 (I.right ⟨0,1,4⟩)
private def low_cheapRRLLLLLRRRRLBox : Nat → I := put low_cheapRRLLLLLRRRRBox 3 (I.left ⟨287,544,1000⟩)
private def low_cheapRRLLLLLRRRRLLBox : Nat → I := put low_cheapRRLLLLLRRRRLBox 6 (I.left ⟨1,2,8⟩)
private def low_cheapRRLLLLLRRRRLLProof : Tree :=(.leaf [(12,1)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRLLLLLRRRRLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLRRRRLLBox low_cheapRRLLLLLRRRRLLProof = true := by decide +kernel

private def low_cheapRRLLLLLRRRRLRBox : Nat → I := put low_cheapRRLLLLLRRRRLBox 6 (I.right ⟨1,2,8⟩)
private def low_cheapRRLLLLLRRRRLRLBox : Nat → I := put low_cheapRRLLLLLRRRRLRBox 5 (I.left ⟨107,200,200⟩)
private def low_cheapRRLLLLLRRRRLRLProof : Tree :=
  (.cut 4 ⟨199,326,1000⟩ 
  (.cut 3 ⟨574,831,2000⟩ 
  (.cut 1 ⟨1138,1569,12000⟩ (.leaf [(0,150), (2,55), (4,165), (9,5), (11,300), (12,1)]) 
  (.cut 4 ⟨398,525,2000⟩ 
  (.cut 2 ⟨122,144,200⟩ 
  (.cut 1 ⟨2707,3138,24000⟩ (.leaf [(2,60), (4,345), (11,270), (12,1)]) 
  (.cut 3 ⟨1148,1405,4000⟩ (.leaf [(2,750), (4,12500), (11,3750), (12,11), (13,5000)]) (.leaf [(2,2000), (4,50000), (12,19), (13,34500)]))) 
  (.cut 4 ⟨796,923,4000⟩ (.leaf [(0,1)]) 
  (.cut 5 ⟨214,307,400⟩ (.leaf [(0,48), (2,2), (4,53), (11,16), (13,100)]) (.leaf [(0,594), (2,47), (4,657), (11,196), (13,1000)])))) (.leaf [(13,1)]))) (.leaf [(2,120), (12,1)])) (.leaf [(13,1)]))
set_option maxHeartbeats 0 in
private theorem low_cheapRRLLLLLRRRRLRL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLRRRRLRLBox low_cheapRRLLLLLRRRRLRLProof = true := by decide +kernel

private def low_cheapRRLLLLLRRRRLRRBox : Nat → I := put low_cheapRRLLLLLRRRRLRBox 5 (I.right ⟨107,200,200⟩)
private def low_cheapRRLLLLLRRRRLRRProof : Tree :=
  (.cut 1 ⟨1138,1569,12000⟩ (.leaf [(1,110), (12,1)]) 
  (.cut 4 ⟨199,326,1000⟩ 
  (.cut 2 ⟨122,144,200⟩ 
  (.cut 4 ⟨398,525,2000⟩ (.leaf [(0,6550), (2,313), (4,10000), (11,292), (13,8245), (15,3640)]) (.leaf [(15,1)])) 
  (.cut 4 ⟨398,525,2000⟩ (.leaf [(0,70), (2,2), (4,47), (11,5), (13,50), (15,22)]) (.leaf [(15,1)]))) (.leaf [(13,1)])))
set_option maxHeartbeats 0 in
private theorem low_cheapRRLLLLLRRRRLRR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLRRRRLRRBox low_cheapRRLLLLLRRRRLRRProof = true := by decide +kernel

private def low_cheapRRLLLLLRRRRLRProof := Tree.cut 5 ⟨107,200,200⟩ low_cheapRRLLLLLRRRRLRLProof low_cheapRRLLLLLRRRRLRRProof
private theorem low_cheapRRLLLLLRRRRLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLRRRRLRBox low_cheapRRLLLLLRRRRLRProof = true := splitVerified (by decide) low_cheapRRLLLLLRRRRLRL_checked low_cheapRRLLLLLRRRRLRR_checked

private def low_cheapRRLLLLLRRRRLProof := Tree.cut 6 ⟨1,2,8⟩ low_cheapRRLLLLLRRRRLLProof low_cheapRRLLLLLRRRRLRProof
private theorem low_cheapRRLLLLLRRRRL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLRRRRLBox low_cheapRRLLLLLRRRRLProof = true := splitVerified (by decide) low_cheapRRLLLLLRRRRLL_checked low_cheapRRLLLLLRRRRLR_checked

private def low_cheapRRLLLLLRRRRRBox : Nat → I := put low_cheapRRLLLLLRRRRBox 3 (I.right ⟨287,544,1000⟩)
private def low_cheapRRLLLLLRRRRRProof : Tree :=(.leaf [(2,85), (12,1)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRLLLLLRRRRR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLRRRRRBox low_cheapRRLLLLLRRRRRProof = true := by decide +kernel

private def low_cheapRRLLLLLRRRRProof := Tree.cut 3 ⟨287,544,1000⟩ low_cheapRRLLLLLRRRRLProof low_cheapRRLLLLLRRRRRProof
private theorem low_cheapRRLLLLLRRRR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLRRRRBox low_cheapRRLLLLLRRRRProof = true := splitVerified (by decide) low_cheapRRLLLLLRRRRL_checked low_cheapRRLLLLLRRRRR_checked

private def low_cheapRRLLLLLRRRProof := Tree.cut 6 ⟨0,1,4⟩ low_cheapRRLLLLLRRRLProof low_cheapRRLLLLLRRRRProof
private theorem low_cheapRRLLLLLRRR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLRRRBox low_cheapRRLLLLLRRRProof = true := splitVerified (by decide) low_cheapRRLLLLLRRRL_checked low_cheapRRLLLLLRRRR_checked

private def low_cheapRRLLLLLRRProof := Tree.cut 2 ⟨50,72,100⟩ low_cheapRRLLLLLRRLProof low_cheapRRLLLLLRRRProof
private theorem low_cheapRRLLLLLRR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLRRBox low_cheapRRLLLLLRRProof = true := splitVerified (by decide) low_cheapRRLLLLLRRL_checked low_cheapRRLLLLLRRR_checked

private def low_cheapRRLLLLLRProof := Tree.cut 4 ⟨36,163,500⟩ low_cheapRRLLLLLRLProof low_cheapRRLLLLLRRProof
private theorem low_cheapRRLLLLLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLRBox low_cheapRRLLLLLRProof = true := splitVerified (by decide) low_cheapRRLLLLLRL_checked low_cheapRRLLLLLRR_checked

private def low_cheapRRLLLLLProof := Tree.cut 3 ⟨15,272,500⟩ low_cheapRRLLLLLLProof low_cheapRRLLLLLRProof
private theorem low_cheapRRLLLLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLLBox low_cheapRRLLLLLProof = true := splitVerified (by decide) low_cheapRRLLLLLL_checked low_cheapRRLLLLLR_checked

private def low_cheapRRLLLLRBox : Nat → I := put low_cheapRRLLLLBox 2 (I.right ⟨25,47,50⟩)
private def low_cheapRRLLLLRProof : Tree :=(.leaf [(0,704), (2,99), (11,504), (12,2)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRLLLLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLRBox low_cheapRRLLLLRProof = true := by decide +kernel

private def low_cheapRRLLLLProof := Tree.cut 2 ⟨25,47,50⟩ low_cheapRRLLLLLProof low_cheapRRLLLLRProof
private theorem low_cheapRRLLLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLLBox low_cheapRRLLLLProof = true := splitVerified (by decide) low_cheapRRLLLLL_checked low_cheapRRLLLLR_checked

private def low_cheapRRLLLRBox : Nat → I := put low_cheapRRLLLBox 6 (I.right ⟨0,1,2⟩)
private def low_cheapRRLLLRProof : Tree :=
  (.cut 3 ⟨15,272,500⟩ (.leaf [(0,32), (4,17), (8,100), (11,50)]) (.leaf [(0,160), (2,62), (4,83), (8,500), (11,247)]))
set_option maxHeartbeats 0 in
private theorem low_cheapRRLLLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLRBox low_cheapRRLLLRProof = true := by decide +kernel

private def low_cheapRRLLLProof := Tree.cut 6 ⟨0,1,2⟩ low_cheapRRLLLLProof low_cheapRRLLLRProof
private theorem low_cheapRRLLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLLBox low_cheapRRLLLProof = true := splitVerified (by decide) low_cheapRRLLLL_checked low_cheapRRLLLR_checked

private def low_cheapRRLLRBox : Nat → I := put low_cheapRRLLBox 4 (I.right ⟨18,145,250⟩)
private def low_cheapRRLLRProof : Tree :=(.leaf [(5,7125), (11,3500), (12,4), (15,12500)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRLLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLRBox low_cheapRRLLRProof = true := by decide +kernel

private def low_cheapRRLLProof := Tree.cut 4 ⟨18,145,250⟩ low_cheapRRLLLProof low_cheapRRLLRProof
private theorem low_cheapRRLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLLBox low_cheapRRLLProof = true := splitVerified (by decide) low_cheapRRLLL_checked low_cheapRRLLR_checked

private def low_cheapRRLRBox : Nat → I := put low_cheapRRLBox 4 (I.right ⟨9,136,125⟩)
private def low_cheapRRLRProof : Tree :=(.leaf [(3,1)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLRBox low_cheapRRLRProof = true := by decide +kernel

private def low_cheapRRLProof := Tree.cut 4 ⟨9,136,125⟩ low_cheapRRLLProof low_cheapRRLRProof
private theorem low_cheapRRL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRLBox low_cheapRRLProof = true := splitVerified (by decide) low_cheapRRLL_checked low_cheapRRLR_checked

private def low_cheapRRRBox : Nat → I := put low_cheapRRBox 1 (I.right ⟨569,1000,6000⟩)
private def low_cheapRRRLBox : Nat → I := put low_cheapRRRBox 4 (I.left ⟨9,136,125⟩)
private def low_cheapRRRLLBox : Nat → I := put low_cheapRRRLBox 4 (I.left ⟨18,145,250⟩)
private def low_cheapRRRLLLBox : Nat → I := put low_cheapRRRLLBox 2 (I.left ⟨25,47,50⟩)
private def low_cheapRRRLLLLBox : Nat → I := put low_cheapRRRLLLBox 3 (I.left ⟨15,272,500⟩)
private def low_cheapRRRLLLLProof : Tree :=(.leaf [(0,47), (4,50), (11,59)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRRLLLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLLLLBox low_cheapRRRLLLLProof = true := by decide +kernel

private def low_cheapRRRLLLRBox : Nat → I := put low_cheapRRRLLLBox 3 (I.right ⟨15,272,500⟩)
private def low_cheapRRRLLLRLBox : Nat → I := put low_cheapRRRLLLRBox 6 (I.left ⟨0,1,2⟩)
private def low_cheapRRRLLLRLLBox : Nat → I := put low_cheapRRRLLLRLBox 4 (I.left ⟨36,163,500⟩)
private def low_cheapRRRLLLRLLProof : Tree :=(.leaf [(0,24500), (2,2500), (4,25000), (12,37)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRRLLLRLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLLLRLLBox low_cheapRRRLLLRLLProof = true := by decide +kernel

private def low_cheapRRRLLLRLRBox : Nat → I := put low_cheapRRRLLLRLBox 4 (I.right ⟨36,163,500⟩)
private def low_cheapRRRLLLRLRLBox : Nat → I := put low_cheapRRRLLLRLRBox 4 (I.left ⟨199,326,1000⟩)
private def low_cheapRRRLLLRLRLLBox : Nat → I := put low_cheapRRRLLLRLRLBox 5 (I.left ⟨107,200,200⟩)
private def low_cheapRRRLLLRLRLLProof : Tree :=
  (.cut 6 ⟨0,1,4⟩ (.leaf [(12,1)]) 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(2,3000), (6,50000), (12,17), (13,7500)]) 
  (.cut 4 ⟨398,525,2000⟩ 
  (.cut 2 ⟨122,144,200⟩ (.leaf [(2,4600), (4,100000), (12,73), (13,38200)]) 
  (.cut 3 ⟨287,544,1000⟩ 
  (.cut 6 ⟨1,2,8⟩ (.leaf [(4,110), (12,1), (14,60)]) 
  (.cut 3 ⟨574,831,2000⟩ (.leaf [(0,420), (2,8), (4,473), (13,500)]) (.leaf [(2,80), (4,125), (12,1), (14,60)]))) (.leaf [(2,100), (12,1)]))) 
  (.cut 6 ⟨1,2,8⟩ (.leaf [(6,38500), (12,49), (13,50000), (14,6500)]) (.leaf [(2,15), (4,336), (11,80), (13,1000), (14,94)])))))
set_option maxHeartbeats 0 in
private theorem low_cheapRRRLLLRLRLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLLLRLRLLBox low_cheapRRRLLLRLRLLProof = true := by decide +kernel

private def low_cheapRRRLLLRLRLRBox : Nat → I := put low_cheapRRRLLLRLRLBox 5 (I.right ⟨107,200,200⟩)
private def low_cheapRRRLLLRLRLRProof : Tree :=
  (.cut 2 ⟨50,72,100⟩ (.leaf [(2,875), (6,12500), (12,7), (13,3375)]) 
  (.cut 6 ⟨0,1,4⟩ (.leaf [(12,1)]) 
  (.cut 4 ⟨398,525,2000⟩ 
  (.cut 3 ⟨287,544,1000⟩ (.leaf [(0,93196), (2,3067), (4,100000), (6,17925), (13,70125), (14,2568), (15,43322)]) (.leaf [(2,110), (12,1)])) (.leaf [(2,2), (4,50), (10,21), (11,12), (13,100), (15,61)]))))
set_option maxHeartbeats 0 in
private theorem low_cheapRRRLLLRLRLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLLLRLRLRBox low_cheapRRRLLLRLRLRProof = true := by decide +kernel

private def low_cheapRRRLLLRLRLProof := Tree.cut 5 ⟨107,200,200⟩ low_cheapRRRLLLRLRLLProof low_cheapRRRLLLRLRLRProof
private theorem low_cheapRRRLLLRLRL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLLLRLRLBox low_cheapRRRLLLRLRLProof = true := splitVerified (by decide) low_cheapRRRLLLRLRLL_checked low_cheapRRRLLLRLRLR_checked

private def low_cheapRRRLLLRLRRBox : Nat → I := put low_cheapRRRLLLRLRBox 4 (I.right ⟨199,326,1000⟩)
private def low_cheapRRRLLLRLRRProof : Tree :=(.leaf [(6,4625), (10,1000), (11,1000), (12,6), (13,12500), (14,250), (15,3375)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRRLLLRLRR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLLLRLRRBox low_cheapRRRLLLRLRRProof = true := by decide +kernel

private def low_cheapRRRLLLRLRProof := Tree.cut 4 ⟨199,326,1000⟩ low_cheapRRRLLLRLRLProof low_cheapRRRLLLRLRRProof
private theorem low_cheapRRRLLLRLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLLLRLRBox low_cheapRRRLLLRLRProof = true := splitVerified (by decide) low_cheapRRRLLLRLRL_checked low_cheapRRRLLLRLRR_checked

private def low_cheapRRRLLLRLProof := Tree.cut 4 ⟨36,163,500⟩ low_cheapRRRLLLRLLProof low_cheapRRRLLLRLRProof
private theorem low_cheapRRRLLLRL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLLLRLBox low_cheapRRRLLLRLProof = true := splitVerified (by decide) low_cheapRRRLLLRLL_checked low_cheapRRRLLLRLR_checked

private def low_cheapRRRLLLRRBox : Nat → I := put low_cheapRRRLLLRBox 6 (I.right ⟨0,1,2⟩)
private def low_cheapRRRLLLRRProof : Tree :=(.leaf [(0,104), (2,65), (4,99), (6,100), (11,174), (14,32)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRRLLLRR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLLLRRBox low_cheapRRRLLLRRProof = true := by decide +kernel

private def low_cheapRRRLLLRProof := Tree.cut 6 ⟨0,1,2⟩ low_cheapRRRLLLRLProof low_cheapRRRLLLRRProof
private theorem low_cheapRRRLLLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLLLRBox low_cheapRRRLLLRProof = true := splitVerified (by decide) low_cheapRRRLLLRL_checked low_cheapRRRLLLRR_checked

private def low_cheapRRRLLLProof := Tree.cut 3 ⟨15,272,500⟩ low_cheapRRRLLLLProof low_cheapRRRLLLRProof
private theorem low_cheapRRRLLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLLLBox low_cheapRRRLLLProof = true := splitVerified (by decide) low_cheapRRRLLLL_checked low_cheapRRRLLLR_checked

private def low_cheapRRRLLRBox : Nat → I := put low_cheapRRRLLBox 2 (I.right ⟨25,47,50⟩)
private def low_cheapRRRLLRProof : Tree :=(.leaf [(0,1625), (11,1125), (12,2), (14,6250)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRRLLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLLRBox low_cheapRRRLLRProof = true := by decide +kernel

private def low_cheapRRRLLProof := Tree.cut 2 ⟨25,47,50⟩ low_cheapRRRLLLProof low_cheapRRRLLRProof
private theorem low_cheapRRRLL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLLBox low_cheapRRRLLProof = true := splitVerified (by decide) low_cheapRRRLLL_checked low_cheapRRRLLR_checked

private def low_cheapRRRLRBox : Nat → I := put low_cheapRRRLBox 4 (I.right ⟨18,145,250⟩)
private def low_cheapRRRLRProof : Tree :=(.leaf [(10,50), (11,900), (12,3), (14,100), (15,5000)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRRLR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLRBox low_cheapRRRLRProof = true := by decide +kernel

private def low_cheapRRRLProof := Tree.cut 4 ⟨18,145,250⟩ low_cheapRRRLLProof low_cheapRRRLRProof
private theorem low_cheapRRRL_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRLBox low_cheapRRRLProof = true := splitVerified (by decide) low_cheapRRRLL_checked low_cheapRRRLR_checked

private def low_cheapRRRRBox : Nat → I := put low_cheapRRRBox 4 (I.right ⟨9,136,125⟩)
private def low_cheapRRRRProof : Tree :=(.leaf [(3,1)])
set_option maxHeartbeats 0 in
private theorem low_cheapRRRR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRRBox low_cheapRRRRProof = true := by decide +kernel

private def low_cheapRRRProof := Tree.cut 4 ⟨9,136,125⟩ low_cheapRRRLProof low_cheapRRRRProof
private theorem low_cheapRRR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRRBox low_cheapRRRProof = true := splitVerified (by decide) low_cheapRRRL_checked low_cheapRRRR_checked

private def low_cheapRRProof := Tree.cut 1 ⟨569,1000,6000⟩ low_cheapRRLProof low_cheapRRRProof
private theorem low_cheapRR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRRBox low_cheapRRProof = true := splitVerified (by decide) low_cheapRRL_checked low_cheapRRR_checked

private def low_cheapRProof := Tree.cut 5 ⟨7,100,100⟩ low_cheapRLProof low_cheapRRProof
private theorem low_cheapR_checked : verify (low_cheapRows.map Row.polynomial) low_cheapRBox low_cheapRProof = true := splitVerified (by decide) low_cheapRL_checked low_cheapRR_checked

private def low_cheapProof := Tree.cut 1 ⟨69,500,3000⟩ low_cheapLProof low_cheapRProof
private theorem low_cheap_checked : verify (low_cheapRows.map Row.polynomial) lowBox low_cheapProof = true := splitVerified (by decide) low_cheapL_checked low_cheapR_checked

def low_notCheapRows : List Row := [.K, .P_e, .V, .vpair, .GM, .low, .largeW, .missingWeak]
private def low_notCheapProof : Tree :=
  (.cut 4 ⟨9,136,125⟩ 
  (.cut 4 ⟨18,145,250⟩ 
  (.cut 1 ⟨69,500,3000⟩ (.leaf [(0,1250), (4,6250), (5,2125), (6,9), (7,375)]) 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(0,45250), (1,10750), (2,20750), (3,5625), (4,125000), (5,36000), (6,64), (7,5375)]) (.leaf [(0,23000), (1,14000), (2,15500), (4,50000), (6,89), (7,7000)]))) (.leaf [(1,11000), (4,50000), (5,30000), (6,79), (7,6000)])) (.leaf [(5,1)]))
set_option maxHeartbeats 0 in
private theorem low_notCheap_checked : verify (low_notCheapRows.map Row.polynomial) lowBox low_notCheapProof = true := by decide +kernel

def stripBox : Nat → I
  | 0 => ⟨18061, 19700, 500000⟩
  | 1 => ⟨69, 500, 3000⟩
  | 2 => ⟨25, 47, 50⟩
  | 3 => ⟨15, 272, 500⟩
  | 4 => ⟨9, 136, 125⟩
  | 5 => ⟨7, 100, 100⟩
  | 6 => ⟨0, 1, 2⟩
  | _ => ⟨0,0,1⟩

def tinyTRows : List Row := [.K, .P_e, .U_Y, .Cp, .Quad, .bbase, .V, .spread, .vpair, .chord, .GM, .E, .markedF, .markedH, .rawH, .stripLo, .tinyT]
private def tinyTLBox : Nat → I := put stripBox 1 (I.left ⟨69,500,3000⟩)
private def tinyTLProof : Tree :=(.leaf [(11,10000), (16,57)])
set_option maxHeartbeats 0 in
private theorem tinyTL_checked : verify (tinyTRows.map Row.polynomial) tinyTLBox tinyTLProof = true := by decide +kernel

private def tinyTRBox : Nat → I := put stripBox 1 (I.right ⟨69,500,3000⟩)
private def tinyTRLBox : Nat → I := put tinyTRBox 1 (I.left ⟨569,1000,6000⟩)
private def tinyTRLProof : Tree :=
  (.cut 4 ⟨9,136,125⟩ 
  (.cut 4 ⟨18,145,250⟩ (.leaf [(2,50), (4,200), (5,375), (7,300), (11,5625), (13,25000), (16,39)]) 
  (.cut 6 ⟨0,1,2⟩ 
  (.cut 4 ⟨163,290,500⟩ 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(8,150), (10,5000), (16,3)]) (.leaf [(2,75), (4,725), (5,1450), (13,25000), (16,7)])) (.leaf [(3,29), (4,100), (5,34)])) (.leaf [(2,20), (4,40), (5,120), (10,120), (14,2000), (16,1)]))) (.leaf [(1,11), (3,50)]))
set_option maxHeartbeats 0 in
private theorem tinyTRL_checked : verify (tinyTRows.map Row.polynomial) tinyTRLBox tinyTRLProof = true := by decide +kernel

private def tinyTRRBox : Nat → I := put tinyTRBox 1 (I.right ⟨569,1000,6000⟩)
private def tinyTRRLBox : Nat → I := put tinyTRRBox 4 (I.left ⟨9,136,125⟩)
private def tinyTRRLLBox : Nat → I := put tinyTRRLBox 4 (I.left ⟨18,145,250⟩)
private def tinyTRRLLLBox : Nat → I := put tinyTRRLLBox 4 (I.left ⟨36,163,500⟩)
private def tinyTRRLLLLBox : Nat → I := put tinyTRRLLLBox 5 (I.left ⟨7,100,100⟩)
private def tinyTRRLLLLLBox : Nat → I := put tinyTRRLLLLBox 1 (I.left ⟨1569,2000,12000⟩)
private def tinyTRRLLLLLLBox : Nat → I := put tinyTRRLLLLLBox 4 (I.left ⟨72,199,1000⟩)
private def tinyTRRLLLLLLProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem tinyTRRLLLLLL_checked : verify (tinyTRows.map Row.polynomial) tinyTRRLLLLLLBox tinyTRRLLLLLLProof = true := by decide +kernel

private def tinyTRRLLLLLRBox : Nat → I := put tinyTRRLLLLLBox 4 (I.right ⟨72,199,1000⟩)
private def tinyTRRLLLLLRLBox : Nat → I := put tinyTRRLLLLLRBox 5 (I.left ⟨14,107,200⟩)
private def tinyTRRLLLLLRLProof : Tree :=
  (.cut 4 ⟨271,398,2000⟩ 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(6,10000), (16,7)]) (.leaf [(2,450), (6,5000), (10,2800), (11,200), (15,9), (16,5)])) 
  (.cut 1 ⟨3138,3569,24000⟩ 
  (.cut 5 ⟨28,121,400⟩ 
  (.cut 2 ⟨25,47,50⟩ 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(6,1)]) (.leaf [(5,91000), (6,35400), (8,100000), (11,37100), (15,28), (16,223)])) (.leaf [(16,1)])) 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(6,10000), (16,7)]) (.leaf [(2,50), (5,2500), (6,1800), (8,1725), (11,325), (16,4)]))) 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(6,10000), (16,7)]) (.leaf [(2,83900), (4,14500), (5,128300), (6,1000000), (8,92100), (15,1634), (16,891)]))))
set_option maxHeartbeats 0 in
private theorem tinyTRRLLLLLRL_checked : verify (tinyTRows.map Row.polynomial) tinyTRRLLLLLRLBox tinyTRRLLLLLRLProof = true := by decide +kernel

private def tinyTRRLLLLLRRBox : Nat → I := put tinyTRRLLLLLRBox 5 (I.right ⟨14,107,200⟩)
private def tinyTRRLLLLLRRProof : Tree :=
  (.cut 4 ⟨271,398,2000⟩ 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(6,10000), (16,7)]) (.leaf [(2,450), (6,5000), (10,2800), (11,200), (15,9), (16,5)])) 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(6,10000), (16,7)]) (.leaf [(2,800), (5,7500), (6,10000), (7,1900), (8,9500), (11,1700), (16,21)])))
set_option maxHeartbeats 0 in
private theorem tinyTRRLLLLLRR_checked : verify (tinyTRows.map Row.polynomial) tinyTRRLLLLLRRBox tinyTRRLLLLLRRProof = true := by decide +kernel

private def tinyTRRLLLLLRProof := Tree.cut 5 ⟨14,107,200⟩ tinyTRRLLLLLRLProof tinyTRRLLLLLRRProof
private theorem tinyTRRLLLLLR_checked : verify (tinyTRows.map Row.polynomial) tinyTRRLLLLLRBox tinyTRRLLLLLRProof = true := splitVerified (by decide) tinyTRRLLLLLRL_checked tinyTRRLLLLLRR_checked

private def tinyTRRLLLLLProof := Tree.cut 4 ⟨72,199,1000⟩ tinyTRRLLLLLLProof tinyTRRLLLLLRProof
private theorem tinyTRRLLLLL_checked : verify (tinyTRows.map Row.polynomial) tinyTRRLLLLLBox tinyTRRLLLLLProof = true := splitVerified (by decide) tinyTRRLLLLLL_checked tinyTRRLLLLLR_checked

private def tinyTRRLLLLRBox : Nat → I := put tinyTRRLLLLBox 1 (I.right ⟨1569,2000,12000⟩)
private def tinyTRRLLLLRProof : Tree :=(.leaf [(0,1400), (9,10000), (16,63)])
set_option maxHeartbeats 0 in
private theorem tinyTRRLLLLR_checked : verify (tinyTRows.map Row.polynomial) tinyTRRLLLLRBox tinyTRRLLLLRProof = true := by decide +kernel

private def tinyTRRLLLLProof := Tree.cut 1 ⟨1569,2000,12000⟩ tinyTRRLLLLLProof tinyTRRLLLLRProof
private theorem tinyTRRLLLL_checked : verify (tinyTRows.map Row.polynomial) tinyTRRLLLLBox tinyTRRLLLLProof = true := splitVerified (by decide) tinyTRRLLLLL_checked tinyTRRLLLLR_checked

private def tinyTRRLLLRBox : Nat → I := put tinyTRRLLLBox 5 (I.right ⟨7,100,100⟩)
private def tinyTRRLLLRProof : Tree :=
  (.cut 1 ⟨1569,2000,12000⟩ 
  (.cut 4 ⟨72,199,1000⟩ (.leaf [(0,1)]) 
  (.cut 5 ⟨107,200,200⟩ 
  (.cut 4 ⟨271,398,2000⟩ 
  (.cut 2 ⟨25,47,50⟩ 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(6,1)]) (.leaf [(2,900), (6,10000), (10,5600), (11,400), (15,18), (16,9)])) (.leaf [(16,1)])) (.leaf [(2,5200), (5,22600), (6,100000), (7,22600), (8,48800), (9,2500), (16,147)])) 
  (.cut 4 ⟨271,398,2000⟩ 
  (.cut 2 ⟨25,47,50⟩ 
  (.cut 5 ⟨307,400,400⟩ 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(6,1)]) (.leaf [(2,900), (6,10000), (10,5600), (11,400), (15,18), (16,9)])) 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(6,1)]) (.leaf [(2,29600), (5,18000), (6,173100), (7,18000), (8,39000), (10,1000000), (11,6800), (15,484), (16,305)]))) (.leaf [(16,1)])) (.leaf [(2,6600), (5,21900), (6,100000), (7,23300), (8,45500), (9,2500), (16,141)])))) (.leaf [(0,1400), (9,10000), (16,63)]))
set_option maxHeartbeats 0 in
private theorem tinyTRRLLLR_checked : verify (tinyTRows.map Row.polynomial) tinyTRRLLLRBox tinyTRRLLLRProof = true := by decide +kernel

private def tinyTRRLLLProof := Tree.cut 5 ⟨7,100,100⟩ tinyTRRLLLLProof tinyTRRLLLRProof
private theorem tinyTRRLLL_checked : verify (tinyTRows.map Row.polynomial) tinyTRRLLLBox tinyTRRLLLProof = true := splitVerified (by decide) tinyTRRLLLL_checked tinyTRRLLLR_checked

private def tinyTRRLLRBox : Nat → I := put tinyTRRLLBox 4 (I.right ⟨36,163,500⟩)
private def tinyTRRLLRProof : Tree :=
  (.cut 4 ⟨199,326,1000⟩ 
  (.cut 1 ⟨1569,2000,12000⟩ 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(8,5000), (16,7)]) 
  (.cut 4 ⟨398,525,2000⟩ 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 3 ⟨287,544,1000⟩ (.leaf [(8,10000), (16,13)]) (.leaf [(2,10500), (4,15100), (5,74900), (6,116200), (7,62400), (12,1000000), (13,517900), (16,279)])) (.leaf [(2,175), (5,500), (6,2500), (7,1125), (8,800), (16,3)])) (.leaf [(2,64500), (4,142700), (5,299700), (6,382500), (7,384900), (13,10000000), (16,3187)]))) (.leaf [(9,10000), (16,61)])) 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(1,200), (4,2200), (8,10000), (16,19)]) (.leaf [(2,18300), (4,63250), (5,89975), (6,194525), (7,106600), (13,2500000), (16,1163)])))
set_option maxHeartbeats 0 in
private theorem tinyTRRLLR_checked : verify (tinyTRows.map Row.polynomial) tinyTRRLLRBox tinyTRRLLRProof = true := by decide +kernel

private def tinyTRRLLProof := Tree.cut 4 ⟨36,163,500⟩ tinyTRRLLLProof tinyTRRLLRProof
private theorem tinyTRRLL_checked : verify (tinyTRows.map Row.polynomial) tinyTRRLLBox tinyTRRLLProof = true := splitVerified (by decide) tinyTRRLLL_checked tinyTRRLLR_checked

private def tinyTRRLRBox : Nat → I := put tinyTRRLBox 4 (I.right ⟨18,145,250⟩)
private def tinyTRRLRProof : Tree :=
  (.cut 6 ⟨0,1,2⟩ 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(1,10), (4,115), (8,500), (16,1)]) (.leaf [(2,300), (4,2300), (5,4300), (8,10000), (16,13)])) (.leaf [(1,400), (2,1500), (4,1200), (5,1900), (8,3400), (9,900), (14,100000), (16,79)]))
set_option maxHeartbeats 0 in
private theorem tinyTRRLR_checked : verify (tinyTRows.map Row.polynomial) tinyTRRLRBox tinyTRRLRProof = true := by decide +kernel

private def tinyTRRLProof := Tree.cut 4 ⟨18,145,250⟩ tinyTRRLLProof tinyTRRLRProof
private theorem tinyTRRL_checked : verify (tinyTRows.map Row.polynomial) tinyTRRLBox tinyTRRLProof = true := splitVerified (by decide) tinyTRRLL_checked tinyTRRLR_checked

private def tinyTRRRBox : Nat → I := put tinyTRRBox 4 (I.right ⟨9,136,125⟩)
private def tinyTRRRProof : Tree :=(.leaf [(1,2800), (3,10000), (4,1300), (16,1)])
set_option maxHeartbeats 0 in
private theorem tinyTRRR_checked : verify (tinyTRows.map Row.polynomial) tinyTRRRBox tinyTRRRProof = true := by decide +kernel

private def tinyTRRProof := Tree.cut 4 ⟨9,136,125⟩ tinyTRRLProof tinyTRRRProof
private theorem tinyTRR_checked : verify (tinyTRows.map Row.polynomial) tinyTRRBox tinyTRRProof = true := splitVerified (by decide) tinyTRRL_checked tinyTRRR_checked

private def tinyTRProof := Tree.cut 1 ⟨569,1000,6000⟩ tinyTRLProof tinyTRRProof
private theorem tinyTR_checked : verify (tinyTRows.map Row.polynomial) tinyTRBox tinyTRProof = true := splitVerified (by decide) tinyTRL_checked tinyTRR_checked

private def tinyTProof := Tree.cut 1 ⟨69,500,3000⟩ tinyTLProof tinyTRProof
private theorem tinyT_checked : verify (tinyTRows.map Row.polynomial) stripBox tinyTProof = true := splitVerified (by decide) tinyTL_checked tinyTR_checked

def smallHRows : List Row := [.sep, .P_e, .U_Y, .Cp, .Quad, .bbase, .V, .spread, .vpair, .chord, .GM, .E, .markedF, .markedH, .rawH, .stripLo, .stripHi, .smallH]
private def smallHLBox : Nat → I := put stripBox 1 (I.left ⟨69,500,3000⟩)
private def smallHLProof : Tree :=
  (.cut 4 ⟨9,136,125⟩ 
  (.cut 2 ⟨25,47,50⟩ (.leaf [(1,52), (2,12), (3,160), (4,156), (5,109), (10,1000), (11,660), (17,294)]) (.leaf [(17,1)])) (.leaf [(3,1)]))
set_option maxHeartbeats 0 in
private theorem smallHL_checked : verify (smallHRows.map Row.polynomial) smallHLBox smallHLProof = true := by decide +kernel

private def smallHRBox : Nat → I := put stripBox 1 (I.right ⟨69,500,3000⟩)
private def smallHRLBox : Nat → I := put smallHRBox 4 (I.left ⟨9,136,125⟩)
private def smallHRLLBox : Nat → I := put smallHRLBox 2 (I.left ⟨25,47,50⟩)
private def smallHRLLLBox : Nat → I := put smallHRLLBox 4 (I.left ⟨18,145,250⟩)
private def smallHRLLLLBox : Nat → I := put smallHRLLLBox 2 (I.left ⟨50,72,100⟩)
private def smallHRLLLLLBox : Nat → I := put smallHRLLLLBox 3 (I.left ⟨15,272,500⟩)
private def smallHRLLLLLProof : Tree :=(.leaf [(6,4), (10,25), (17,2)])
set_option maxHeartbeats 0 in
private theorem smallHRLLLLL_checked : verify (smallHRows.map Row.polynomial) smallHRLLLLLBox smallHRLLLLLProof = true := by decide +kernel

private def smallHRLLLLRBox : Nat → I := put smallHRLLLLBox 3 (I.right ⟨15,272,500⟩)
private def smallHRLLLLRLBox : Nat → I := put smallHRLLLLRBox 1 (I.left ⟨569,1000,6000⟩)
private def smallHRLLLLRLProof : Tree :=
  (.cut 3 ⟨287,544,1000⟩ (.leaf [(2,34), (4,128), (6,21), (13,10000), (17,134)]) 
  (.cut 4 ⟨36,163,500⟩ (.leaf [(2,4), (8,35), (11,100), (17,28)]) 
  (.cut 4 ⟨199,326,1000⟩ (.leaf [(2,7), (4,19), (5,34), (7,24), (11,85), (13,1000), (17,30)]) (.leaf [(2,63), (4,190), (5,306), (7,245), (13,10000), (17,64)]))))
set_option maxHeartbeats 0 in
private theorem smallHRLLLLRL_checked : verify (smallHRows.map Row.polynomial) smallHRLLLLRLBox smallHRLLLLRLProof = true := by decide +kernel

private def smallHRLLLLRRBox : Nat → I := put smallHRLLLLRBox 1 (I.right ⟨569,1000,6000⟩)
private def smallHRLLLLRRProof : Tree :=
  (.cut 4 ⟨36,163,500⟩ 
  (.cut 3 ⟨287,544,1000⟩ (.leaf [(6,1)]) 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 3 ⟨831,1088,2000⟩ (.leaf [(6,43), (8,50), (17,7)]) (.leaf [(2,6125), (8,38000), (12,250000), (15,94), (17,1650)])) (.leaf [(2,4575), (5,800), (6,26475), (7,1275), (9,25), (12,250000), (15,82), (17,3150)]))) 
  (.cut 6 ⟨0,1,2⟩ 
  (.cut 6 ⟨0,1,4⟩ 
  (.cut 3 ⟨287,544,1000⟩ (.leaf [(4,17), (5,27), (8,100), (17,6)]) 
  (.cut 4 ⟨199,326,1000⟩ 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(2,3), (4,23), (5,156), (8,72), (13,1000), (17,8)]) (.leaf [(2,8), (5,9), (6,39), (7,58), (8,100), (17,4)])) (.leaf [(4,23), (5,104), (8,65), (13,500), (17,4)]))) (.leaf [(2,68), (4,55), (5,332), (8,1000), (17,92)])) (.leaf [(2,13), (8,100), (17,26)])))
set_option maxHeartbeats 0 in
private theorem smallHRLLLLRR_checked : verify (smallHRows.map Row.polynomial) smallHRLLLLRRBox smallHRLLLLRRProof = true := by decide +kernel

private def smallHRLLLLRProof := Tree.cut 1 ⟨569,1000,6000⟩ smallHRLLLLRLProof smallHRLLLLRRProof
private theorem smallHRLLLLR_checked : verify (smallHRows.map Row.polynomial) smallHRLLLLRBox smallHRLLLLRProof = true := splitVerified (by decide) smallHRLLLLRL_checked smallHRLLLLRR_checked

private def smallHRLLLLProof := Tree.cut 3 ⟨15,272,500⟩ smallHRLLLLLProof smallHRLLLLRProof
private theorem smallHRLLLL_checked : verify (smallHRows.map Row.polynomial) smallHRLLLLBox smallHRLLLLProof = true := splitVerified (by decide) smallHRLLLLL_checked smallHRLLLLR_checked

private def smallHRLLLRBox : Nat → I := put smallHRLLLBox 2 (I.right ⟨50,72,100⟩)
private def smallHRLLLRProof : Tree :=(.leaf [(17,1)])
set_option maxHeartbeats 0 in
private theorem smallHRLLLR_checked : verify (smallHRows.map Row.polynomial) smallHRLLLRBox smallHRLLLRProof = true := by decide +kernel

private def smallHRLLLProof := Tree.cut 2 ⟨50,72,100⟩ smallHRLLLLProof smallHRLLLRProof
private theorem smallHRLLL_checked : verify (smallHRows.map Row.polynomial) smallHRLLLBox smallHRLLLProof = true := splitVerified (by decide) smallHRLLLL_checked smallHRLLLR_checked

private def smallHRLLRBox : Nat → I := put smallHRLLBox 4 (I.right ⟨18,145,250⟩)
private def smallHRLLRLBox : Nat → I := put smallHRLLRBox 1 (I.left ⟨569,1000,6000⟩)
private def smallHRLLRLProof : Tree :=
  (.cut 2 ⟨50,72,100⟩ 
  (.cut 6 ⟨0,1,2⟩ 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 4 ⟨163,290,500⟩ (.leaf [(4,4), (5,4), (8,1), (13,50), (14,32), (17,2)]) (.leaf [(3,59), (4,100), (5,20)])) 
  (.cut 6 ⟨0,1,4⟩ (.leaf [(4,5), (5,7), (11,1), (13,50), (17,1)]) (.leaf [(4,10), (5,29), (8,3), (13,100), (17,2)]))) 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 4 ⟨163,290,500⟩ 
  (.cut 6 ⟨1,2,4⟩ 
  (.cut 2 ⟨100,122,200⟩ (.leaf [(4,4), (5,14), (8,8), (13,89), (14,100)]) (.leaf [(1,2), (2,3), (4,19), (5,105), (8,40), (14,1000), (17,38)])) (.leaf [(0,3400), (2,4100), (14,100000), (16,41), (17,2600)])) (.leaf [(0,16), (1,6), (2,9), (4,27), (5,100)])) (.leaf [(1,2), (2,10), (4,1), (5,48), (8,5), (13,100), (17,2)]))) (.leaf [(0,34), (2,29), (17,200)]))
set_option maxHeartbeats 0 in
private theorem smallHRLLRL_checked : verify (smallHRows.map Row.polynomial) smallHRLLRLBox smallHRLLRLProof = true := by decide +kernel

private def smallHRLLRRBox : Nat → I := put smallHRLLRBox 1 (I.right ⟨569,1000,6000⟩)
private def smallHRLLRRProof : Tree :=
  (.cut 6 ⟨0,1,2⟩ 
  (.cut 2 ⟨50,72,100⟩ 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(0,2), (4,24), (5,17), (8,100), (17,12)]) 
  (.cut 6 ⟨0,1,4⟩ (.leaf [(4,111), (5,195), (8,94), (13,1000), (17,10)]) (.leaf [(2,5), (4,39), (5,69), (8,100), (17,8)]))) (.leaf [(17,1)])) 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 2 ⟨50,72,100⟩ 
  (.cut 2 ⟨100,122,200⟩ (.leaf [(1,4), (2,8), (4,30), (5,63), (8,129), (14,1000)]) 
  (.cut 4 ⟨163,290,500⟩ 
  (.cut 6 ⟨1,2,4⟩ (.leaf [(0,38), (1,6), (2,2), (4,61), (5,414), (8,1000), (17,190)]) (.leaf [(16,1)])) (.leaf [(0,192), (1,70), (2,107), (4,230), (5,1000)]))) (.leaf [(0,21), (2,16), (17,100)])) (.leaf [(1,4), (2,13), (4,18), (5,58), (8,100), (17,18)])))
set_option maxHeartbeats 0 in
private theorem smallHRLLRR_checked : verify (smallHRows.map Row.polynomial) smallHRLLRRBox smallHRLLRRProof = true := by decide +kernel

private def smallHRLLRProof := Tree.cut 1 ⟨569,1000,6000⟩ smallHRLLRLProof smallHRLLRRProof
private theorem smallHRLLR_checked : verify (smallHRows.map Row.polynomial) smallHRLLRBox smallHRLLRProof = true := splitVerified (by decide) smallHRLLRL_checked smallHRLLRR_checked

private def smallHRLLProof := Tree.cut 4 ⟨18,145,250⟩ smallHRLLLProof smallHRLLRProof
private theorem smallHRLL_checked : verify (smallHRows.map Row.polynomial) smallHRLLBox smallHRLLProof = true := splitVerified (by decide) smallHRLLL_checked smallHRLLR_checked

private def smallHRLRBox : Nat → I := put smallHRLBox 2 (I.right ⟨25,47,50⟩)
private def smallHRLRProof : Tree :=(.leaf [(17,1)])
set_option maxHeartbeats 0 in
private theorem smallHRLR_checked : verify (smallHRows.map Row.polynomial) smallHRLRBox smallHRLRProof = true := by decide +kernel

private def smallHRLProof := Tree.cut 2 ⟨25,47,50⟩ smallHRLLProof smallHRLRProof
private theorem smallHRL_checked : verify (smallHRows.map Row.polynomial) smallHRLBox smallHRLProof = true := splitVerified (by decide) smallHRLL_checked smallHRLR_checked

private def smallHRRBox : Nat → I := put smallHRBox 4 (I.right ⟨9,136,125⟩)
private def smallHRRProof : Tree :=(.leaf [(1,6), (3,25)])
set_option maxHeartbeats 0 in
private theorem smallHRR_checked : verify (smallHRows.map Row.polynomial) smallHRRBox smallHRRProof = true := by decide +kernel

private def smallHRProof := Tree.cut 4 ⟨9,136,125⟩ smallHRLProof smallHRRProof
private theorem smallHR_checked : verify (smallHRows.map Row.polynomial) smallHRBox smallHRProof = true := splitVerified (by decide) smallHRL_checked smallHRR_checked

private def smallHProof := Tree.cut 1 ⟨69,500,3000⟩ smallHLProof smallHRProof
private theorem smallH_checked : verify (smallHRows.map Row.polynomial) stripBox smallHProof = true := splitVerified (by decide) smallHL_checked smallHR_checked

def nonfork_noCheapRows : List Row := [.K, .sep, .P_e, .Cp, .Quad, .V, .vpair, .Gamma, .GM, .E, .markedH, .rawH, .stripLo, .noCheap]
private def nonfork_noCheapLBox : Nat → I := put stripBox 2 (I.left ⟨25,47,50⟩)
private def nonfork_noCheapLLBox : Nat → I := put nonfork_noCheapLBox 4 (I.left ⟨9,136,125⟩)
private def nonfork_noCheapLLProof : Tree :=
  (.cut 4 ⟨18,145,250⟩ 
  (.cut 1 ⟨69,500,3000⟩ (.leaf [(0,6), (2,4), (8,29), (10,100), (11,90), (13,1)]) 
  (.cut 4 ⟨36,163,500⟩ 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(0,442), (2,12), (4,16), (5,236), (6,103), (8,1000), (13,3)]) (.leaf [(0,4), (2,7), (6,25), (8,50), (13,2)])) 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(2,16), (6,71), (9,8), (11,1000), (13,5)]) 
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 3 ⟨30,287,1000⟩ 
  (.cut 1 ⟨1138,1569,12000⟩ (.leaf [(0,1396), (1,78), (2,6), (4,2217), (11,10000), (13,102)]) 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 4 ⟨199,326,1000⟩ (.leaf [(0,6530), (1,786), (2,1842), (4,6747), (6,10000), (11,5813), (13,767)]) (.leaf [(1,3), (4,50), (6,17), (13,2)])) (.leaf [(13,1)]))) (.leaf [(0,120), (2,4), (4,321), (6,80), (10,1000), (13,19)])) (.leaf [(0,58), (1,6), (2,26), (6,100), (13,7)]))) (.leaf [(0,6), (2,3), (6,4), (10,50), (13,1)])))) (.leaf [(1,48), (2,200), (4,12), (6,9), (13,50)]))
set_option maxHeartbeats 0 in
private theorem nonfork_noCheapLL_checked : verify (nonfork_noCheapRows.map Row.polynomial) nonfork_noCheapLLBox nonfork_noCheapLLProof = true := by decide +kernel

private def nonfork_noCheapLRBox : Nat → I := put nonfork_noCheapLBox 4 (I.right ⟨9,136,125⟩)
private def nonfork_noCheapLRProof : Tree :=(.leaf [(1,26), (2,100), (13,25)])
set_option maxHeartbeats 0 in
private theorem nonfork_noCheapLR_checked : verify (nonfork_noCheapRows.map Row.polynomial) nonfork_noCheapLRBox nonfork_noCheapLRProof = true := by decide +kernel

private def nonfork_noCheapLProof := Tree.cut 4 ⟨9,136,125⟩ nonfork_noCheapLLProof nonfork_noCheapLRProof
private theorem nonfork_noCheapL_checked : verify (nonfork_noCheapRows.map Row.polynomial) nonfork_noCheapLBox nonfork_noCheapLProof = true := splitVerified (by decide) nonfork_noCheapLL_checked nonfork_noCheapLR_checked

private def nonfork_noCheapRBox : Nat → I := put stripBox 2 (I.right ⟨25,47,50⟩)
private def nonfork_noCheapRProof : Tree :=
  (.cut 4 ⟨9,136,125⟩ 
  (.cut 4 ⟨18,145,250⟩ 
  (.cut 1 ⟨69,500,3000⟩ (.leaf [(0,37700), (1,1600), (2,6700), (4,8950), (10,13700), (11,50000), (12,27), (13,1950)]) 
  (.cut 4 ⟨36,163,500⟩ (.leaf [(0,1)]) 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 4 ⟨199,326,1000⟩ (.leaf [(0,130), (1,4), (4,100), (6,17), (13,4)]) (.leaf [(0,100), (1,200), (4,5000), (6,150), (12,1), (13,200)])) (.leaf [(0,94), (1,4), (4,100), (6,22), (7,20), (13,5)])) (.leaf [(0,5000), (2,1400), (12,7), (13,350)])) (.leaf [(13,1)])))) (.leaf [(1,24), (2,100), (13,25)])) (.leaf [(1,24), (2,100), (3,3), (13,25)]))
set_option maxHeartbeats 0 in
private theorem nonfork_noCheapR_checked : verify (nonfork_noCheapRows.map Row.polynomial) nonfork_noCheapRBox nonfork_noCheapRProof = true := by decide +kernel

private def nonfork_noCheapProof := Tree.cut 2 ⟨25,47,50⟩ nonfork_noCheapLProof nonfork_noCheapRProof
private theorem nonfork_noCheap_checked : verify (nonfork_noCheapRows.map Row.polynomial) stripBox nonfork_noCheapProof = true := splitVerified (by decide) nonfork_noCheapL_checked nonfork_noCheapR_checked

def nonfork_missJ_above_aRows : List Row := [.K, .sep, .P_e, .V, .vpair, .GM, .E, .markedF, .markedH, .rawH, .stripLo, .nonfork, .noJordCheap, .noJlamCheap, .packedTop, .rawHcheap, .highBranch, .quadHi, .unequalW1, .highA, .rawRate, .rawRateP]
private def nonfork_missJ_above_aLBox : Nat → I := put stripBox 1 (I.left ⟨69,500,3000⟩)
private def nonfork_missJ_above_aLLBox : Nat → I := put nonfork_missJ_above_aLBox 2 (I.left ⟨25,47,50⟩)
private def nonfork_missJ_above_aLLProof : Tree :=
  (.cut 4 ⟨9,136,125⟩ 
  (.cut 4 ⟨18,145,250⟩ 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 4 ⟨36,163,500⟩ (.leaf [(7,1)]) 
  (.cut 3 ⟨30,287,1000⟩ 
  (.cut 6 ⟨0,1,2⟩ 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(0,56), (9,1000), (11,5), (15,432), (17,8), (18,132)]) (.leaf [(11,1)])) (.leaf [(0,142), (1,26), (5,1000), (11,16), (17,169)])) (.leaf [(0,70), (8,10000), (11,41), (17,671), (19,100)]))) (.leaf [(0,44), (11,6), (15,1000), (17,76), (18,1)])) (.leaf [(9,25000), (10,1), (11,200), (17,3250)])) (.leaf [(17,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLLBox nonfork_missJ_above_aLLProof = true := by decide +kernel

private def nonfork_missJ_above_aLRBox : Nat → I := put nonfork_missJ_above_aLBox 2 (I.right ⟨25,47,50⟩)
private def nonfork_missJ_above_aLRLBox : Nat → I := put nonfork_missJ_above_aLRBox 4 (I.left ⟨9,136,125⟩)
private def nonfork_missJ_above_aLRLLBox : Nat → I := put nonfork_missJ_above_aLRLBox 4 (I.left ⟨18,145,250⟩)
private def nonfork_missJ_above_aLRLLLBox : Nat → I := put nonfork_missJ_above_aLRLLBox 4 (I.left ⟨36,163,500⟩)
private def nonfork_missJ_above_aLRLLLProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aLRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLLBox nonfork_missJ_above_aLRLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aLRLLRBox : Nat → I := put nonfork_missJ_above_aLRLLBox 4 (I.right ⟨36,163,500⟩)
private def nonfork_missJ_above_aLRLLRLBox : Nat → I := put nonfork_missJ_above_aLRLLRBox 2 (I.left ⟨72,94,100⟩)
private def nonfork_missJ_above_aLRLLRLLBox : Nat → I := put nonfork_missJ_above_aLRLLRLBox 6 (I.left ⟨0,1,2⟩)
private def nonfork_missJ_above_aLRLLRLLLBox : Nat → I := put nonfork_missJ_above_aLRLLRLLBox 6 (I.left ⟨0,1,4⟩)
private def nonfork_missJ_above_aLRLLRLLLLBox : Nat → I := put nonfork_missJ_above_aLRLLRLLLBox 2 (I.left ⟨144,166,200⟩)
private def nonfork_missJ_above_aLRLLRLLLLLBox : Nat → I := put nonfork_missJ_above_aLRLLRLLLLBox 5 (I.left ⟨7,100,100⟩)
private def nonfork_missJ_above_aLRLLRLLLLLLBox : Nat → I := put nonfork_missJ_above_aLRLLRLLLLLBox 3 (I.left ⟨15,272,500⟩)
private def nonfork_missJ_above_aLRLLRLLLLLLProof : Tree :=
  (.cut 4 ⟨199,326,1000⟩ (.leaf [(0,120), (8,211), (9,500), (11,3), (18,52)]) 
  (.cut 3 ⟨30,287,1000⟩ 
  (.cut 6 ⟨0,1,8⟩ (.leaf [(0,8), (15,50), (18,13)]) 
  (.cut 2 ⟨288,310,400⟩ 
  (.cut 6 ⟨1,2,16⟩ 
  (.cut 2 ⟨576,598,800⟩ (.leaf [(0,13656), (8,100000), (9,3370), (11,19), (18,23175)]) (.leaf [(0,38), (8,100), (9,6), (18,51)])) 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 2 ⟨576,598,800⟩ 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 4 ⟨1050,1177,4000⟩ (.leaf [(0,17938), (1,226), (8,100000), (9,42111), (11,471), (18,27800)]) (.leaf [(18,1)]))) (.leaf [(0,43), (18,50)])) (.leaf [(18,1)])))) (.leaf [(0,48), (9,5), (18,50)]))) (.leaf [(0,134), (8,1000), (11,3), (18,226)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aLRLLRLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLRLLLLLLBox nonfork_missJ_above_aLRLLRLLLLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aLRLLRLLLLLRBox : Nat → I := put nonfork_missJ_above_aLRLLRLLLLLBox 3 (I.right ⟨15,272,500⟩)
private def nonfork_missJ_above_aLRLLRLLLLLRProof : Tree :=(.leaf [(0,10), (11,1), (15,100), (17,14)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aLRLLRLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLRLLLLLRBox nonfork_missJ_above_aLRLLRLLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aLRLLRLLLLLProof := Tree.cut 3 ⟨15,272,500⟩ nonfork_missJ_above_aLRLLRLLLLLLProof nonfork_missJ_above_aLRLLRLLLLLRProof
private theorem nonfork_missJ_above_aLRLLRLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLRLLLLLBox nonfork_missJ_above_aLRLLRLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aLRLLRLLLLLL_checked nonfork_missJ_above_aLRLLRLLLLLR_checked

private def nonfork_missJ_above_aLRLLRLLLLRBox : Nat → I := put nonfork_missJ_above_aLRLLRLLLLBox 5 (I.right ⟨7,100,100⟩)
private def nonfork_missJ_above_aLRLLRLLLLRProof : Tree :=(.leaf [(11,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aLRLLRLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLRLLLLRBox nonfork_missJ_above_aLRLLRLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aLRLLRLLLLProof := Tree.cut 5 ⟨7,100,100⟩ nonfork_missJ_above_aLRLLRLLLLLProof nonfork_missJ_above_aLRLLRLLLLRProof
private theorem nonfork_missJ_above_aLRLLRLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLRLLLLBox nonfork_missJ_above_aLRLLRLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aLRLLRLLLLL_checked nonfork_missJ_above_aLRLLRLLLLR_checked

private def nonfork_missJ_above_aLRLLRLLLRBox : Nat → I := put nonfork_missJ_above_aLRLLRLLLBox 2 (I.right ⟨144,166,200⟩)
private def nonfork_missJ_above_aLRLLRLLLRProof : Tree :=
  (.cut 1 ⟨138,569,6000⟩ (.leaf [(0,77), (17,50)]) (.leaf [(0,6996), (1,14), (9,10000), (11,50), (12,1277), (17,4420), (18,1115)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aLRLLRLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLRLLLRBox nonfork_missJ_above_aLRLLRLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aLRLLRLLLProof := Tree.cut 2 ⟨144,166,200⟩ nonfork_missJ_above_aLRLLRLLLLProof nonfork_missJ_above_aLRLLRLLLRProof
private theorem nonfork_missJ_above_aLRLLRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLRLLLBox nonfork_missJ_above_aLRLLRLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aLRLLRLLLL_checked nonfork_missJ_above_aLRLLRLLLR_checked

private def nonfork_missJ_above_aLRLLRLLRBox : Nat → I := put nonfork_missJ_above_aLRLLRLLBox 6 (I.right ⟨0,1,4⟩)
private def nonfork_missJ_above_aLRLLRLLRProof : Tree :=
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 1 ⟨138,569,6000⟩ (.leaf [(0,32), (6,6), (11,1), (17,50)]) 
  (.cut 1 ⟨707,1138,12000⟩ (.leaf [(0,126), (9,1000), (11,7), (18,207)]) 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(0,316), (1,14), (9,434), (11,19), (15,1000), (18,409)]) (.leaf [(11,1)])))) (.leaf [(0,200), (2,80), (6,17), (11,39)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aLRLLRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLRLLRBox nonfork_missJ_above_aLRLLRLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aLRLLRLLProof := Tree.cut 6 ⟨0,1,4⟩ nonfork_missJ_above_aLRLLRLLLProof nonfork_missJ_above_aLRLLRLLRProof
private theorem nonfork_missJ_above_aLRLLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLRLLBox nonfork_missJ_above_aLRLLRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aLRLLRLLL_checked nonfork_missJ_above_aLRLLRLLR_checked

private def nonfork_missJ_above_aLRLLRLRBox : Nat → I := put nonfork_missJ_above_aLRLLRLBox 6 (I.right ⟨0,1,2⟩)
private def nonfork_missJ_above_aLRLLRLRProof : Tree :=(.leaf [(0,21), (1,2), (5,50), (11,2), (18,39)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aLRLLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLRLRBox nonfork_missJ_above_aLRLLRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aLRLLRLProof := Tree.cut 6 ⟨0,1,2⟩ nonfork_missJ_above_aLRLLRLLProof nonfork_missJ_above_aLRLLRLRProof
private theorem nonfork_missJ_above_aLRLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLRLBox nonfork_missJ_above_aLRLLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aLRLLRLL_checked nonfork_missJ_above_aLRLLRLR_checked

private def nonfork_missJ_above_aLRLLRRBox : Nat → I := put nonfork_missJ_above_aLRLLRBox 2 (I.right ⟨72,94,100⟩)
private def nonfork_missJ_above_aLRLLRRProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aLRLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLRRBox nonfork_missJ_above_aLRLLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aLRLLRProof := Tree.cut 2 ⟨72,94,100⟩ nonfork_missJ_above_aLRLLRLProof nonfork_missJ_above_aLRLLRRProof
private theorem nonfork_missJ_above_aLRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLRBox nonfork_missJ_above_aLRLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aLRLLRL_checked nonfork_missJ_above_aLRLLRR_checked

private def nonfork_missJ_above_aLRLLProof := Tree.cut 4 ⟨36,163,500⟩ nonfork_missJ_above_aLRLLLProof nonfork_missJ_above_aLRLLRProof
private theorem nonfork_missJ_above_aLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLLBox nonfork_missJ_above_aLRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aLRLLL_checked nonfork_missJ_above_aLRLLR_checked

private def nonfork_missJ_above_aLRLRBox : Nat → I := put nonfork_missJ_above_aLRLBox 4 (I.right ⟨18,145,250⟩)
private def nonfork_missJ_above_aLRLRProof : Tree :=
  (.cut 1 ⟨138,569,6000⟩ (.leaf [(17,1)]) 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(17,1)]) (.leaf [(17,1)])) (.leaf [(10,1), (11,50), (17,1250)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLRBox nonfork_missJ_above_aLRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aLRLProof := Tree.cut 4 ⟨18,145,250⟩ nonfork_missJ_above_aLRLLProof nonfork_missJ_above_aLRLRProof
private theorem nonfork_missJ_above_aLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRLBox nonfork_missJ_above_aLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aLRLL_checked nonfork_missJ_above_aLRLR_checked

private def nonfork_missJ_above_aLRRBox : Nat → I := put nonfork_missJ_above_aLRBox 4 (I.right ⟨9,136,125⟩)
private def nonfork_missJ_above_aLRRProof : Tree :=(.leaf [(17,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRRBox nonfork_missJ_above_aLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aLRProof := Tree.cut 4 ⟨9,136,125⟩ nonfork_missJ_above_aLRLProof nonfork_missJ_above_aLRRProof
private theorem nonfork_missJ_above_aLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLRBox nonfork_missJ_above_aLRProof = true := splitVerified (by decide) nonfork_missJ_above_aLRL_checked nonfork_missJ_above_aLRR_checked

private def nonfork_missJ_above_aLProof := Tree.cut 2 ⟨25,47,50⟩ nonfork_missJ_above_aLLProof nonfork_missJ_above_aLRProof
private theorem nonfork_missJ_above_aL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aLBox nonfork_missJ_above_aLProof = true := splitVerified (by decide) nonfork_missJ_above_aLL_checked nonfork_missJ_above_aLR_checked

private def nonfork_missJ_above_aRBox : Nat → I := put stripBox 1 (I.right ⟨69,500,3000⟩)
private def nonfork_missJ_above_aRLBox : Nat → I := put nonfork_missJ_above_aRBox 4 (I.left ⟨9,136,125⟩)
private def nonfork_missJ_above_aRLLBox : Nat → I := put nonfork_missJ_above_aRLBox 2 (I.left ⟨25,47,50⟩)
private def nonfork_missJ_above_aRLLLBox : Nat → I := put nonfork_missJ_above_aRLLBox 4 (I.left ⟨18,145,250⟩)
private def nonfork_missJ_above_aRLLLLBox : Nat → I := put nonfork_missJ_above_aRLLLBox 3 (I.left ⟨15,272,500⟩)
private def nonfork_missJ_above_aRLLLLLBox : Nat → I := put nonfork_missJ_above_aRLLLLBox 1 (I.left ⟨569,1000,6000⟩)
private def nonfork_missJ_above_aRLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLBox 6 (I.left ⟨0,1,2⟩)
private def nonfork_missJ_above_aRLLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLBox 6 (I.left ⟨0,1,4⟩)
private def nonfork_missJ_above_aRLLLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLBox 2 (I.left ⟨50,72,100⟩)
private def nonfork_missJ_above_aRLLLLLLLLProof : Tree :=(.leaf [(15,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLLBox nonfork_missJ_above_aRLLLLLLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLBox 2 (I.right ⟨50,72,100⟩)
private def nonfork_missJ_above_aRLLLLLLLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRBox 4 (I.left ⟨36,163,500⟩)
private def nonfork_missJ_above_aRLLLLLLLRLProof : Tree :=(.leaf [(0,16), (4,3), (15,100)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRLBox nonfork_missJ_above_aRLLLLLLLRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRBox 4 (I.right ⟨36,163,500⟩)
private def nonfork_missJ_above_aRLLLLLLLRRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRBox 2 (I.left ⟨122,144,200⟩)
private def nonfork_missJ_above_aRLLLLLLLRRLProof : Tree :=
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 3 ⟨30,287,1000⟩ 
  (.cut 1 ⟨1138,1569,12000⟩ (.leaf [(15,100), (17,1), (18,3)]) (.leaf [(4,57), (9,1000), (11,5), (18,79), (21,117)])) (.leaf [(4,931), (8,10000), (11,45), (18,965)])) (.leaf [(11,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRLBox nonfork_missJ_above_aRLLLLLLLRRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRBox 2 (I.right ⟨122,144,200⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRBox 1 (I.left ⟨1138,1569,12000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLBox 3 (I.left ⟨30,287,1000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLBox 5 (I.left ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLBox 4 (I.left ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLLProof : Tree :=
  (.cut 6 ⟨0,1,8⟩ (.leaf [(8,16), (13,3), (15,50), (18,2)]) 
  (.cut 2 ⟨266,288,400⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(4,4), (15,100), (18,9)]) (.leaf [(9,124), (11,1), (15,250), (18,23)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,10), (8,100), (12,1), (13,3), (18,18)]) (.leaf [(0,162), (9,862), (11,1), (12,58), (15,1000), (18,248)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLLBox nonfork_missJ_above_aRLLLLLLLRRRLLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLBox 4 (I.right ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRBox 6 (I.left ⟨0,1,8⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRLProof : Tree :=
  (.cut 2 ⟨266,288,400⟩ (.leaf [(13,47), (15,1000), (18,58)]) 
  (.cut 1 ⟨2276,2707,24000⟩ 
  (.cut 4 ⟨525,652,2000⟩ (.leaf [(8,2000), (9,74), (13,95), (18,120)]) (.leaf [(17,1)])) 
  (.cut 4 ⟨525,652,2000⟩ (.leaf [(8,208), (13,67), (15,1000), (18,69)]) (.leaf [(17,1)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRLBox nonfork_missJ_above_aRLLLLLLLRRRLLLRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRBox 6 (I.right ⟨0,1,8⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRBox 1 (I.left ⟨2276,2707,24000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRLProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRLBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRBox 1 (I.right ⟨2276,2707,24000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRBox 2 (I.left ⟨266,288,400⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLBox 3 (I.left ⟨60,317,2000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLLProof : Tree :=(.leaf [(1,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLLBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLBox 3 (I.right ⟨60,317,2000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRBox 6 (I.left ⟨1,2,16⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRLProof : Tree :=
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 6 ⟨2,3,32⟩ (.leaf [(8,50), (13,2), (18,3)]) 
  (.cut 4 ⟨1050,1177,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])) 
  (.cut 3 ⟨1011,1268,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])))))) (.leaf [(18,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRLBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRBox 6 (I.right ⟨1,2,16⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRRProof : Tree :=
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 6 ⟨3,4,32⟩ 
  (.cut 4 ⟨1050,1177,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])) 
  (.cut 3 ⟨1011,1268,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)]))) (.leaf [(18,1)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRProof := Tree.cut 6 ⟨1,2,16⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLProof := Tree.cut 3 ⟨60,317,2000⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRBox 2 (I.right ⟨266,288,400⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRBox 6 (I.left ⟨1,2,16⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLBox 1 (I.left ⟨4983,5414,48000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLLProof : Tree :=
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])) (.leaf [(18,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLLBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLBox 1 (I.right ⟨4983,5414,48000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRBox 4 (I.left ⟨525,652,2000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLBox 2 (I.left ⟨554,576,800⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLBox 3 (I.left ⟨60,317,2000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLLProof : Tree :=(.leaf [(1,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLLBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLBox 3 (I.right ⟨60,317,2000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRBox 6 (I.left ⟨2,3,32⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLBox 4 (I.left ⟨1050,1177,4000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLLProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(9,100), (12,5), (15,19), (18,15)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLLBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLBox 4 (I.right ⟨1050,1177,4000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRBox 2 (I.left ⟨1108,1130,1600⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRLProof : Tree :=
  (.cut 1 ⟨10397,10828,96000⟩ 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 3 ⟨1011,1268,8000⟩ 
  (.cut 4 ⟨2227,2354,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])) (.leaf [(1,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])))) 
  (.cut 4 ⟨2227,2354,8000⟩ 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 3 ⟨1011,1268,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])))) (.leaf [(8,1000), (12,1), (13,61), (18,205)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRLBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRBox 2 (I.right ⟨1108,1130,1600⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRRProof : Tree :=
  (.cut 1 ⟨10397,10828,96000⟩ 
  (.cut 4 ⟨2227,2354,8000⟩ 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 3 ⟨1011,1268,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])))) (.leaf [(8,50), (13,3), (18,20)])) (.leaf [(8,10000), (13,947), (18,604)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRProof := Tree.cut 2 ⟨1108,1130,1600⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLProof := Tree.cut 4 ⟨1050,1177,4000⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRBox 6 (I.right ⟨2,3,32⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRRProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRProof := Tree.cut 6 ⟨2,3,32⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLProof := Tree.cut 3 ⟨60,317,2000⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLBox 2 (I.right ⟨554,576,800⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLRProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(13,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLProof := Tree.cut 2 ⟨554,576,800⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRBox 4 (I.right ⟨525,652,2000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRRProof : Tree :=(.leaf [(18,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRProof := Tree.cut 4 ⟨525,652,2000⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLProof := Tree.cut 1 ⟨4983,5414,48000⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRBox 6 (I.right ⟨1,2,16⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRRProof : Tree :=
  (.cut 1 ⟨4983,5414,48000⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)]))) 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRProof := Tree.cut 6 ⟨1,2,16⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRRProof := Tree.cut 2 ⟨266,288,400⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLRRRLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRRRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLRRRL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLRRRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRRProof := Tree.cut 1 ⟨2276,2707,24000⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLRRLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLRRL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLRRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLLRProof := Tree.cut 6 ⟨0,1,8⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLRLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLRBox nonfork_missJ_above_aRLLLLLLLRRRLLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLRL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLLProof := Tree.cut 4 ⟨199,326,1000⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLLProof nonfork_missJ_above_aRLLLLLLLRRRLLLRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLLBox nonfork_missJ_above_aRLLLLLLLRRRLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLLL_checked nonfork_missJ_above_aRLLLLLLLRRRLLLR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLLBox 5 (I.right ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLLRProof : Tree :=(.leaf [(11,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLRBox nonfork_missJ_above_aRLLLLLLLRRRLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLLProof := Tree.cut 5 ⟨7,100,100⟩ nonfork_missJ_above_aRLLLLLLLRRRLLLProof nonfork_missJ_above_aRLLLLLLLRRRLLRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLLBox nonfork_missJ_above_aRLLLLLLLRRRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLLL_checked nonfork_missJ_above_aRLLLLLLLRRRLLR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLBox 3 (I.right ⟨30,287,1000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLRBox 5 (I.left ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLRLBox 4 (I.left ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLRLLProof : Tree :=
  (.cut 6 ⟨0,1,8⟩ 
  (.cut 1 ⟨2276,2707,24000⟩ (.leaf [(8,1)]) (.leaf [(8,1000), (12,16), (13,19), (18,38)])) 
  (.cut 4 ⟨398,525,2000⟩ (.leaf [(0,166), (8,1000), (11,2), (18,33)]) 
  (.cut 2 ⟨266,288,400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(11,2), (15,1000), (18,77)]) (.leaf [(11,1), (15,250)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,10), (8,100), (12,2), (18,17)]) (.leaf [(0,32), (11,1), (12,7), (15,250), (18,45)])))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLRLLBox nonfork_missJ_above_aRLLLLLLLRRRLRLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLRLBox 4 (I.right ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLRLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLRLRBox 6 (I.left ⟨0,1,8⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLRLRLProof : Tree :=
  (.cut 1 ⟨2276,2707,24000⟩ 
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 4 ⟨1050,1177,4000⟩ 
  (.cut 3 ⟨317,574,2000⟩ (.leaf [(8,500), (12,6), (13,11), (18,18)]) (.leaf [(11,6), (15,1000), (18,111)])) 
  (.cut 3 ⟨317,574,2000⟩ 
  (.cut 3 ⟨634,891,4000⟩ (.leaf [(8,10000), (11,4), (13,439), (18,599)]) (.leaf [(11,2), (15,500), (18,35)])) (.leaf [(11,1), (15,100), (18,18)]))) (.leaf [(17,1)])) 
  (.cut 2 ⟨266,288,400⟩ (.leaf [(11,3), (12,273), (15,10000), (18,579)]) 
  (.cut 3 ⟨317,574,2000⟩ 
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 2 ⟨554,576,800⟩ (.leaf [(8,100), (12,2), (13,2), (18,5)]) 
  (.cut 4 ⟨1050,1177,4000⟩ (.leaf [(8,1000), (12,14), (13,29), (18,43)]) (.leaf [(8,50000), (12,642), (13,1520), (18,2993)]))) (.leaf [(17,1)])) (.leaf [(8,1000), (11,3), (12,34), (18,102)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLRLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLRLRLBox nonfork_missJ_above_aRLLLLLLLRRRLRLRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLRLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLRLRBox 6 (I.right ⟨0,1,8⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLRLRRProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(11,1), (15,100), (18,26)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLRLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLRLRRBox nonfork_missJ_above_aRLLLLLLLRRRLRLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLRLRProof := Tree.cut 6 ⟨0,1,8⟩ nonfork_missJ_above_aRLLLLLLLRRRLRLRLProof nonfork_missJ_above_aRLLLLLLLRRRLRLRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLRLRBox nonfork_missJ_above_aRLLLLLLLRRRLRLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLRLRL_checked nonfork_missJ_above_aRLLLLLLLRRRLRLRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLRLProof := Tree.cut 4 ⟨199,326,1000⟩ nonfork_missJ_above_aRLLLLLLLRRRLRLLProof nonfork_missJ_above_aRLLLLLLLRRRLRLRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLRLBox nonfork_missJ_above_aRLLLLLLLRRRLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLRLL_checked nonfork_missJ_above_aRLLLLLLLRRRLRLR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRLRBox 5 (I.right ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRLRRProof : Tree :=(.leaf [(11,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLRRBox nonfork_missJ_above_aRLLLLLLLRRRLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRLRProof := Tree.cut 5 ⟨7,100,100⟩ nonfork_missJ_above_aRLLLLLLLRRRLRLProof nonfork_missJ_above_aRLLLLLLLRRRLRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLRBox nonfork_missJ_above_aRLLLLLLLRRRLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLRL_checked nonfork_missJ_above_aRLLLLLLLRRRLRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRLProof := Tree.cut 3 ⟨30,287,1000⟩ nonfork_missJ_above_aRLLLLLLLRRRLLProof nonfork_missJ_above_aRLLLLLLLRRRLRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRLBox nonfork_missJ_above_aRLLLLLLLRRRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRLL_checked nonfork_missJ_above_aRLLLLLLLRRRLR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRBox 1 (I.right ⟨1138,1569,12000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRBox 5 (I.left ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLBox 4 (I.left ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLLProof : Tree :=
  (.cut 3 ⟨30,287,1000⟩ 
  (.cut 6 ⟨0,1,8⟩ (.leaf [(9,1), (13,6), (15,100), (18,4)]) 
  (.cut 2 ⟨266,288,400⟩ 
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,2), (4,1), (8,50), (13,3), (18,6)]) (.leaf [(1,10), (12,453), (15,10000), (18,674)])) (.leaf [(4,50), (13,33), (18,19)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,116), (8,1000), (13,74), (18,189)]) (.leaf [(9,100), (12,9), (15,79), (18,9)])))) 
  (.cut 6 ⟨0,1,8⟩ (.leaf [(8,100), (13,5), (18,3)]) 
  (.cut 2 ⟨266,288,400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,864), (4,1273), (8,10000), (11,23), (12,375), (18,2786)]) (.leaf [(12,4), (15,100), (18,5)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,114), (4,18), (8,1000), (12,47), (18,223)]) (.leaf [(12,1)])))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLLBox nonfork_missJ_above_aRLLLLLLLRRRRLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLBox 4 (I.right ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLRBox 3 (I.left ⟨30,287,1000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLRLBox 2 (I.left ⟨266,288,400⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLRLLBox 6 (I.left ⟨0,1,8⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLLProof : Tree :=(.leaf [(9,26), (13,7), (15,100), (18,8)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLRLLLBox nonfork_missJ_above_aRLLLLLLLRRRRLRLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLRLLBox 6 (I.right ⟨0,1,8⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLRLLRBox 1 (I.left ⟨2707,3138,24000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLBox 6 (I.left ⟨1,2,16⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLLProof : Tree :=
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 2 ⟨532,554,800⟩ 
  (.cut 1 ⟨5414,5845,48000⟩ (.leaf [(8,1000), (9,562), (11,1), (12,43), (18,83)]) (.leaf [(9,107), (12,25), (13,38), (15,1000), (18,62)])) 
  (.cut 4 ⟨1050,1177,4000⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(9,7), (12,2), (15,50), (18,8)]))) 
  (.cut 6 ⟨2,3,32⟩ (.leaf [(8,100), (13,7), (15,13), (18,7)]) 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])) (.leaf [(8,1000), (12,6), (13,90), (18,61)]))))) (.leaf [(18,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLLBox nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLBox 6 (I.right ⟨1,2,16⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRBox 1 (I.left ⟨5414,5845,48000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRLProof : Tree :=
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 2 ⟨532,554,800⟩ 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(9,100), (11,1), (18,14)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(1,4), (11,3), (18,100)])))) (.leaf [(18,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRLBox nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRBox 1 (I.right ⟨5414,5845,48000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRRProof : Tree :=
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 2 ⟨532,554,800⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(11,1), (18,50)])))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(1,4), (4,70), (12,27), (18,100)]))) (.leaf [(18,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRRBox nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRProof := Tree.cut 1 ⟨5414,5845,48000⟩ nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRLProof nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRBox nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRL_checked nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLProof := Tree.cut 6 ⟨1,2,16⟩ nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLLProof nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLRLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLBox nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLL_checked nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLRLLRBox 1 (I.right ⟨2707,3138,24000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRRProof : Tree :=(.leaf [(1,2), (4,100), (12,27), (18,44)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLRLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLRLLRRBox nonfork_missJ_above_aRLLLLLLLRRRRLRLLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLRProof := Tree.cut 1 ⟨2707,3138,24000⟩ nonfork_missJ_above_aRLLLLLLLRRRRLRLLRLProof nonfork_missJ_above_aRLLLLLLLRRRRLRLLRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLRLLRBox nonfork_missJ_above_aRLLLLLLLRRRRLRLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRRLRLLRL_checked nonfork_missJ_above_aRLLLLLLLRRRRLRLLRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRRLRLLProof := Tree.cut 6 ⟨0,1,8⟩ nonfork_missJ_above_aRLLLLLLLRRRRLRLLLProof nonfork_missJ_above_aRLLLLLLLRRRRLRLLRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLRLLBox nonfork_missJ_above_aRLLLLLLLRRRRLRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRRLRLLL_checked nonfork_missJ_above_aRLLLLLLLRRRRLRLLR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRRLRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLRLBox 2 (I.right ⟨266,288,400⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLRLRProof : Tree :=
  (.cut 6 ⟨0,1,8⟩ (.leaf [(9,293), (13,57), (15,500), (17,48)]) 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(12,1), (13,3), (18,20)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLRLRBox nonfork_missJ_above_aRLLLLLLLRRRRLRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRRLRLProof := Tree.cut 2 ⟨266,288,400⟩ nonfork_missJ_above_aRLLLLLLLRRRRLRLLProof nonfork_missJ_above_aRLLLLLLLRRRRLRLRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLRLBox nonfork_missJ_above_aRLLLLLLLRRRRLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRRLRLL_checked nonfork_missJ_above_aRLLLLLLLRRRRLRLR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRRLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRLRBox 3 (I.right ⟨30,287,1000⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRLRRProof : Tree :=
  (.cut 2 ⟨266,288,400⟩ 
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(11,1), (15,200), (18,30)])) (.leaf [(4,100), (11,2), (12,40), (18,83)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(12,7), (15,100), (18,29)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLRRBox nonfork_missJ_above_aRLLLLLLLRRRRLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRRLRProof := Tree.cut 3 ⟨30,287,1000⟩ nonfork_missJ_above_aRLLLLLLLRRRRLRLProof nonfork_missJ_above_aRLLLLLLLRRRRLRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLRBox nonfork_missJ_above_aRLLLLLLLRRRRLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRRLRL_checked nonfork_missJ_above_aRLLLLLLLRRRRLRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRRLProof := Tree.cut 4 ⟨199,326,1000⟩ nonfork_missJ_above_aRLLLLLLLRRRRLLProof nonfork_missJ_above_aRLLLLLLLRRRRLRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRLBox nonfork_missJ_above_aRLLLLLLLRRRRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRRLL_checked nonfork_missJ_above_aRLLLLLLLRRRRLR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLLRRRRBox 5 (I.right ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLLLLLLLRRRRRProof : Tree :=(.leaf [(12,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLLRRRRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRRBox nonfork_missJ_above_aRLLLLLLLRRRRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLLRRRRProof := Tree.cut 5 ⟨7,100,100⟩ nonfork_missJ_above_aRLLLLLLLRRRRLProof nonfork_missJ_above_aRLLLLLLLRRRRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRRBox nonfork_missJ_above_aRLLLLLLLRRRRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRRL_checked nonfork_missJ_above_aRLLLLLLLRRRRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRRProof := Tree.cut 1 ⟨1138,1569,12000⟩ nonfork_missJ_above_aRLLLLLLLRRRLProof nonfork_missJ_above_aRLLLLLLLRRRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRRBox nonfork_missJ_above_aRLLLLLLLRRRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRRL_checked nonfork_missJ_above_aRLLLLLLLRRRR_checked

private def nonfork_missJ_above_aRLLLLLLLRRProof := Tree.cut 2 ⟨122,144,200⟩ nonfork_missJ_above_aRLLLLLLLRRLProof nonfork_missJ_above_aRLLLLLLLRRRProof
private theorem nonfork_missJ_above_aRLLLLLLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRRBox nonfork_missJ_above_aRLLLLLLLRRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRRL_checked nonfork_missJ_above_aRLLLLLLLRRR_checked

private def nonfork_missJ_above_aRLLLLLLLRProof := Tree.cut 4 ⟨36,163,500⟩ nonfork_missJ_above_aRLLLLLLLRLProof nonfork_missJ_above_aRLLLLLLLRRProof
private theorem nonfork_missJ_above_aRLLLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLRBox nonfork_missJ_above_aRLLLLLLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLRL_checked nonfork_missJ_above_aRLLLLLLLRR_checked

private def nonfork_missJ_above_aRLLLLLLLProof := Tree.cut 2 ⟨50,72,100⟩ nonfork_missJ_above_aRLLLLLLLLProof nonfork_missJ_above_aRLLLLLLLRProof
private theorem nonfork_missJ_above_aRLLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLLBox nonfork_missJ_above_aRLLLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLLL_checked nonfork_missJ_above_aRLLLLLLLR_checked

private def nonfork_missJ_above_aRLLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLBox 6 (I.right ⟨0,1,4⟩)
private def nonfork_missJ_above_aRLLLLLLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRBox 3 (I.left ⟨30,287,1000⟩)
private def nonfork_missJ_above_aRLLLLLLRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLBox 4 (I.left ⟨36,163,500⟩)
private def nonfork_missJ_above_aRLLLLLLRLLProof : Tree :=(.leaf [(0,60), (3,19), (4,12), (5,100)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLLBox nonfork_missJ_above_aRLLLLLLRLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLBox 4 (I.right ⟨36,163,500⟩)
private def nonfork_missJ_above_aRLLLLLLRLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRBox 1 (I.left ⟨1138,1569,12000⟩)
private def nonfork_missJ_above_aRLLLLLLRLRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRLBox 5 (I.left ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLLLLLLRLRLLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRLLBox 2 (I.left ⟨50,72,100⟩)
private def nonfork_missJ_above_aRLLLLLLRLRLLLProof : Tree :=(.leaf [(5,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRLLLBox nonfork_missJ_above_aRLLLLLLRLRLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRLLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRLLBox 2 (I.right ⟨50,72,100⟩)
private def nonfork_missJ_above_aRLLLLLLRLRLLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRLLRBox 4 (I.left ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLLLLLLRLRLLRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRLLRLBox 2 (I.left ⟨122,144,200⟩)
private def nonfork_missJ_above_aRLLLLLLRLRLLRLLProof : Tree :=(.leaf [(7,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRLLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRLLRLLBox nonfork_missJ_above_aRLLLLLLRLRLLRLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRLLRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRLLRLBox 2 (I.right ⟨122,144,200⟩)
private def nonfork_missJ_above_aRLLLLLLRLRLLRLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRLLRLRBox 6 (I.left ⟨1,2,8⟩)
private def nonfork_missJ_above_aRLLLLLLRLRLLRLRLProof : Tree :=
  (.cut 2 ⟨266,288,400⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 4 ⟨398,525,2000⟩ (.leaf [(0,1904), (8,10000), (11,5), (18,87)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,160), (9,1000), (11,3), (15,207), (18,249)]) (.leaf [(1,1), (9,50), (11,2)])))) 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,254), (9,1000), (11,6), (15,177), (18,341)]) (.leaf [(0,9), (1,3), (9,25), (11,3)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRLLRLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRLLRLRLBox nonfork_missJ_above_aRLLLLLLRLRLLRLRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRLLRLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRLLRLRBox 6 (I.right ⟨1,2,8⟩)
private def nonfork_missJ_above_aRLLLLLLRLRLLRLRRProof : Tree :=
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 4 ⟨398,525,2000⟩ 
  (.cut 2 ⟨266,288,400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,123), (9,250), (11,2), (15,500), (18,213)]) (.leaf [(11,1)])) (.leaf [(0,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(11,1)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRLLRLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRLLRLRRBox nonfork_missJ_above_aRLLLLLLRLRLLRLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRLLRLRProof := Tree.cut 6 ⟨1,2,8⟩ nonfork_missJ_above_aRLLLLLLRLRLLRLRLProof nonfork_missJ_above_aRLLLLLLRLRLLRLRRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRLLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRLLRLRBox nonfork_missJ_above_aRLLLLLLRLRLLRLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRLLRLRL_checked nonfork_missJ_above_aRLLLLLLRLRLLRLRR_checked

private def nonfork_missJ_above_aRLLLLLLRLRLLRLProof := Tree.cut 2 ⟨122,144,200⟩ nonfork_missJ_above_aRLLLLLLRLRLLRLLProof nonfork_missJ_above_aRLLLLLLRLRLLRLRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRLLRLBox nonfork_missJ_above_aRLLLLLLRLRLLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRLLRLL_checked nonfork_missJ_above_aRLLLLLLRLRLLRLR_checked

private def nonfork_missJ_above_aRLLLLLLRLRLLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRLLRBox 4 (I.right ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLLLLLLRLRLLRRProof : Tree :=
  (.cut 2 ⟨122,144,200⟩ (.leaf [(9,821), (11,6), (15,1000), (18,89)]) 
  (.cut 1 ⟨2276,2707,24000⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 2 ⟨266,288,400⟩ (.leaf [(11,2), (15,1000), (18,97)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(11,1)]))))) 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRLLRRBox nonfork_missJ_above_aRLLLLLLRLRLLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRLLRProof := Tree.cut 4 ⟨199,326,1000⟩ nonfork_missJ_above_aRLLLLLLRLRLLRLProof nonfork_missJ_above_aRLLLLLLRLRLLRRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRLLRBox nonfork_missJ_above_aRLLLLLLRLRLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRLLRL_checked nonfork_missJ_above_aRLLLLLLRLRLLRR_checked

private def nonfork_missJ_above_aRLLLLLLRLRLLProof := Tree.cut 2 ⟨50,72,100⟩ nonfork_missJ_above_aRLLLLLLRLRLLLProof nonfork_missJ_above_aRLLLLLLRLRLLRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRLLBox nonfork_missJ_above_aRLLLLLLRLRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRLLL_checked nonfork_missJ_above_aRLLLLLLRLRLLR_checked

private def nonfork_missJ_above_aRLLLLLLRLRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRLBox 5 (I.right ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLLLLLLRLRLRProof : Tree :=(.leaf [(11,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRLRBox nonfork_missJ_above_aRLLLLLLRLRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRLProof := Tree.cut 5 ⟨7,100,100⟩ nonfork_missJ_above_aRLLLLLLRLRLLProof nonfork_missJ_above_aRLLLLLLRLRLRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRLBox nonfork_missJ_above_aRLLLLLLRLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRLL_checked nonfork_missJ_above_aRLLLLLLRLRLR_checked

private def nonfork_missJ_above_aRLLLLLLRLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRBox 1 (I.right ⟨1138,1569,12000⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRBox 4 (I.left ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLBox 5 (I.left ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLBox 2 (I.left ⟨50,72,100⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLLProof : Tree :=(.leaf [(15,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLLBox nonfork_missJ_above_aRLLLLLLRLRRLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRRLLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLBox 2 (I.right ⟨50,72,100⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRBox 2 (I.left ⟨122,144,200⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRLProof : Tree :=
  (.cut 6 ⟨1,2,8⟩ (.leaf [(1,22), (4,1562), (9,10000), (11,67), (18,1078)]) 
  (.cut 1 ⟨2707,3138,24000⟩ (.leaf [(1,2), (4,106), (9,1000), (11,7), (18,105)]) (.leaf [(1,4), (4,100), (11,3), (18,44)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRLBox nonfork_missJ_above_aRLLLLLLRLRRLLRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRRLLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRBox 2 (I.right ⟨122,144,200⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRRBox 2 (I.left ⟨266,288,400⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRRLBox 6 (I.left ⟨1,2,8⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRRLLBox 1 (I.left ⟨2707,3138,24000⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLBox 3 (I.left ⟨60,317,2000⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLLProof : Tree :=(.leaf [(1,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLLBox nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLBox 3 (I.right ⟨60,317,2000⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRBox 5 (I.left ⟨14,107,200⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLBox 4 (I.left ⟨398,525,2000⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLLProof : Tree :=
  (.cut 6 ⟨2,3,16⟩ 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 2 ⟨532,554,800⟩ (.leaf [(8,1)]) (.leaf [(0,32306), (4,13755), (8,100000), (11,35), (18,1813)])) (.leaf [(0,86), (4,100), (18,9)])) 
  (.cut 5 ⟨28,121,400⟩ (.leaf [(0,48), (4,69), (18,100)]) 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 3 ⟨377,634,4000⟩ 
  (.cut 2 ⟨532,554,800⟩ (.leaf [(8,1)]) 
  (.cut 2 ⟨1086,1108,1600⟩ (.leaf [(0,276), (1,6), (4,299), (9,1000), (11,11), (18,550)]) 
  (.cut 5 ⟨149,242,800⟩ (.leaf [(0,37), (18,50)]) (.leaf [(0,263), (1,11), (4,183), (9,500), (11,14), (18,420)])))) (.leaf [(0,56), (4,43), (8,99), (11,2), (18,100)])) (.leaf [(0,516), (1,16), (4,685), (11,17), (12,20), (18,1000)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLLBox nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLBox 4 (I.right ⟨398,525,2000⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLRProof : Tree :=
  (.cut 6 ⟨2,3,16⟩ 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 5 ⟨28,121,400⟩ (.leaf [(18,1)]) 
  (.cut 3 ⟨377,634,4000⟩ 
  (.cut 2 ⟨532,554,800⟩ (.leaf [(15,25), (18,3)]) 
  (.cut 2 ⟨1086,1108,1600⟩ (.leaf [(4,257), (9,1000), (11,5), (15,247), (18,255)]) 
  (.cut 5 ⟨149,242,800⟩ (.leaf [(18,1)]) (.leaf [(0,140), (4,35), (9,1000), (11,3), (12,56), (15,545), (18,290)])))) (.leaf [(0,146), (4,93), (8,1000), (11,4), (13,46), (18,329)]))) (.leaf [(0,158), (4,1000), (11,5), (13,306), (18,969)])) 
  (.cut 5 ⟨28,121,400⟩ (.leaf [(18,1)]) 
  (.cut 1 ⟨5414,5845,48000⟩ 
  (.cut 3 ⟨377,634,4000⟩ 
  (.cut 5 ⟨149,242,800⟩ (.leaf [(18,1)]) (.leaf [(0,212), (1,34), (4,243), (11,33), (18,1000)])) (.leaf [(0,24), (4,27), (11,2), (18,100)])) (.leaf [(1,10), (4,473), (11,6), (12,114), (18,1000)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLRBox nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLProof := Tree.cut 4 ⟨398,525,2000⟩ nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLLProof nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLBox nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLL_checked nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLR_checked

private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRBox 5 (I.right ⟨14,107,200⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRRProof : Tree :=(.leaf [(1,100), (9,10000), (11,85), (12,481)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRRBox nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRProof := Tree.cut 5 ⟨14,107,200⟩ nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRLProof nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRBox nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRL_checked nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRR_checked

private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLProof := Tree.cut 3 ⟨60,317,2000⟩ nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLLProof nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLBox nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLL_checked nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLR_checked

private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRRLLBox 1 (I.right ⟨2707,3138,24000⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLRProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(4,100), (13,37), (18,73)]) (.leaf [(1,1), (4,25), (12,18)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRRLLRBox nonfork_missJ_above_aRLLLLLLRLRRLLRRLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLLProof := Tree.cut 1 ⟨2707,3138,24000⟩ nonfork_missJ_above_aRLLLLLLRLRRLLRRLLLProof nonfork_missJ_above_aRLLLLLLRLRRLLRRLLRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRRLLBox nonfork_missJ_above_aRLLLLLLRLRRLLRRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRRLLRRLLL_checked nonfork_missJ_above_aRLLLLLLRLRRLLRRLLR_checked

private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRRLBox 6 (I.right ⟨1,2,8⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLRProof : Tree :=
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ 
  (.cut 4 ⟨398,525,2000⟩ 
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 5 ⟨28,121,400⟩ (.leaf [(0,23), (3,15), (18,50)]) (.leaf [(0,58), (1,2), (4,37), (9,100), (11,3), (18,88)])) (.leaf [(0,46), (1,2), (3,13), (4,49), (11,2), (12,2), (18,100)])) (.leaf [(1,10), (4,142), (11,11), (13,60), (18,1000)])) (.leaf [(11,1)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRRLRBox nonfork_missJ_above_aRLLLLLLRLRRLLRRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRRLLRRLProof := Tree.cut 6 ⟨1,2,8⟩ nonfork_missJ_above_aRLLLLLLRLRRLLRRLLProof nonfork_missJ_above_aRLLLLLLRLRRLLRRLRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRRLBox nonfork_missJ_above_aRLLLLLLRLRRLLRRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRRLLRRLL_checked nonfork_missJ_above_aRLLLLLLRLRRLLRRLR_checked

private def nonfork_missJ_above_aRLLLLLLRLRRLLRRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLLRRBox 2 (I.right ⟨266,288,400⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLLRRRProof : Tree :=
  (.cut 6 ⟨1,2,8⟩ 
  (.cut 5 ⟨14,107,200⟩ 
  (.cut 4 ⟨398,525,2000⟩ (.leaf [(0,1)]) 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) (.leaf [(0,1848), (8,10000), (12,203), (13,559), (18,3314)]))) (.leaf [(0,200), (1,74), (11,71)])) 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,74), (12,9), (18,100)]) (.leaf [(11,1)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRRRBox nonfork_missJ_above_aRLLLLLLRLRRLLRRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRRLLRRProof := Tree.cut 2 ⟨266,288,400⟩ nonfork_missJ_above_aRLLLLLLRLRRLLRRLProof nonfork_missJ_above_aRLLLLLLRLRRLLRRRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRRBox nonfork_missJ_above_aRLLLLLLRLRRLLRRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRRLLRRL_checked nonfork_missJ_above_aRLLLLLLRLRRLLRRR_checked

private def nonfork_missJ_above_aRLLLLLLRLRRLLRProof := Tree.cut 2 ⟨122,144,200⟩ nonfork_missJ_above_aRLLLLLLRLRRLLRLProof nonfork_missJ_above_aRLLLLLLRLRRLLRRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLRBox nonfork_missJ_above_aRLLLLLLRLRRLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRRLLRL_checked nonfork_missJ_above_aRLLLLLLRLRRLLRR_checked

private def nonfork_missJ_above_aRLLLLLLRLRRLLProof := Tree.cut 2 ⟨50,72,100⟩ nonfork_missJ_above_aRLLLLLLRLRRLLLProof nonfork_missJ_above_aRLLLLLLRLRRLLRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLLBox nonfork_missJ_above_aRLLLLLLRLRRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRRLLL_checked nonfork_missJ_above_aRLLLLLLRLRRLLR_checked

private def nonfork_missJ_above_aRLLLLLLRLRRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRLBox 5 (I.right ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRLRProof : Tree :=(.leaf [(11,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLRBox nonfork_missJ_above_aRLLLLLLRLRRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRRLProof := Tree.cut 5 ⟨7,100,100⟩ nonfork_missJ_above_aRLLLLLLRLRRLLProof nonfork_missJ_above_aRLLLLLLRLRRLRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRLBox nonfork_missJ_above_aRLLLLLLRLRRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRRLL_checked nonfork_missJ_above_aRLLLLLLRLRRLR_checked

private def nonfork_missJ_above_aRLLLLLLRLRRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRLRRBox 4 (I.right ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLLLLLLRLRRRProof : Tree :=
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(9,1)]) 
  (.cut 2 ⟨122,144,200⟩ (.leaf [(1,90), (4,1704), (9,10000), (11,135), (18,1948)]) 
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 2 ⟨266,288,400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])) 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])))) 
  (.cut 6 ⟨1,2,8⟩ (.leaf [(1,166), (4,5000), (11,89), (12,1373), (18,3643)]) (.leaf [(1,4), (11,3), (18,50)]))))) (.leaf [(11,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRLRRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRRBox nonfork_missJ_above_aRLLLLLLRLRRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRLRRProof := Tree.cut 4 ⟨199,326,1000⟩ nonfork_missJ_above_aRLLLLLLRLRRLProof nonfork_missJ_above_aRLLLLLLRLRRRProof
private theorem nonfork_missJ_above_aRLLLLLLRLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRRBox nonfork_missJ_above_aRLLLLLLRLRRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRRL_checked nonfork_missJ_above_aRLLLLLLRLRRR_checked

private def nonfork_missJ_above_aRLLLLLLRLRProof := Tree.cut 1 ⟨1138,1569,12000⟩ nonfork_missJ_above_aRLLLLLLRLRLProof nonfork_missJ_above_aRLLLLLLRLRRProof
private theorem nonfork_missJ_above_aRLLLLLLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLRBox nonfork_missJ_above_aRLLLLLLRLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLRL_checked nonfork_missJ_above_aRLLLLLLRLRR_checked

private def nonfork_missJ_above_aRLLLLLLRLProof := Tree.cut 4 ⟨36,163,500⟩ nonfork_missJ_above_aRLLLLLLRLLProof nonfork_missJ_above_aRLLLLLLRLRProof
private theorem nonfork_missJ_above_aRLLLLLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRLBox nonfork_missJ_above_aRLLLLLLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRLL_checked nonfork_missJ_above_aRLLLLLLRLR_checked

private def nonfork_missJ_above_aRLLLLLLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRBox 3 (I.right ⟨30,287,1000⟩)
private def nonfork_missJ_above_aRLLLLLLRRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRRBox 4 (I.left ⟨36,163,500⟩)
private def nonfork_missJ_above_aRLLLLLLRRLProof : Tree :=(.leaf [(0,54), (2,2), (3,28), (5,100), (8,58), (11,1), (18,3)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRRLBox nonfork_missJ_above_aRLLLLLLRRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRRBox 4 (I.right ⟨36,163,500⟩)
private def nonfork_missJ_above_aRLLLLLLRRRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRRRBox 5 (I.left ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLLLLLLRRRLLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRRRLBox 2 (I.left ⟨50,72,100⟩)
private def nonfork_missJ_above_aRLLLLLLRRRLLProof : Tree :=(.leaf [(4,9), (11,2), (15,1000), (17,36), (18,2)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRRRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRRRLLBox nonfork_missJ_above_aRLLLLLLRRRLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRRRLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRRRLBox 2 (I.right ⟨50,72,100⟩)
private def nonfork_missJ_above_aRLLLLLLRRRLRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRRRLRBox 1 (I.left ⟨1138,1569,12000⟩)
private def nonfork_missJ_above_aRLLLLLLRRRLRLProof : Tree :=
  (.cut 4 ⟨199,326,1000⟩ 
  (.cut 2 ⟨122,144,200⟩ (.leaf [(11,3), (15,1000), (18,49)]) 
  (.cut 2 ⟨266,288,400⟩ 
  (.cut 6 ⟨1,2,8⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,122), (8,1000), (11,3), (18,205)]) (.leaf [(11,1)])) (.leaf [(0,166), (8,1000), (11,23), (18,336)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,198), (8,1000), (11,5), (18,284)]) (.leaf [(11,1)])))) (.leaf [(11,3), (18,50)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRRRLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRRRLRLBox nonfork_missJ_above_aRLLLLLLRRRLRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRRRLRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRRRLRBox 1 (I.right ⟨1138,1569,12000⟩)
private def nonfork_missJ_above_aRLLLLLLRRRLRRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRRRLRRBox 2 (I.left ⟨122,144,200⟩)
private def nonfork_missJ_above_aRLLLLLLRRRLRRLProof : Tree :=
  (.cut 4 ⟨199,326,1000⟩ (.leaf [(4,2850), (8,10000), (11,101), (18,2005)]) (.leaf [(4,185), (11,17), (15,1000), (18,242)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRRRLRRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRRRLRRLBox nonfork_missJ_above_aRLLLLLLRRRLRRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRRRLRRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRRRLRRBox 2 (I.right ⟨122,144,200⟩)
private def nonfork_missJ_above_aRLLLLLLRRRLRRRLBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRRRLRRRBox 4 (I.left ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLLLLLLRRRLRRRLProof : Tree :=
  (.cut 4 ⟨398,525,2000⟩ 
  (.cut 6 ⟨1,2,8⟩ 
  (.cut 2 ⟨266,288,400⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,52), (4,38), (8,100), (11,1), (18,72)]) (.leaf [(11,1)])) (.leaf [(0,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,42), (4,39), (11,3), (18,100)]) (.leaf [(11,1)]))) 
  (.cut 2 ⟨266,288,400⟩ 
  (.cut 6 ⟨1,2,8⟩ 
  (.cut 1 ⟨2707,3138,24000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,240), (4,277), (8,1000), (11,14), (18,662)]) (.leaf [(11,1)])) (.leaf [(4,100), (11,1), (12,27), (18,62)])) (.leaf [(4,12), (11,3), (12,3), (18,50)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,78), (11,1), (12,8), (18,100)]) (.leaf [(11,1)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRRRLRRRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRRRLRRRLBox nonfork_missJ_above_aRLLLLLLRRRLRRRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRRRLRRRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRRRLRRRBox 4 (I.right ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLLLLLLRRRLRRRRProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(11,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRRRLRRRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRRRLRRRRBox nonfork_missJ_above_aRLLLLLLRRRLRRRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRRRLRRRProof := Tree.cut 4 ⟨199,326,1000⟩ nonfork_missJ_above_aRLLLLLLRRRLRRRLProof nonfork_missJ_above_aRLLLLLLRRRLRRRRProof
private theorem nonfork_missJ_above_aRLLLLLLRRRLRRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRRRLRRRBox nonfork_missJ_above_aRLLLLLLRRRLRRRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRRRLRRRL_checked nonfork_missJ_above_aRLLLLLLRRRLRRRR_checked

private def nonfork_missJ_above_aRLLLLLLRRRLRRProof := Tree.cut 2 ⟨122,144,200⟩ nonfork_missJ_above_aRLLLLLLRRRLRRLProof nonfork_missJ_above_aRLLLLLLRRRLRRRProof
private theorem nonfork_missJ_above_aRLLLLLLRRRLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRRRLRRBox nonfork_missJ_above_aRLLLLLLRRRLRRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRRRLRRL_checked nonfork_missJ_above_aRLLLLLLRRRLRRR_checked

private def nonfork_missJ_above_aRLLLLLLRRRLRProof := Tree.cut 1 ⟨1138,1569,12000⟩ nonfork_missJ_above_aRLLLLLLRRRLRLProof nonfork_missJ_above_aRLLLLLLRRRLRRProof
private theorem nonfork_missJ_above_aRLLLLLLRRRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRRRLRBox nonfork_missJ_above_aRLLLLLLRRRLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRRRLRL_checked nonfork_missJ_above_aRLLLLLLRRRLRR_checked

private def nonfork_missJ_above_aRLLLLLLRRRLProof := Tree.cut 2 ⟨50,72,100⟩ nonfork_missJ_above_aRLLLLLLRRRLLProof nonfork_missJ_above_aRLLLLLLRRRLRProof
private theorem nonfork_missJ_above_aRLLLLLLRRRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRRRLBox nonfork_missJ_above_aRLLLLLLRRRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRRRLL_checked nonfork_missJ_above_aRLLLLLLRRRLR_checked

private def nonfork_missJ_above_aRLLLLLLRRRRBox : Nat → I := put nonfork_missJ_above_aRLLLLLLRRRBox 5 (I.right ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLLLLLLRRRRProof : Tree :=(.leaf [(11,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLLRRRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRRRRBox nonfork_missJ_above_aRLLLLLLRRRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLLRRRProof := Tree.cut 5 ⟨7,100,100⟩ nonfork_missJ_above_aRLLLLLLRRRLProof nonfork_missJ_above_aRLLLLLLRRRRProof
private theorem nonfork_missJ_above_aRLLLLLLRRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRRRBox nonfork_missJ_above_aRLLLLLLRRRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRRRL_checked nonfork_missJ_above_aRLLLLLLRRRR_checked

private def nonfork_missJ_above_aRLLLLLLRRProof := Tree.cut 4 ⟨36,163,500⟩ nonfork_missJ_above_aRLLLLLLRRLProof nonfork_missJ_above_aRLLLLLLRRRProof
private theorem nonfork_missJ_above_aRLLLLLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRRBox nonfork_missJ_above_aRLLLLLLRRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRRL_checked nonfork_missJ_above_aRLLLLLLRRR_checked

private def nonfork_missJ_above_aRLLLLLLRProof := Tree.cut 3 ⟨30,287,1000⟩ nonfork_missJ_above_aRLLLLLLRLProof nonfork_missJ_above_aRLLLLLLRRProof
private theorem nonfork_missJ_above_aRLLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLRBox nonfork_missJ_above_aRLLLLLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLRL_checked nonfork_missJ_above_aRLLLLLLRR_checked

private def nonfork_missJ_above_aRLLLLLLProof := Tree.cut 6 ⟨0,1,4⟩ nonfork_missJ_above_aRLLLLLLLProof nonfork_missJ_above_aRLLLLLLRProof
private theorem nonfork_missJ_above_aRLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLLBox nonfork_missJ_above_aRLLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLLL_checked nonfork_missJ_above_aRLLLLLLR_checked

private def nonfork_missJ_above_aRLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLLLLLBox 6 (I.right ⟨0,1,2⟩)
private def nonfork_missJ_above_aRLLLLLRProof : Tree :=
  (.cut 4 ⟨36,163,500⟩ (.leaf [(0,46), (2,2), (3,25), (5,100), (11,1)]) 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(2,2), (3,2), (9,95), (11,1), (15,100), (17,3)]) 
  (.cut 1 ⟨1138,1569,12000⟩ (.leaf [(0,26), (1,2), (5,100), (11,3), (18,48)]) 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 3 ⟨30,287,1000⟩ (.leaf [(0,384), (1,68), (3,383), (11,67), (18,1000), (20,3)]) (.leaf [(3,17), (11,4), (18,50)])) (.leaf [(11,1)])))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLRBox nonfork_missJ_above_aRLLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLLProof := Tree.cut 6 ⟨0,1,2⟩ nonfork_missJ_above_aRLLLLLLProof nonfork_missJ_above_aRLLLLLRProof
private theorem nonfork_missJ_above_aRLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLLBox nonfork_missJ_above_aRLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLLL_checked nonfork_missJ_above_aRLLLLLR_checked

private def nonfork_missJ_above_aRLLLLRBox : Nat → I := put nonfork_missJ_above_aRLLLLBox 1 (I.right ⟨569,1000,6000⟩)
private def nonfork_missJ_above_aRLLLLRProof : Tree :=
  (.cut 6 ⟨0,1,2⟩ 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(4,1)]) (.leaf [(1,66), (4,10000), (12,3029), (13,1255), (17,3387)])) (.leaf [(0,308), (1,56), (2,88), (4,1000), (11,59), (12,236), (18,490), (21,7)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLRBox nonfork_missJ_above_aRLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLLProof := Tree.cut 1 ⟨569,1000,6000⟩ nonfork_missJ_above_aRLLLLLProof nonfork_missJ_above_aRLLLLRProof
private theorem nonfork_missJ_above_aRLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLLBox nonfork_missJ_above_aRLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLLL_checked nonfork_missJ_above_aRLLLLR_checked

private def nonfork_missJ_above_aRLLLRBox : Nat → I := put nonfork_missJ_above_aRLLLBox 3 (I.right ⟨15,272,500⟩)
private def nonfork_missJ_above_aRLLLRProof : Tree :=
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 4 ⟨36,163,500⟩ (.leaf [(0,28), (3,9), (5,100), (7,10), (16,14)]) 
  (.cut 1 ⟨1138,1569,12000⟩ (.leaf [(0,32), (8,1000), (11,8), (12,8), (17,95)]) 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(2,2), (11,1), (15,100)]) 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(0,616), (4,1199), (8,10000), (11,173), (13,369), (17,2090)]) (.leaf [(11,1)]))))) (.leaf [(0,104), (2,170), (4,1000), (11,83), (13,123), (16,78), (17,14)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLRBox nonfork_missJ_above_aRLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLLProof := Tree.cut 3 ⟨15,272,500⟩ nonfork_missJ_above_aRLLLLProof nonfork_missJ_above_aRLLLRProof
private theorem nonfork_missJ_above_aRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLLBox nonfork_missJ_above_aRLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLLL_checked nonfork_missJ_above_aRLLLR_checked

private def nonfork_missJ_above_aRLLRBox : Nat → I := put nonfork_missJ_above_aRLLBox 4 (I.right ⟨18,145,250⟩)
private def nonfork_missJ_above_aRLLRProof : Tree :=
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(4,500), (9,10000), (10,1), (11,110), (17,1170)]) 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 1 ⟨1138,1569,12000⟩ (.leaf [(1,148), (9,100000), (11,735), (12,1356), (13,2019), (17,11046), (18,2984)]) 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(17,1)]) (.leaf [(17,1)]))) (.leaf [(10,1), (11,50), (17,625)]))) (.leaf [(1,1), (4,25), (11,2), (12,3), (17,25)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLRBox nonfork_missJ_above_aRLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLLProof := Tree.cut 4 ⟨18,145,250⟩ nonfork_missJ_above_aRLLLProof nonfork_missJ_above_aRLLRProof
private theorem nonfork_missJ_above_aRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLLBox nonfork_missJ_above_aRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLLL_checked nonfork_missJ_above_aRLLR_checked

private def nonfork_missJ_above_aRLRBox : Nat → I := put nonfork_missJ_above_aRLBox 2 (I.right ⟨25,47,50⟩)
private def nonfork_missJ_above_aRLRLBox : Nat → I := put nonfork_missJ_above_aRLRBox 4 (I.left ⟨18,145,250⟩)
private def nonfork_missJ_above_aRLRLLBox : Nat → I := put nonfork_missJ_above_aRLRLBox 6 (I.left ⟨0,1,2⟩)
private def nonfork_missJ_above_aRLRLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLBox 3 (I.left ⟨15,272,500⟩)
private def nonfork_missJ_above_aRLRLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLBox 4 (I.left ⟨36,163,500⟩)
private def nonfork_missJ_above_aRLRLLLLProof : Tree :=(.leaf [(0,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLLBox nonfork_missJ_above_aRLRLLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLBox 4 (I.right ⟨36,163,500⟩)
private def nonfork_missJ_above_aRLRLLLRLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRBox 4 (I.left ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLRLLLRLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRLBox 1 (I.left ⟨569,1000,6000⟩)
private def nonfork_missJ_above_aRLRLLLRLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRLLBox 1 (I.left ⟨1138,1569,12000⟩)
private def nonfork_missJ_above_aRLRLLLRLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRLLLBox 3 (I.left ⟨30,287,1000⟩)
private def nonfork_missJ_above_aRLRLLLRLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRLLLLBox 5 (I.left ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLRLLLRLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRLLLLLBox 1 (I.left ⟨2276,2707,24000⟩)
private def nonfork_missJ_above_aRLRLLLRLLLLLLProof : Tree :=
  (.cut 6 ⟨0,1,4⟩ 
  (.cut 6 ⟨0,1,8⟩ (.leaf [(0,236), (8,2500), (13,108), (15,235), (18,73)]) 
  (.cut 2 ⟨72,94,100⟩ 
  (.cut 2 ⟨144,166,200⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,11), (18,10)]) (.leaf [(0,156), (9,1000), (11,6), (15,133), (18,173)]))) (.leaf [(0,1)])) (.leaf [(14,1)]))) 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,108), (1,4), (11,1), (18,100)]) (.leaf [(0,4), (18,5)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRLLLLLLBox nonfork_missJ_above_aRLRLLLRLLLLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRLLLLLBox 1 (I.right ⟨2276,2707,24000⟩)
private def nonfork_missJ_above_aRLRLLLRLLLLLRProof : Tree :=
  (.cut 6 ⟨0,1,4⟩ 
  (.cut 6 ⟨0,1,8⟩ (.leaf [(0,2), (8,1000), (13,77), (18,52)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,82), (12,5), (13,23), (18,100)]) (.leaf [(0,22), (13,9), (18,25)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,200), (1,6), (18,95)]) (.leaf [(0,25), (1,7), (11,7)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRLLLLLRBox nonfork_missJ_above_aRLRLLLRLLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRLLLLLProof := Tree.cut 1 ⟨2276,2707,24000⟩ nonfork_missJ_above_aRLRLLLRLLLLLLProof nonfork_missJ_above_aRLRLLLRLLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRLLLLLBox nonfork_missJ_above_aRLRLLLRLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRLLLLLL_checked nonfork_missJ_above_aRLRLLLRLLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRLLLLBox 5 (I.right ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLRLLLRLLLLRProof : Tree :=(.leaf [(12,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRLLLLRBox nonfork_missJ_above_aRLRLLLRLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRLLLLProof := Tree.cut 5 ⟨7,100,100⟩ nonfork_missJ_above_aRLRLLLRLLLLLProof nonfork_missJ_above_aRLRLLLRLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRLLLLBox nonfork_missJ_above_aRLRLLLRLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRLLLLL_checked nonfork_missJ_above_aRLRLLLRLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRLLLBox 3 (I.right ⟨30,287,1000⟩)
private def nonfork_missJ_above_aRLRLLLRLLLRProof : Tree :=
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 1 ⟨2276,2707,24000⟩ 
  (.cut 6 ⟨0,1,4⟩ 
  (.cut 6 ⟨0,1,8⟩ (.leaf [(0,7518), (8,100000), (11,74), (13,2967), (18,3106)]) 
  (.cut 2 ⟨72,94,100⟩ 
  (.cut 3 ⟨317,574,2000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,11), (18,10)]) (.leaf [(0,22), (11,1), (15,100), (18,31)])) (.leaf [(0,164), (8,1000), (11,16), (18,225)])) (.leaf [(14,1)]))) (.leaf [(0,44), (11,3), (18,50)])) 
  (.cut 6 ⟨0,1,4⟩ 
  (.cut 6 ⟨0,1,8⟩ (.leaf [(0,98), (8,10000), (11,7), (12,58), (13,499), (18,535)]) 
  (.cut 3 ⟨317,574,2000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(0,39), (12,18), (18,50)]) (.leaf [(12,1)])) (.leaf [(0,118), (8,1000), (11,7), (12,40), (18,166)]))) (.leaf [(0,94), (11,5), (12,9), (18,100)]))) (.leaf [(11,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRLLLRBox nonfork_missJ_above_aRLRLLLRLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRLLLProof := Tree.cut 3 ⟨30,287,1000⟩ nonfork_missJ_above_aRLRLLLRLLLLProof nonfork_missJ_above_aRLRLLLRLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRLLLBox nonfork_missJ_above_aRLRLLLRLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRLLLL_checked nonfork_missJ_above_aRLRLLLRLLLR_checked

private def nonfork_missJ_above_aRLRLLLRLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRLLBox 1 (I.right ⟨1138,1569,12000⟩)
private def nonfork_missJ_above_aRLRLLLRLLRProof : Tree :=(.leaf [(0,152), (12,17), (13,100), (18,93)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRLLRBox nonfork_missJ_above_aRLRLLLRLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRLLProof := Tree.cut 1 ⟨1138,1569,12000⟩ nonfork_missJ_above_aRLRLLLRLLLProof nonfork_missJ_above_aRLRLLLRLLRProof
private theorem nonfork_missJ_above_aRLRLLLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRLLBox nonfork_missJ_above_aRLRLLLRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRLLL_checked nonfork_missJ_above_aRLRLLLRLLR_checked

private def nonfork_missJ_above_aRLRLLLRLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRLBox 1 (I.right ⟨569,1000,6000⟩)
private def nonfork_missJ_above_aRLRLLLRLRProof : Tree :=(.leaf [(14,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRLRBox nonfork_missJ_above_aRLRLLLRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRLProof := Tree.cut 1 ⟨569,1000,6000⟩ nonfork_missJ_above_aRLRLLLRLLProof nonfork_missJ_above_aRLRLLLRLRProof
private theorem nonfork_missJ_above_aRLRLLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRLBox nonfork_missJ_above_aRLRLLLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRLL_checked nonfork_missJ_above_aRLRLLLRLR_checked

private def nonfork_missJ_above_aRLRLLLRRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRBox 4 (I.right ⟨199,326,1000⟩)
private def nonfork_missJ_above_aRLRLLLRRLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRBox 5 (I.left ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLRLLLRRLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLBox 6 (I.left ⟨0,1,4⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLBox 1 (I.left ⟨569,1000,6000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLBox 1 (I.left ⟨1138,1569,12000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLBox 3 (I.left ⟨30,287,1000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLBox 6 (I.left ⟨0,1,8⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLBox 1 (I.left ⟨2276,2707,24000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLBox 2 (I.left ⟨72,94,100⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLBox 2 (I.left ⟨144,166,200⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLBox 2 (I.left ⟨288,310,400⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLBox 2 (I.left ⟨576,598,800⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLBox 1 (I.left ⟨4552,4983,48000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLLProof : Tree :=
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 4 ⟨1050,1177,4000⟩ 
  (.cut 2 ⟨1152,1174,1600⟩ (.leaf [(15,1)]) 
  (.cut 1 ⟨9104,9535,96000⟩ (.leaf [(15,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)])))) (.leaf [(8,100), (13,5), (18,71)])) (.leaf [(17,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLBox 1 (I.right ⟨4552,4983,48000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRBox 4 (I.left ⟨525,652,2000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLBox 4 (I.left ⟨1050,1177,4000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLLProof : Tree :=
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 2 ⟨1152,1174,1600⟩ 
  (.cut 1 ⟨9535,9966,96000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(12,1), (18,10)])) (.leaf [(8,1000), (13,54), (18,39)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(13,21), (18,100)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLLBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLBox 4 (I.right ⟨1050,1177,4000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRBox 1 (I.left ⟨9535,9966,96000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRLProof : Tree :=
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 2 ⟨1152,1174,1600⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)])) 
  (.cut 1 ⟨19070,19501,192000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)])))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRLBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRBox 1 (I.right ⟨9535,9966,96000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRRProof : Tree :=
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 2 ⟨1152,1174,1600⟩ 
  (.cut 2 ⟨2304,2326,3200⟩ 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) (.leaf [(8,50000), (13,2370), (18,3013)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)]))) (.leaf [(13,50), (18,37)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRRBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRProof := Tree.cut 1 ⟨9535,9966,96000⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRLProof nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRL_checked nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLProof := Tree.cut 4 ⟨1050,1177,4000⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLLProof nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLL_checked nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRBox 4 (I.right ⟨525,652,2000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRRProof : Tree :=(.leaf [(17,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRRBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRProof := Tree.cut 4 ⟨525,652,2000⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRLProof nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRL_checked nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLProof := Tree.cut 1 ⟨4552,4983,48000⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLBox 2 (I.right ⟨576,598,800⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRBox 4 (I.left ⟨525,652,2000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLBox 1 (I.left ⟨4552,4983,48000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLBox 4 (I.left ⟨1050,1177,4000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLBox 3 (I.left ⟨60,317,2000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLLProof : Tree :=(.leaf [(1,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLBox 3 (I.right ⟨60,317,2000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLRProof : Tree :=
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 1 ⟨9104,9535,96000⟩ 
  (.cut 2 ⟨1174,1196,1600⟩ 
  (.cut 4 ⟨2100,2227,8000⟩ (.leaf [(0,1)]) 
  (.cut 3 ⟨1011,1268,8000⟩ 
  (.cut 2 ⟨2348,2370,3200⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)])) 
  (.cut 6 ⟨0,1,16⟩ (.leaf [(15,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)])))) (.leaf [(0,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLProof := Tree.cut 3 ⟨60,317,2000⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLBox 4 (I.right ⟨1050,1177,4000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLRProof : Tree :=(.leaf [(9,4), (13,9), (15,100), (18,70)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLRBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLProof := Tree.cut 4 ⟨1050,1177,4000⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLLProof nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLBox 1 (I.right ⟨4552,4983,48000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLRProof : Tree :=(.leaf [(0,72), (13,100), (18,77)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLRBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLProof := Tree.cut 1 ⟨4552,4983,48000⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLLProof nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLL_checked nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRBox 4 (I.right ⟨525,652,2000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRRProof : Tree :=(.leaf [(17,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRRBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRProof := Tree.cut 4 ⟨525,652,2000⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRLProof nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRL_checked nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLProof := Tree.cut 2 ⟨576,598,800⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLLBox 2 (I.right ⟨288,310,400⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLRProof : Tree :=(.leaf [(0,106), (13,100), (18,99)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLLProof := Tree.cut 2 ⟨288,310,400⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLLLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLLLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLLLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLLBox 2 (I.right ⟨144,166,200⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLRProof : Tree :=(.leaf [(0,9), (13,50), (18,34)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLLProof := Tree.cut 2 ⟨144,166,200⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLLBox 2 (I.right ⟨72,94,100⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLLRProof : Tree :=(.leaf [(14,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLLProof := Tree.cut 2 ⟨72,94,100⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLLBox 1 (I.right ⟨2276,2707,24000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLLRProof : Tree :=(.leaf [(8,1000), (13,86), (18,63)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLLProof := Tree.cut 1 ⟨2276,2707,24000⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLLBox 6 (I.right ⟨0,1,8⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLLRProof : Tree :=
  (.cut 1 ⟨2276,2707,24000⟩ 
  (.cut 2 ⟨72,94,100⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)]))) (.leaf [(14,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(1,2), (12,17), (18,100)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLLProof := Tree.cut 6 ⟨0,1,8⟩ nonfork_missJ_above_aRLRLLLRRLLLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLBox 3 (I.right ⟨30,287,1000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRBox 6 (I.left ⟨0,1,8⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLBox 1 (I.left ⟨2276,2707,24000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLBox 2 (I.left ⟨72,94,100⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLBox 2 (I.left ⟨144,166,200⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLBox 2 (I.left ⟨288,310,400⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLBox 3 (I.left ⟨317,574,2000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLBox 2 (I.left ⟨576,598,800⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLBox 1 (I.left ⟨4552,4983,48000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLLProof : Tree :=
  (.cut 4 ⟨525,652,2000⟩ 
  (.cut 3 ⟨634,891,4000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)])) (.leaf [(0,460), (8,10000), (11,46), (12,182), (18,1075)])) (.leaf [(17,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLBox 1 (I.right ⟨4552,4983,48000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRBox 3 (I.left ⟨634,891,4000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLBox 4 (I.left ⟨525,652,2000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLBox 4 (I.left ⟨1050,1177,4000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLLProof : Tree :=
  (.cut 2 ⟨1152,1174,1600⟩ 
  (.cut 1 ⟨9535,9966,96000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(11,1), (18,100)])) 
  (.cut 3 ⟨1268,1525,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(12,1), (13,4), (18,25)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(12,11), (18,100)])))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(13,11), (18,50)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLBox 4 (I.right ⟨1050,1177,4000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRBox 2 (I.left ⟨1152,1174,1600⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRLProof : Tree :=
  (.cut 1 ⟨9535,9966,96000⟩ 
  (.cut 3 ⟨1268,1525,8000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)]))) 
  (.cut 3 ⟨1268,1525,8000⟩ 
  (.cut 2 ⟨2304,2326,3200⟩ 
  (.cut 1 ⟨19501,19932,192000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)]))) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)]))))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRBox 2 (I.right ⟨1152,1174,1600⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRRProof : Tree :=
  (.cut 1 ⟨9535,9966,96000⟩ 
  (.cut 3 ⟨1268,1525,8000⟩ 
  (.cut 1 ⟨19070,19501,192000⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)]))) (.leaf [(8,100000), (11,549), (13,5288), (18,12885)])) (.leaf [(13,4), (18,3)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRProof := Tree.cut 2 ⟨1152,1174,1600⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLProof := Tree.cut 4 ⟨1050,1177,4000⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLBox 4 (I.right ⟨525,652,2000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLRProof : Tree :=(.leaf [(17,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLProof := Tree.cut 4 ⟨525,652,2000⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRBox 3 (I.right ⟨634,891,4000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRRProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(11,1), (18,100)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRProof := Tree.cut 3 ⟨634,891,4000⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLProof := Tree.cut 1 ⟨4552,4983,48000⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLBox 2 (I.right ⟨576,598,800⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRBox 4 (I.left ⟨525,652,2000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLBox 1 (I.left ⟨4552,4983,48000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLBox 4 (I.left ⟨1050,1177,4000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLBox 3 (I.left ⟨634,891,4000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLLBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLBox 1 (I.left ⟨9104,9535,96000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLLProof : Tree :=
  (.cut 6 ⟨0,1,16⟩ (.leaf [(13,5), (15,100), (18,4)]) 
  (.cut 2 ⟨1174,1196,1600⟩ 
  (.cut 6 ⟨1,2,32⟩ (.leaf [(8,100), (12,2), (13,1), (18,5)]) 
  (.cut 3 ⟨1268,1525,8000⟩ 
  (.cut 4 ⟨2100,2227,8000⟩ (.leaf [(0,1)]) 
  (.cut 2 ⟨2348,2370,3200⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])))) 
  (.cut 2 ⟨2348,2370,3200⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)]))))) (.leaf [(0,1)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLLProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLBox 1 (I.right ⟨9104,9535,96000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLRProof : Tree :=
  (.cut 5 ⟨14,107,200⟩ (.leaf [(17,1)]) (.leaf [(17,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLProof := Tree.cut 1 ⟨9104,9535,96000⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLBox 3 (I.right ⟨634,891,4000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLRProof : Tree :=(.leaf [(0,502), (8,10000), (11,46), (12,223), (18,1105)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLProof := Tree.cut 3 ⟨634,891,4000⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLBox 4 (I.right ⟨1050,1177,4000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLRProof : Tree :=(.leaf [(8,100), (12,3), (13,9), (18,82)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLProof := Tree.cut 4 ⟨1050,1177,4000⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLBox 1 (I.right ⟨4552,4983,48000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLRProof : Tree :=(.leaf [(0,46), (12,11), (13,41), (18,50)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLProof := Tree.cut 1 ⟨4552,4983,48000⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRBox 4 (I.right ⟨525,652,2000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRRProof : Tree :=(.leaf [(17,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRProof := Tree.cut 4 ⟨525,652,2000⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLProof := Tree.cut 2 ⟨576,598,800⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLBox 3 (I.right ⟨317,574,2000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLRProof : Tree :=(.leaf [(0,624), (8,10000), (11,55), (13,324), (18,1221)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLProof := Tree.cut 3 ⟨317,574,2000⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLLBox 2 (I.right ⟨288,310,400⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLRProof : Tree :=(.leaf [(0,94), (12,23), (13,63), (18,100)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLLProof := Tree.cut 2 ⟨288,310,400⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLLBox 2 (I.right ⟨144,166,200⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLRProof : Tree :=(.leaf [(0,200), (13,97), (18,66)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLLProof := Tree.cut 2 ⟨144,166,200⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLLBox 2 (I.right ⟨72,94,100⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLLRProof : Tree :=(.leaf [(14,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLRBox nonfork_missJ_above_aRLRLLLRRLLLLRLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLLProof := Tree.cut 2 ⟨72,94,100⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLLProof nonfork_missJ_above_aRLRLLLRRLLLLRLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLLBox nonfork_missJ_above_aRLRLLLRRLLLLRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRLBox 1 (I.right ⟨2276,2707,24000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRLRProof : Tree :=
  (.cut 3 ⟨317,574,2000⟩ (.leaf [(8,100000), (11,37), (12,1126), (13,5077), (18,6253)]) (.leaf [(8,500), (11,2), (13,27), (18,49)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLRBox nonfork_missJ_above_aRLRLLLRRLLLLRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRLProof := Tree.cut 1 ⟨2276,2707,24000⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLLProof nonfork_missJ_above_aRLRLLLRRLLLLRLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRLBox nonfork_missJ_above_aRLRLLLRRLLLLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRLL_checked nonfork_missJ_above_aRLRLLLRRLLLLRLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLRRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLLRBox 6 (I.right ⟨0,1,8⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLLRRProof : Tree :=
  (.cut 1 ⟨2276,2707,24000⟩ 
  (.cut 2 ⟨72,94,100⟩ 
  (.cut 6 ⟨1,2,16⟩ 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(11,1)]))) (.leaf [(14,1)])) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(12,1)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRRBox nonfork_missJ_above_aRLRLLLRRLLLLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLLRProof := Tree.cut 6 ⟨0,1,8⟩ nonfork_missJ_above_aRLRLLLRRLLLLRLProof nonfork_missJ_above_aRLRLLLRRLLLLRRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLRBox nonfork_missJ_above_aRLRLLLRRLLLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLRL_checked nonfork_missJ_above_aRLRLLLRRLLLLRR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLLProof := Tree.cut 3 ⟨30,287,1000⟩ nonfork_missJ_above_aRLRLLLRRLLLLLProof nonfork_missJ_above_aRLRLLLRRLLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLLBox nonfork_missJ_above_aRLRLLLRRLLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLLBox 1 (I.right ⟨1138,1569,12000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLLRProof : Tree :=(.leaf [(13,20), (17,17)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLRBox nonfork_missJ_above_aRLRLLLRRLLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLLProof := Tree.cut 1 ⟨1138,1569,12000⟩ nonfork_missJ_above_aRLRLLLRRLLLLProof nonfork_missJ_above_aRLRLLLRRLLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLLBox nonfork_missJ_above_aRLRLLLRRLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLLL_checked nonfork_missJ_above_aRLRLLLRRLLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLLBox 1 (I.right ⟨569,1000,6000⟩)
private def nonfork_missJ_above_aRLRLLLRRLLRProof : Tree :=(.leaf [(14,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLRBox nonfork_missJ_above_aRLRLLLRRLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLLProof := Tree.cut 1 ⟨569,1000,6000⟩ nonfork_missJ_above_aRLRLLLRRLLLProof nonfork_missJ_above_aRLRLLLRRLLRProof
private theorem nonfork_missJ_above_aRLRLLLRRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLLBox nonfork_missJ_above_aRLRLLLRRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLLL_checked nonfork_missJ_above_aRLRLLLRRLLR_checked

private def nonfork_missJ_above_aRLRLLLRRLRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRLBox 6 (I.right ⟨0,1,4⟩)
private def nonfork_missJ_above_aRLRLLLRRLRProof : Tree :=
  (.cut 3 ⟨30,287,1000⟩ 
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 1 ⟨1138,1569,12000⟩ 
  (.cut 1 ⟨2276,2707,24000⟩ 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 3 ⟨377,634,4000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(11,1)])))) 
  (.cut 3 ⟨60,317,2000⟩ (.leaf [(1,1)]) 
  (.cut 5 ⟨14,107,200⟩ (.leaf [(18,1)]) (.leaf [(18,1)])))) (.leaf [(13,100), (18,73)])) (.leaf [(14,1)])) (.leaf [(11,4), (12,9), (18,100)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLRBox nonfork_missJ_above_aRLRLLLRRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRLProof := Tree.cut 6 ⟨0,1,4⟩ nonfork_missJ_above_aRLRLLLRRLLProof nonfork_missJ_above_aRLRLLLRRLRProof
private theorem nonfork_missJ_above_aRLRLLLRRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRLBox nonfork_missJ_above_aRLRLLLRRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRLL_checked nonfork_missJ_above_aRLRLLLRRLR_checked

private def nonfork_missJ_above_aRLRLLLRRRBox : Nat → I := put nonfork_missJ_above_aRLRLLLRRBox 5 (I.right ⟨7,100,100⟩)
private def nonfork_missJ_above_aRLRLLLRRRProof : Tree :=(.leaf [(12,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLLRRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRRBox nonfork_missJ_above_aRLRLLLRRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLLRRProof := Tree.cut 5 ⟨7,100,100⟩ nonfork_missJ_above_aRLRLLLRRLProof nonfork_missJ_above_aRLRLLLRRRProof
private theorem nonfork_missJ_above_aRLRLLLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRRBox nonfork_missJ_above_aRLRLLLRRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRRL_checked nonfork_missJ_above_aRLRLLLRRR_checked

private def nonfork_missJ_above_aRLRLLLRProof := Tree.cut 4 ⟨199,326,1000⟩ nonfork_missJ_above_aRLRLLLRLProof nonfork_missJ_above_aRLRLLLRRProof
private theorem nonfork_missJ_above_aRLRLLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLRBox nonfork_missJ_above_aRLRLLLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLRL_checked nonfork_missJ_above_aRLRLLLRR_checked

private def nonfork_missJ_above_aRLRLLLProof := Tree.cut 4 ⟨36,163,500⟩ nonfork_missJ_above_aRLRLLLLProof nonfork_missJ_above_aRLRLLLRProof
private theorem nonfork_missJ_above_aRLRLLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLLBox nonfork_missJ_above_aRLRLLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLLL_checked nonfork_missJ_above_aRLRLLLR_checked

private def nonfork_missJ_above_aRLRLLRBox : Nat → I := put nonfork_missJ_above_aRLRLLBox 3 (I.right ⟨15,272,500⟩)
private def nonfork_missJ_above_aRLRLLRProof : Tree :=
  (.cut 4 ⟨36,163,500⟩ (.leaf [(0,1)]) 
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 1 ⟨1138,1569,12000⟩ 
  (.cut 5 ⟨7,100,100⟩ (.leaf [(0,98), (8,1000), (11,6), (12,23), (17,62), (18,72)]) (.leaf [(11,1)])) (.leaf [(0,4300), (10,1), (12,3500), (17,5000)])) (.leaf [(12,1)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLRBox nonfork_missJ_above_aRLRLLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLLProof := Tree.cut 3 ⟨15,272,500⟩ nonfork_missJ_above_aRLRLLLProof nonfork_missJ_above_aRLRLLRProof
private theorem nonfork_missJ_above_aRLRLL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLLBox nonfork_missJ_above_aRLRLLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLLL_checked nonfork_missJ_above_aRLRLLR_checked

private def nonfork_missJ_above_aRLRLRBox : Nat → I := put nonfork_missJ_above_aRLRLBox 6 (I.right ⟨0,1,2⟩)
private def nonfork_missJ_above_aRLRLRProof : Tree :=(.leaf [(0,200), (1,18), (2,38), (11,19)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLRBox nonfork_missJ_above_aRLRLRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRLProof := Tree.cut 6 ⟨0,1,2⟩ nonfork_missJ_above_aRLRLLProof nonfork_missJ_above_aRLRLRProof
private theorem nonfork_missJ_above_aRLRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRLBox nonfork_missJ_above_aRLRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRLL_checked nonfork_missJ_above_aRLRLR_checked

private def nonfork_missJ_above_aRLRRBox : Nat → I := put nonfork_missJ_above_aRLRBox 4 (I.right ⟨18,145,250⟩)
private def nonfork_missJ_above_aRLRRProof : Tree :=(.leaf [(1,1150), (10,21), (11,1025), (12,4625), (17,25000)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRLRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRRBox nonfork_missJ_above_aRLRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRLRProof := Tree.cut 4 ⟨18,145,250⟩ nonfork_missJ_above_aRLRLProof nonfork_missJ_above_aRLRRProof
private theorem nonfork_missJ_above_aRLR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLRBox nonfork_missJ_above_aRLRProof = true := splitVerified (by decide) nonfork_missJ_above_aRLRL_checked nonfork_missJ_above_aRLRR_checked

private def nonfork_missJ_above_aRLProof := Tree.cut 2 ⟨25,47,50⟩ nonfork_missJ_above_aRLLProof nonfork_missJ_above_aRLRProof
private theorem nonfork_missJ_above_aRL_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRLBox nonfork_missJ_above_aRLProof = true := splitVerified (by decide) nonfork_missJ_above_aRLL_checked nonfork_missJ_above_aRLR_checked

private def nonfork_missJ_above_aRRBox : Nat → I := put nonfork_missJ_above_aRBox 4 (I.right ⟨9,136,125⟩)
private def nonfork_missJ_above_aRRProof : Tree :=(.leaf [(17,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_aRR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRRBox nonfork_missJ_above_aRRProof = true := by decide +kernel

private def nonfork_missJ_above_aRProof := Tree.cut 4 ⟨9,136,125⟩ nonfork_missJ_above_aRLProof nonfork_missJ_above_aRRProof
private theorem nonfork_missJ_above_aR_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) nonfork_missJ_above_aRBox nonfork_missJ_above_aRProof = true := splitVerified (by decide) nonfork_missJ_above_aRL_checked nonfork_missJ_above_aRR_checked

private def nonfork_missJ_above_aProof := Tree.cut 1 ⟨69,500,3000⟩ nonfork_missJ_above_aLProof nonfork_missJ_above_aRProof
private theorem nonfork_missJ_above_a_checked : verify (nonfork_missJ_above_aRows.map Row.polynomial) stripBox nonfork_missJ_above_aProof = true := splitVerified (by decide) nonfork_missJ_above_aL_checked nonfork_missJ_above_aR_checked

def nonfork_missJ_above_bRows : List Row := [.K, .sep, .V, .GM, .stripHi, .nonfork, .WgeJ]
private def nonfork_missJ_above_bProof : Tree :=(.leaf [(0,3600), (1,2400), (2,1500), (3,10000), (4,1), (5,2500), (6,2800)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_above_b_checked : verify (nonfork_missJ_above_bRows.map Row.polynomial) stripBox nonfork_missJ_above_bProof = true := by decide +kernel

def nonfork_missJ_belowRows : List Row := [.K, .P_e, .Quad, .bbase, .V, .spread, .vpair, .GM, .E, .markedF, .markedH, .rawH, .stripLo, .nonfork, .noJordCheap, .noJlamCheap, .rawHcheap, .lowBranch, .rawRateP]
private def nonfork_missJ_belowLBox : Nat → I := put stripBox 1 (I.left ⟨69,500,3000⟩)
private def nonfork_missJ_belowLProof : Tree :=
  (.cut 2 ⟨25,47,50⟩ 
  (.cut 4 ⟨9,136,125⟩ 
  (.cut 4 ⟨18,145,250⟩ (.leaf [(0,498), (2,905), (8,55), (9,882), (10,509), (13,75), (16,10000), (17,320)]) (.leaf [(1,54), (2,59), (8,42), (13,25), (17,200)])) (.leaf [(17,1)])) 
  (.cut 4 ⟨9,136,125⟩ 
  (.cut 4 ⟨18,145,250⟩ (.leaf [(0,11200), (1,1500), (2,150), (10,25000), (12,8), (13,750), (16,21625), (17,6200)]) (.leaf [(1,26), (3,35), (5,100), (13,7), (17,124)])) (.leaf [(17,1)])))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_belowL_checked : verify (nonfork_missJ_belowRows.map Row.polynomial) nonfork_missJ_belowLBox nonfork_missJ_belowLProof = true := by decide +kernel

private def nonfork_missJ_belowRBox : Nat → I := put stripBox 1 (I.right ⟨69,500,3000⟩)
private def nonfork_missJ_belowRLBox : Nat → I := put nonfork_missJ_belowRBox 4 (I.left ⟨9,136,125⟩)
private def nonfork_missJ_belowRLProof : Tree :=
  (.cut 4 ⟨18,145,250⟩ 
  (.cut 2 ⟨25,47,50⟩ 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 1 ⟨569,1000,6000⟩ (.leaf [(0,28), (4,13), (7,100), (17,44)]) (.leaf [(0,38), (1,12), (4,31), (6,100), (13,6), (15,17), (17,40)])) 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(1,26), (6,90), (11,1000), (13,16), (16,501)]) 
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 4 ⟨36,163,500⟩ (.leaf [(0,20), (1,2), (6,4), (10,100), (13,1)]) 
  (.cut 1 ⟨1138,1569,12000⟩ (.leaf [(0,96), (2,131), (13,12), (16,1000), (17,36)]) 
  (.cut 4 ⟨199,326,1000⟩ (.leaf [(0,966), (2,1766), (6,987), (10,10000), (13,178), (14,92), (17,356)]) (.leaf [(2,217), (13,22), (16,1000), (17,86)])))) (.leaf [(0,238), (1,172), (6,1000), (13,82), (15,81), (18,127)])))) 
  (.cut 3 ⟨15,272,500⟩ (.leaf [(0,200), (1,8), (2,12), (14,41), (17,160)]) 
  (.cut 4 ⟨36,163,500⟩ (.leaf [(0,1)]) (.leaf [(0,12300), (1,2200), (2,1300), (10,50000), (12,7), (13,1000), (14,1700), (17,5200)])))) (.leaf [(1,72), (13,36), (17,200), (18,85)]))
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_belowRL_checked : verify (nonfork_missJ_belowRows.map Row.polynomial) nonfork_missJ_belowRLBox nonfork_missJ_belowRLProof = true := by decide +kernel

private def nonfork_missJ_belowRRBox : Nat → I := put nonfork_missJ_belowRBox 4 (I.right ⟨9,136,125⟩)
private def nonfork_missJ_belowRRProof : Tree :=(.leaf [(17,1)])
set_option maxHeartbeats 0 in
private theorem nonfork_missJ_belowRR_checked : verify (nonfork_missJ_belowRows.map Row.polynomial) nonfork_missJ_belowRRBox nonfork_missJ_belowRRProof = true := by decide +kernel

private def nonfork_missJ_belowRProof := Tree.cut 4 ⟨9,136,125⟩ nonfork_missJ_belowRLProof nonfork_missJ_belowRRProof
private theorem nonfork_missJ_belowR_checked : verify (nonfork_missJ_belowRows.map Row.polynomial) nonfork_missJ_belowRBox nonfork_missJ_belowRProof = true := splitVerified (by decide) nonfork_missJ_belowRL_checked nonfork_missJ_belowRR_checked

private def nonfork_missJ_belowProof := Tree.cut 1 ⟨69,500,3000⟩ nonfork_missJ_belowLProof nonfork_missJ_belowRProof
private theorem nonfork_missJ_below_checked : verify (nonfork_missJ_belowRows.map Row.polynomial) stripBox nonfork_missJ_belowProof = true := splitVerified (by decide) nonfork_missJ_belowL_checked nonfork_missJ_belowR_checked

def nonfork_active_flat0Rows : List Row := [.K, .sep, .P_e, .Cp, .Quad, .V, .vpair, .GM, .markedF, .markedH, .rawM, .rawH, .nonfork, .pack, .packedTop, .rawHcheap, .phiHigh]
private def nonfork_active_flat0LBox : Nat → I := put stripBox 1 (I.left ⟨69,500,3000⟩)
private def nonfork_active_flat0LProof : Tree :=
  (.cut 2 ⟨25,47,50⟩ 
  (.cut 4 ⟨9,136,125⟩ (.leaf [(4,45), (7,1000), (12,16), (15,189), (16,28)]) (.leaf [(3,1)])) 
  (.cut 4 ⟨9,136,125⟩ 
  (.cut 4 ⟨18,145,250⟩ 
  (.cut 2 ⟨72,94,100⟩ (.leaf [(0,72), (4,13), (11,100), (12,6), (16,11)]) (.leaf [(0,1)])) (.leaf [(2,11), (3,11), (4,50), (12,16), (16,20)])) (.leaf [(3,1)])))
set_option maxHeartbeats 0 in
private theorem nonfork_active_flat0L_checked : verify (nonfork_active_flat0Rows.map Row.polynomial) nonfork_active_flat0LBox nonfork_active_flat0LProof = true := by decide +kernel

private def nonfork_active_flat0RBox : Nat → I := put stripBox 1 (I.right ⟨69,500,3000⟩)
private def nonfork_active_flat0RLBox : Nat → I := put nonfork_active_flat0RBox 4 (I.left ⟨9,136,125⟩)
private def nonfork_active_flat0RLLBox : Nat → I := put nonfork_active_flat0RLBox 4 (I.left ⟨18,145,250⟩)
private def nonfork_active_flat0RLLProof : Tree :=
  (.cut 2 ⟨25,47,50⟩ 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(2,26), (4,6), (6,149), (11,647), (12,18), (15,1000), (16,19)]) 
  (.cut 6 ⟨0,1,2⟩ 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 5 ⟨7,100,100⟩ 
  (.cut 1 ⟨569,1000,6000⟩ (.leaf [(4,1), (6,48), (7,93), (11,1000), (12,22), (16,52)]) (.leaf [(1,2), (4,14), (6,100), (12,6), (14,24), (16,11)])) (.leaf [(12,1)])) (.leaf [(2,14), (6,96), (8,1000), (9,470), (12,34), (16,61)])) (.leaf [(1,18), (2,44), (4,5), (5,236), (7,1000), (12,61), (16,87)]))) 
  (.cut 6 ⟨0,1,2⟩ 
  (.cut 2 ⟨72,94,100⟩ (.leaf [(0,108), (4,16), (11,100), (12,11), (14,1), (16,20)]) (.leaf [(14,1)])) (.leaf [(0,100), (1,9), (2,17), (4,4), (10,15), (12,10), (16,2)])))
set_option maxHeartbeats 0 in
private theorem nonfork_active_flat0RLL_checked : verify (nonfork_active_flat0Rows.map Row.polynomial) nonfork_active_flat0RLLBox nonfork_active_flat0RLLProof = true := by decide +kernel

private def nonfork_active_flat0RLRBox : Nat → I := put nonfork_active_flat0RLBox 4 (I.right ⟨18,145,250⟩)
private def nonfork_active_flat0RLRProof : Tree :=
  (.cut 2 ⟨25,47,50⟩ 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(4,11), (6,5), (11,100), (12,1)]) (.leaf [(1,8), (2,8), (4,61), (7,100), (12,16), (16,32)])) (.leaf [(1,10), (4,100), (6,64), (12,10), (13,13), (16,2)])) (.leaf [(2,8), (4,100), (6,54), (12,11), (16,3)])) (.leaf [(2,12), (4,100), (12,29), (14,71), (16,40)]))
set_option maxHeartbeats 0 in
private theorem nonfork_active_flat0RLR_checked : verify (nonfork_active_flat0Rows.map Row.polynomial) nonfork_active_flat0RLRBox nonfork_active_flat0RLRProof = true := by decide +kernel

private def nonfork_active_flat0RLProof := Tree.cut 4 ⟨18,145,250⟩ nonfork_active_flat0RLLProof nonfork_active_flat0RLRProof
private theorem nonfork_active_flat0RL_checked : verify (nonfork_active_flat0Rows.map Row.polynomial) nonfork_active_flat0RLBox nonfork_active_flat0RLProof = true := splitVerified (by decide) nonfork_active_flat0RLL_checked nonfork_active_flat0RLR_checked

private def nonfork_active_flat0RRBox : Nat → I := put nonfork_active_flat0RBox 4 (I.right ⟨9,136,125⟩)
private def nonfork_active_flat0RRProof : Tree :=(.leaf [(2,6), (3,25)])
set_option maxHeartbeats 0 in
private theorem nonfork_active_flat0RR_checked : verify (nonfork_active_flat0Rows.map Row.polynomial) nonfork_active_flat0RRBox nonfork_active_flat0RRProof = true := by decide +kernel

private def nonfork_active_flat0RProof := Tree.cut 4 ⟨9,136,125⟩ nonfork_active_flat0RLProof nonfork_active_flat0RRProof
private theorem nonfork_active_flat0R_checked : verify (nonfork_active_flat0Rows.map Row.polynomial) nonfork_active_flat0RBox nonfork_active_flat0RProof = true := splitVerified (by decide) nonfork_active_flat0RL_checked nonfork_active_flat0RR_checked

private def nonfork_active_flat0Proof := Tree.cut 1 ⟨69,500,3000⟩ nonfork_active_flat0LProof nonfork_active_flat0RProof
private theorem nonfork_active_flat0_checked : verify (nonfork_active_flat0Rows.map Row.polynomial) stripBox nonfork_active_flat0Proof = true := splitVerified (by decide) nonfork_active_flat0L_checked nonfork_active_flat0R_checked

def nonfork_active_loRows : List Row := [.K, .P_e, .Quad, .V, .vpair, .GM, .markedF, .markedH, .rawH, .stripLo, .nonfork, .phiW, .rawHcheap, .low, .floorFlat]
private def nonfork_active_loLBox : Nat → I := put stripBox 1 (I.left ⟨69,500,3000⟩)
private def nonfork_active_loLProof : Tree :=
  (.cut 2 ⟨25,47,50⟩ 
  (.cut 4 ⟨9,136,125⟩ (.leaf [(0,588), (1,222), (5,8258), (6,10000), (10,223), (11,253), (13,462)]) (.leaf [(13,1)])) 
  (.cut 4 ⟨9,136,125⟩ 
  (.cut 4 ⟨18,145,250⟩ (.leaf [(0,26), (1,2), (2,2), (7,100), (10,2), (11,1), (13,14)]) (.leaf [(1,26), (2,19), (10,20), (11,10), (13,200)])) (.leaf [(13,1)])))
set_option maxHeartbeats 0 in
private theorem nonfork_active_loL_checked : verify (nonfork_active_loRows.map Row.polynomial) nonfork_active_loLBox nonfork_active_loLProof = true := by decide +kernel

private def nonfork_active_loRBox : Nat → I := put stripBox 1 (I.right ⟨69,500,3000⟩)
private def nonfork_active_loRProof : Tree :=
  (.cut 4 ⟨9,136,125⟩ 
  (.cut 2 ⟨25,47,50⟩ 
  (.cut 4 ⟨18,145,250⟩ 
  (.cut 3 ⟨15,272,500⟩ 
  (.cut 4 ⟨36,163,500⟩ (.leaf [(0,54), (3,39), (5,100), (13,54)]) (.leaf [(0,72), (3,83), (4,8), (13,200), (14,1)])) 
  (.cut 2 ⟨50,72,100⟩ (.leaf [(1,26), (4,90), (8,1000), (10,16), (12,501)]) 
  (.cut 1 ⟨569,1000,6000⟩ 
  (.cut 4 ⟨36,163,500⟩ (.leaf [(0,20), (1,2), (4,4), (7,100), (10,1)]) (.leaf [(0,770), (1,382), (4,740), (7,10000), (10,248), (11,129), (13,544)])) (.leaf [(0,22), (1,16), (4,100), (10,8), (13,2), (14,5)])))) (.leaf [(1,176), (9,1), (10,88), (12,2000), (13,388)])) (.leaf [(0,6788), (1,812), (2,492), (8,10000), (10,644), (11,347), (13,2746), (14,365)])) (.leaf [(13,1)]))
set_option maxHeartbeats 0 in
private theorem nonfork_active_loR_checked : verify (nonfork_active_loRows.map Row.polynomial) nonfork_active_loRBox nonfork_active_loRProof = true := by decide +kernel

private def nonfork_active_loProof := Tree.cut 1 ⟨69,500,3000⟩ nonfork_active_loLProof nonfork_active_loRProof
private theorem nonfork_active_lo_checked : verify (nonfork_active_loRows.map Row.polynomial) stripBox nonfork_active_loProof = true := splitVerified (by decide) nonfork_active_loL_checked nonfork_active_loR_checked

end Numeric
-- END EXACT SEPARATORS

namespace Numeric
open Check

/-- Upstream mass, degree and price bounds, stated without any numerical
box coordinates. They suffice for the roots of 3000, 3003 and 3024. -/
structure RangeInputs (p : Point) : Prop where
  scale : 0 < p.s ∧ p.s ≤ 1/6
  price : 1/2 ≤ p.q ∧ p.q < 1
  opposite : 0 ≤ p.G ∧ 2*p.d ≤ p.A*p.G
  degree : p.G ≤ 2*p.X ∧ p.c ≤ p.m
  masses : 0 ≤ p.W ∧ p.P ≤ p.U ∧ p.Y ≤ p.U ∧ p.e ≤ p.P

private theorem rootBounds {p : Point} (h : RangeInputs p) (dl : 36/1000 ≤ p.d) (du : p.d ≤ 44/1000) :
    23/1000 ≤ p.s ∧ p.s ≤ 1/6 ∧ 1/2 ≤ p.q ∧ p.q ≤ 94/100 ∧
    3/100 ≤ p.X ∧ p.X ≤ 544/1000 ∧ 72/1000 ≤ p.G ∧ p.G ≤ 1088/1000 ∧
    7/100 ≤ p.P ∧ p.P ≤ 1 ∧ 0 ≤ p.W ∧ p.W ≤ 1/2 := by
  obtain ⟨⟨hs,smax⟩,⟨qmin,qmax⟩,⟨g0,opp⟩,⟨gx,cm⟩,w0,pu,yu,ep⟩ := h
  have ga := Rat.mul_le_mul_of_nonneg_right (show p.A ≤ 1/2 by unfold Point.A; grind) g0
  have sg := Rat.mul_nonneg (Rat.le_of_lt hs) g0
  have sd := Rat.mul_nonneg (Rat.le_of_lt hs) (show 0 ≤ p.d by grind)
  simp only [Point.U,Point.Y,Point.e] at pu yu ep
  simp only [Point.c,Point.β,Point.m] at cm
  have gmax : p.G ≤ 1088/1000 := by grind
  have qbound : p.q ≤ 94/100 := by
    apply Classical.byContradiction; intro hn
    have := Rat.mul_le_mul_of_nonneg_right
      (show p.A ≤ 6/100 by unfold Point.A; grind) g0
    grind
  grind

/-- In particular, no inward rounding of the top score or of `s=1/6`
is needed to pass from the representative to the arithmetic. -/
theorem rootCoverage {p : Point} (h : RangeInputs p)
    (dl : 36/1000 ≤ p.d) (du : p.d ≤ 44/1000) :
    Domain p gapBox ∧
    (36122/1000000 ≤ p.d → Domain p lowBox) ∧
    (36122/1000000 ≤ p.d → p.d ≤ 394/10000 → Domain p stripBox) := by
  obtain ⟨a,b,c,d,e,f,g,h',j,k,l,m⟩ := rootBounds h dl du
  constructor
  · intro i
    rcases i with _ | (_ | (_ | (_ | (_ | (_ | (_ | i))))))
    all_goals simp only [gapBox,Point.coord,I.Has] <;> grind
  constructor
  · intro dl' i
    rcases i with _ | (_ | (_ | (_ | (_ | (_ | (_ | i))))))
    all_goals simp only [lowBox,Point.coord,I.Has] <;> grind
  · intro dl' du' i
    rcases i with _ | (_ | (_ | (_ | (_ | (_ | (_ | i))))))
    all_goals simp only [stripBox,Point.coord,I.Has] <;> grind

private theorem single {p : Point} {r : Row} (h : 0 ≤ r.slack p) : Holds p [r] := by
  intro v hv; have : v=r := by simpa using hv
  subst v; exact h

private theorem join {p : Point} {x y : List Row} (h : Holds p x) (g : Holds p y) :
    Holds p (x++y) := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact h r hr
  · exact g r hr

/-- 2998's closed small-ratio box, `1.456 ≤ β ≤ 1.463, 0 ≤ W ≤ .001`.
The hypotheses are the upstream wing and moment inequalities, not
the result of a checker. -/
theorem smallRatio2998 {p : Point} (box : Domain p wingsShortBox)
    (rows : Holds p wingsShortRows) : False :=
  impossible box rows wingsShort_checked

/-- In the larger score box through `1.464`, a top missing the bottom
would require `J ≥ Y+P` by its paid row. Equality is excluded too. -/
theorem missingBottom2998 {p : Point} (box : Domain p wingsMissBox)
    (h : Holds p [.K,.sep,.P_e,.Quad,.vpair,.Gamma,.GM,.pairTwo]) : p.J < p.Y+p.P := by
  apply Classical.byContradiction
  intro hn
  have hm : 0 ≤ Row.noCheap.slack p := by change 0 ≤ p.J-p.Y-p.P; grind
  exact impossible box (combine h (single hm) (by decide)) wingsMiss_checked

/-- This is the actual `Q=0` branch of §2 (2992), distinct from the
positive-`Q` 3000 cutoff. `r` is the bottom-only triangle mass. -/
structure LeafThreeRows (p : Point) (r : Rat) : Prop where
  base : Holds p [.K,.sep,.V,.Vzero]
  bottomOnly : 0 < r → Holds p [.rposK,.rposC,.rposStar]
  lowBottom : r=0 → p.t ≤ p.β/3 → Holds p [.leaf3quad]

theorem leafThreeLowImpossible {p : Point} {r : Rat} (box : Domain p leafThreeBox)
    (hr : 0 ≤ r) (h : LeafThreeRows p r) (low : p.t ≤ p.β/3) : False := by
  by_cases pos : 0 < r
  · exact impossible box (combine h.base (h.bottomOnly pos) (by decide)) lsR_checked
  · have hc : 0 ≤ Row.low.slack p := by
      simp only [Row.slack,Point.t,Point.β] at low ⊢
      grind
    exact impossible box (combine h.base (join (h.lowBottom (by grind) low) (single hc))
      (by decide)) lsLow_checked

theorem leafThreeLowCutoff {p : Point} {r : Rat} (box : Domain p leafThreeBox)
    (hr : 0 ≤ r) (h : LeafThreeRows p r) (low : p.t ≤ p.β/3) : p.w < 27/1000 :=
  (leafThreeLowImpossible box hr h low).elim

/-- 3003's normalized missing-bottom hypothesis before eliminating `J`.
The last row of its numeric proof is the affine degree-surplus bound `GM`. -/
theorem topPriceGap3003 {p : Point} {price : Rat} (box : Domain p gapBox)
    (baseRows : Holds p [.K,.sep,.GM]) (hs : 0 < p.s) (he : 0 ≤ p.e) (hD : 0 ≤ p.D)
    (priceRow : price*p.D ≤ p.c) (_ceiling : price ≤ p.q)
    (missing : p.A < price → p.Y+1 ≤ 2*p.J+p.W ∧ p.s*p.e*p.J ≤ p.P*(p.C-p.s*(p.P+p.e))) :
    price ≤ p.q-min p.T (1/100) := by
  apply Classical.byContradiction; intro hn
  have m1 := Std.min_le_left (a := p.T) (b := (1/100 : Rat))
  have m2 := Std.min_le_right (a := p.T) (b := (1/100 : Rat))
  have hp : p.A < price := by simp only [Point.A,Point.T] at m1 hn ⊢; grind
  obtain ⟨miss,wing⟩ := missing hp
  have mass : p.P+p.J+p.W=1 := by simp only [Point.J,Point.U]; grind
  have hw := (box 6).2.1
  change (0:Rat) ≤ p.W*1 at hw
  have h1 : p.Y+p.P ≤ p.J := by grind
  have e := Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg (Rat.le_of_lt hs) he)
  have bound : 0 ≤ Row.gapLimit.slack p := by change 0 ≤ 1-p.Y-2*p.P; grind
  have wing' : 0 ≤ Row.gapWing.slack p := by change 0 ≤ p.P*(p.C-p.s*(2*p.e+p.P))-p.s*p.e*p.Y; grind
  have hh := Rat.mul_le_mul_of_nonneg_right (show p.q-1/100 ≤ price by grind) hD
  have high : 0 ≤ Row.highPrice.slack p := by change 0 ≤ p.c-(p.q-1/100)*p.D; grind
  exact impossible box (combine baseRows (join (single bound) (join (single wing') (single high)))
    (by decide)) gap_checked

/-- The two `cash` floors in 3000 lines 148–162 are used only for low
middle; the stronger `cashE` and cheap ordinary top row require `J<Y`. -/
structure LowRows (p : Point) : Prop where
  base : Holds p [.K,.J,.P_e,.U_Y,.Cp,.V,.spread,.vpair,.Gamma,.GM,.E,.ordinaryTop0]
  cash : p.t ≤ p.β/3 → Holds p [.cashY]
  cheap : p.t ≤ p.β/3 → p.J < p.Y → Holds p [.ordinaryTop,.cashE]

/-- 3000/3016: the `27/1000` is an absolute mass, not a fraction of `s`.
The root `36122/10^6 ≤ 3/2-β ≤ .044` contains `[1.456,y₀]`. -/
theorem lowMiddleCutoff3000 {p : Point} (box : Domain p lowBox) (h : LowRows p)
    (low : p.t ≤ p.β/3) : p.w < 27/1000 := by
  apply Classical.byContradiction; intro hn
  have l : 0 ≤ Row.low.slack p := by
    simp only [Row.slack,Point.t,Point.β] at low ⊢; grind
  have w : 0 ≤ Row.largeW.slack p := by change 0 ≤ p.w-27/1000; grind
  have both := join (join h.base (h.cash low)) (join (single l) (single w))
  by_cases cheap : p.J < p.Y
  · exact impossible box (combine both (h.cheap low cheap) (by decide)) low_cheap_checked
  · have j : 0 ≤ Row.missingWeak.slack p := by change 0 ≤ p.J-p.Y; grind
    exact impossible box (combine both (single j) (by decide)) low_notCheap_checked

def stripBase : List Row :=
  [.K,.sep,.P_e,.U_Y,.Cp,.Quad,.bbase,.V,.spread,.vpair,.Gamma,.chord,.GM,.E,
   .markedF,.markedH,.rawM,.rawH]
def cheapBase : List Row := [.pack,.packedTop,.rawHcheap,.rawRate,.rawRateP]

/-- The geometric input in the active branch. `φ` is normalized by `s`.
The paid bridge row and the two flat-support tests are independent of
the numerical exclusions and allow `φ=0`. -/
structure Active (p : Point) : Prop where
  flat : ∃ φ : Rat, 0 ≤ φ ∧ φ ≤ p.W ∧
    p.T*(p.J-p.Y+p.e-φ) ≤ p.A*p.k ∧
    (0 < φ → p.t ≤ p.β/3 ∧ 0 ≤ Row.floorFlat.slack p)

/-- Only guarded representative laws enter this structure. No strict
conclusion `Q<α`, `Ta/A>2K`, or `T>.01` is an input. -/
structure StripRows (p : Point) : Prop where
  base : Holds p stripBase
  cheap : p.J < p.Y+p.P → Holds p cheapBase
  high : p.β/3 < p.t → p.W ≤ p.J → Holds p [.quadHi,.unequalW1,.highA]
  anchors : p.J < p.Y+p.P → 2*p.K < p.T*p.a/p.A → 1/100 < p.T →
    Holds p [.noJordCheap,.noJlamCheap] ∨ Active p

/-- 3024's three forced invariants on its entire rational score enclosure.
`w ≥ s/100` and `w ≤ .0475` are closed; all three conclusions are strict. -/
theorem forcedInvariants3024 {p : Point} (box : Domain p stripBox) (h : StripRows p)
    (floor : p.s/100 ≤ p.w) (ceiling : p.w ≤ 475/10000) :
    p.Q < p.α ∧ 2*p.K < p.T*p.a/p.A ∧ 1/100 < p.T := by
  have s0 := (box 1).2.1
  change (69:Rat) ≤ p.s*3000 at s0
  have q1 := (box 2).2.2
  change p.q*50 ≤ (47:Rat) at q1
  have hs : 0 < p.s := by grind
  have hA : 0 < p.A := by unfold Point.A; grind
  have lo : 0 ≤ Row.stripLo.slack p := by
    change 0 ≤ p.W-1/100
    apply Classical.byContradiction; intro hn
    have := Rat.mul_lt_mul_of_pos_left (show p.W < 1/100 by grind) hs
    unfold Point.w at floor; grind
  have hi : 0 ≤ Row.stripHi.slack p := by change 0 ≤ 475/10000-p.w; grind
  have base := join h.base (join (single lo) (single hi))
  have tpos : 1/100 < p.T := by
    apply Classical.byContradiction; intro hn
    have tt : 0 ≤ Row.tinyT.slack p := by
      have := (filterTinyT p.q).1 (show p.T ≤ 1/100 by grind)
      change 0 ≤ 505/1000-p.q; grind
    exact impossible box (combine base (single tt) (by decide)) tinyT_checked
  have big : 2*p.K < p.T*p.a/p.A := by
    apply Classical.byContradiction; intro hn
    have scalar := (filterSmallH (s := p.s) (q := p.q) (T := p.T) (A := p.A)
      (a := p.a) (K := p.K) (G := p.G) (d := p.d) (U := p.U) hs hA rfl rfl rfl).1.1
      (show p.T*p.a/p.A ≤ 2*p.K by grind)
    have sm : 0 ≤ Row.smallH.slack p := by
      change 0 ≤ 2*p.A*(p.A*p.G-2*p.d)-p.T*p.U; grind
    exact impossible box (combine base (single sm) (by decide)) smallH_checked
  refine ⟨?_,big,tpos⟩
  apply Classical.byContradiction; intro hn
  have j : p.Y ≤ p.J := by
    apply Classical.byContradiction; intro hneg
    have := Rat.mul_lt_mul_of_pos_left (show p.J < p.Y by grind) hs
    change ¬p.s*p.J < p.s*p.Y at hn; grind
  have nf : 0 ≤ Row.nonfork.slack p := by change 0 ≤ p.J-p.Y; grind
  have cheap : p.J < p.Y+p.P := by
    apply Classical.byContradiction; intro hn'
    have nc : 0 ≤ Row.noCheap.slack p := by change 0 ≤ p.J-p.Y-p.P; grind
    exact impossible box (combine base (single nc) (by decide)) nonfork_noCheap_checked
  have cb := join (join base (single nf)) (h.cheap cheap)
  rcases h.anchors cheap big tpos with miss | active
  · have c := join cb miss
    by_cases high : p.β/3 < p.t
    · by_cases order : p.W ≤ p.J
      · have hb : 0 ≤ Row.highBranch.slack p := by
          simp only [Row.slack,Point.β,Point.t] at high ⊢; grind
        exact impossible box (combine c (join (h.high high order) (single hb))
          (by decide)) nonfork_missJ_above_a_checked
      · have o : 0 ≤ Row.WgeJ.slack p := by change 0 ≤ p.W-p.J; grind
        exact impossible box (combine c (single o) (by decide)) nonfork_missJ_above_b_checked
    · have l : 0 ≤ Row.lowBranch.slack p := by
        simp only [Row.slack,Point.β,Point.t] at high ⊢; grind
      exact impossible box (combine c (single l) (by decide)) nonfork_missJ_below_checked
  · obtain ⟨φ,hφ,hφw,bridge,flat⟩ := active.flat
    by_cases positive : 0 < φ
    · obtain ⟨order,f⟩ := flat positive
      have l : 0 ≤ Row.low.slack p := by
        simp only [Row.slack,Point.β,Point.t] at order ⊢; grind
      have hm := Rat.mul_le_mul_of_nonneg_left hφw (show 0 ≤ p.T by grind)
      have pw : 0 ≤ Row.phiW.slack p := by change 0 ≤ p.A*p.k-p.T*(p.J-p.Y+p.e-p.W); grind
      exact impossible box (combine cb (join (single pw) (join (single l) (single f)))
        (by decide)) nonfork_active_lo_checked
    · have z : φ=0 := by grind
      subst φ
      have ph : 0 ≤ Row.phiHigh.slack p := by change 0 ≤ p.A*p.k-p.T*(p.J-p.Y+p.e); grind
      exact impossible box (combine cb (single ph) (by decide)) nonfork_active_flat0_checked

end Numeric


end Erdos1033.SlotBounds
