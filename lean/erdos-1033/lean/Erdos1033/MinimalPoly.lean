import Erdos1033.Bisection

namespace Erdos1033
open Lean.Grind

def P {K : Type} [Ring K] (x : K) : K :=
  ((((((384*x+1744)*x-832)*x-86712)*x+379016)*x-697963)*x+617212)*x-215708

/-- `d^7 P(k/d)`, using integer arithmetic even when `d` is large. -/
def cleared (k d : Int) : Int :=
  384*k^7 + 1744*k^6*d - 832*k^5*d^2 - 86712*k^4*d^3
    + 379016*k^3*d^4 - 697963*k^2*d^5 + 617212*k*d^6 - 215708*d^7

theorem endpointSigns :
    cleared 14600 10000 < 0 ∧ cleared 14638 10000 < 0 ∧
    0 < cleared 14639 10000 ∧ 0 < cleared 14640 10000 ∧
    0 < cleared 14649 10000 ∧ cleared 14650 10000 < 0 ∧
    cleared 14682 10000 < 0 ∧ 0 < cleared 14683 10000 ∧
    0 < cleared 14700 10000 := by decide

theorem tightSigns :
    cleared 1463877226961 1000000000000 < 0 ∧
    0 < cleared 1463877226962 1000000000000 := by decide

def yLo {K : Type} [Field K] : K := 1463877226961 / 1000000000000
def yHi {K : Type} [Field K] : K := 1463877226962 / 1000000000000

theorem tightRatSigns : P (yLo : Rat) < 0 ∧ 0 < P (yHi : Rat) := by decide +kernel

theorem tightWidth : (yHi : Rat)-yLo = 1/1000000000000 ∧
    (yHi : Rat)-yLo < 1/10000000000 := by decide +kernel

theorem clearedIdentity (k d : Int) (hd : d > 0) :
    (cleared k d : Rat) = (d : Rat)^7 * P ((k : Rat)/(d : Rat)) := by
  have hp := Rat.intCast_pos.mpr hd
  have hi := Field.mul_inv_cancel (show (d : Rat) ≠ 0 by grind)
  simp only [cleared,P,Rat.intCast_pow,Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,
    Rat.intCast_ofNat,Field.div_eq_mul_inv]
  grind only

section Ordered
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K]

def peval (p : List K) (x : K) : K :=
  match p with
  | [] => 0
  | a :: t => a + x * peval t x

private def quotientAt (p : List K) (r : K) : List K :=
  match p with
  | [] => []
  | _ :: t => peval t r :: quotientAt t r

private theorem division (p : List K) (x r : K) :
    peval p x - peval p r = (x-r)*peval (quotientAt p r) x := by
  induction p with
  | nil => simp only [peval, quotientAt]; grind
  | cons a t ih =>
    simp only [peval, quotientAt]
    grind

private theorem quotientRoot {p : List K} {x r : K} (hx : peval p x = 0)
    (hr : peval p r = 0) (hne : x ≠ r) : peval (quotientAt p r) x = 0 := by
  have h := division p x r
  grind

private def NonnegCoeffs (p : List K) := ∀ a ∈ p, 0 ≤ a

private theorem evalNonneg {p : List K} {x : K} (h : NonnegCoeffs p) (hx : 0 ≤ x) :
    0 ≤ peval p x := by
  induction p with
  | nil => simp only [peval]; grind
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    have := OrderedRing.mul_nonneg hx ht
    simp only [peval]; grind

private theorem quotientNonneg {p : List K} {x : K} (h : NonnegCoeffs p) (hx : 0 ≤ x) :
    NonnegCoeffs (quotientAt p x) := by
  induction p with
  | nil => simp [quotientAt, NonnegCoeffs]
  | cons a t ih =>
    have ht : NonnegCoeffs t := fun z hz => h z (by simp [hz])
    intro z hz
    rcases List.mem_cons.mp hz with he | he
    · subst z; exact evalNonneg ht hx
    · exact ih ht z he

private inductive PositiveTail : Nat → List K → Prop
  | zero {a t} : 0 < a → NonnegCoeffs t → PositiveTail 0 (a :: t)
  | succ {n t} (a : K) : PositiveTail n t → PositiveTail (n+1) (a :: t)

private theorem strictEval {p : List K} {x : K} (hp : PositiveTail 0 p) (hx : 0 ≤ x) :
    0 < peval p x := by
  cases hp with
  | zero ha ht =>
    have := OrderedRing.mul_nonneg hx (evalNonneg ht hx)
    simp only [peval]; grind

private theorem dropRoot {n : Nat} {p : List K} {r : K} (h : PositiveTail (n+1) p)
    (hr : 0 ≤ r) : PositiveTail n (quotientAt p r) := by
  induction n generalizing p with
  | zero =>
    cases h with
    | succ _ ht =>
      apply PositiveTail.zero (strictEval ht hr)
      cases ht with
      | zero ha ht =>
        apply quotientNonneg _ hr
        intro z hz
        rcases List.mem_cons.mp hz with he | he
        · subst z; grind
        · exact ht z he
  | succ n ih =>
    cases h with
    | succ a ht => exact .succ _ (ih ht)

private def shifted : List K :=
  [-3036205952,35274322432,-130878546048,153136807040,600520480,79086656,283424,384]

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
private theorem shiftIdentity (y : K) : peval shifted (50*y-73) = 50^7 * P y := by
  simp only [shifted, peval, P]
  grind

private theorem tail3 : PositiveTail 3 (shifted : List K) := by
  apply PositiveTail.succ
  apply PositiveTail.succ
  apply PositiveTail.succ
  apply PositiveTail.zero (by grind)
  simp only [NonnegCoeffs, List.mem_cons, List.not_mem_nil, or_false]
  grind

/-- No fourth distinct zero exists even on the whole half-line `[1.46,∞)`. -/
theorem noFourthRoot (a b c x : K) (ha : 73 ≤ 50*a) (hb : 73 ≤ 50*b)
    (hc : 73 ≤ 50*c) (hx : 73 ≤ 50*x) (ab : a < b) (bc : b < c)
    (pa : P a = 0) (pb : P b = 0) (pc : P c = 0) (px : P x = 0) :
    x = a ∨ x = b ∨ x = c := by
  let t (r : K) := 50*r-73
  have pos (v : K) (h : 73 ≤ 50*v) : 0 ≤ t v := by dsimp [t]; grind
  have root (v : K) (h : P v = 0) : peval shifted (t v) = 0 := by
    dsimp [t]; rw [shiftIdentity, h]; grind
  have inj (v w : K) (h : v ≠ w) : t v ≠ t w := by dsimp [t]; grind
  apply Classical.byContradiction
  intro h
  have ax := inj x a (by grind)
  have bx := inj x b (by grind)
  have cx := inj x c (by grind)
  have rb := quotientRoot (root b pb) (root a pa) (inj b a (by grind))
  have rc := quotientRoot (root c pc) (root a pa) (inj c a (by grind))
  have rx := quotientRoot (root x px) (root a pa) ax
  have rc' := quotientRoot rc rb (inj c b (by grind))
  have rx' := quotientRoot rx rb bx
  have rz := quotientRoot rx' rc' cx
  have hp := strictEval (dropRoot (dropRoot (dropRoot tail3 (pos a ha)) (pos b hb)) (pos c hc))
    (pos x hx)
  grind

/-- The intermediate-value property is the only completeness property needed here.
    In particular, we do not presume the rationals contain any of the roots. -/
def HasPolynomialIVT (K : Type) [Field K] [LE K] [LT K] : Prop :=
  ∀ (p : List K) (a b : K), a < b → peval p a * peval p b < 0 →
    ∃ x, a < x ∧ x < b ∧ peval p x = 0

private def coeffs : List K := [-215708,617212,-697963,379016,-86712,-832,1744,384]

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
private theorem atCoeffs (x : K) : peval coeffs x = P x := by
  simp only [peval, coeffs, P]; grind

theorem rootIsolation (ivt : HasPolynomialIVT K) :
    ∃ a b c : K, yLo < a ∧ a < yHi ∧ 14649/10000 < b ∧ b < 14650/10000 ∧
      14682/10000 < c ∧ c < 14683/10000 ∧ P a = 0 ∧ P b = 0 ∧ P c = 0 ∧
      (∀ x, 73 ≤ 50*x → P x = 0 → x = a ∨ x = b ∨ x = c) ∧
      (∀ x, 146/100 < x → x < 1464/1000 → P x = 0 → x = a) := by
  have iv (l u : K) (lt : l < u) (sg : P l * P u < 0) :
      ∃ x, l < x ∧ x < u ∧ P x = 0 := by
    simpa only [atCoeffs] using ivt coeffs l u lt (by simpa only [atCoeffs] using sg)
  obtain ⟨a, al, au, ar⟩ := iv yLo yHi (by unfold yLo yHi; grind)
    (by unfold yLo yHi P; grind)
  obtain ⟨b, bl, bu, br⟩ := iv (14649/10000) (14650/10000) (by grind) (by unfold P; grind)
  obtain ⟨c, cl, cu, cr⟩ := iv (14682/10000) (14683/10000) (by grind) (by unfold P; grind)
  have all := noFourthRoot a b c
  have h (x : K) (h : 73 ≤ 50*x) (r : P x = 0) := all x (by unfold yLo at al; grind)
    (by grind) (by grind) h (by unfold yHi at au; grind) (by grind) ar br cr r
  refine ⟨a,b,c,al,au,bl,bu,cl,cu,ar,br,cr,h,?_⟩
  intro x xl xu xr
  rcases h x (by grind) xr with ha | hb | hc <;> grind

end Ordered

private def pExpr : E :=
  let t := E.var 0
  ((((((384*t+1744)*t-832)*t-86712)*t+379016)*t-697963)*t+617212)*t-215708

private theorem polyLip (s : I) (l : 1 ≤ s.l) (h : s.h ≤ 2) : ∃ C, Lip P s C := by
  have ok : pExpr.within (fun _ => ⟨1,2⟩) (-100000000) 100000000 = true := by decide +kernel
  cases he : pExpr.range (fun _ => (⟨1,2⟩ : I)) with
  | none => simp [E.within,he] at ok
  | some r =>
    obtain ⟨C,c0,cc⟩ := E.lipschitz pExpr he
    have eval (t : Rat) : pExpr.val (fun _ => t) = P t := by
      change ((((((384*t+1744)*t+(-832))*t+(-86712))*t+379016)*t+(-697963))*t+617212)*t+(-215708) = P t
      unfold P; grind only
    refine ⟨C,c0,?_⟩
    intro x y d hx hy hd xy
    obtain ⟨xl,xh⟩ := hx; obtain ⟨yl,yh⟩ := hy
    simpa only [eval] using cc x y d ⟨by grind,by grind⟩ ⟨by grind,by grind⟩ hd xy

def rootStart : I :=
  ⟨14638772269613257139275579560532124000406/10^40,
   14638772269613257139275579560532124000407/10^40⟩

def y0Name : RootName P := bisectRoot P rootStart (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (polyLip _ (by decide +kernel) (by decide +kernel))

private def middleStart : I := ⟨14649/10000,14650/10000⟩
private def lastStart : I := ⟨14682/10000,14683/10000⟩

private def flipName (r : RootName (fun t => -P t)) : RootName P where
  box := r.box
  nonempty := r.nonempty
  contained := r.contained
  small := r.small
  zero eps ep := by
    obtain ⟨j,h⟩ := r.zero eps ep
    refine ⟨j,?_⟩; intro t ht; obtain ⟨ll,uu⟩ := h t ht
    unfold Within; grind only

def middleName : RootName P := flipName <| bisectRoot (fun t => -P t) middleStart
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by
    obtain ⟨C,c0,h⟩ := polyLip middleStart (by decide +kernel) (by decide +kernel)
    refine ⟨C,c0,?_⟩; intro x y d hx hy hd xy
    obtain ⟨ll,uu⟩ := h x y d hx hy hd xy; unfold Within; grind only)

def lastName : RootName P := bisectRoot P lastStart (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (polyLip _ (by decide +kernel) (by decide +kernel))

/-- Three disjoint, unconditionally inhabited Cauchy root names in the specified band. -/
theorem rootNamesSeparated : (146/100 : Rat) < (y0Name.box 0).l ∧
    yLo < (y0Name.box 0).l ∧ (y0Name.box 0).h < yHi ∧
    (yHi : Rat) < 1464/1000 ∧ 1464/1000 < (middleName.box 0).l ∧
    (middleName.box 0).h < (lastName.box 0).l ∧ (lastName.box 0).h < 147/100 := by
  decide +kernel

end Erdos1033
