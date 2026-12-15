import Std

/-!
Path A, 2987 S2–S4, 3039 §2 and 3054 §§1–4. This is the glue *after*
selection: the graphon inputs and each local refutation are explicit. A
candidate is never replaced in the case split. The target `y₀` is not
identified with its rational upper enclosure.
-/

set_option autoImplicit false
namespace Erdos1033.MasterGlue
open Lean.Grind

/-- Normalized integration on admissible observables. `typical` is a common
full-measure set; no linearity on non-integrable functions is required. -/
structure Mean (V F : Type) [Field F] where
  val : (V → F) → F
  integrable : (V → F) → Prop
  typical : V → Prop
  affine {f g h : V → F} (a b k : F) : integrable f → integrable g →
    (∀ i, typical i → h i = a * f i + b * g i + k) →
    integrable h ∧ val h = a * val f + b * val g + k

structure Star (F : Type) [Field F] where
  V : Type
  μ : Mean V F
  p : V → F  -- original-window price
  f : V → F  -- bottom-twin edge entry
  q : F      -- bottom price, not the top-only triangle mass
  oldWindowPrice : (V → F) → Prop

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

open Classical in
noncomputable def posPart (x : F) : F := if 0 ≤ x then x else 0

structure StarInputs (z : Star F) (m c s : F) : Prop where
  windows : z.oldWindowPrice z.p
  spoke : ∀ i, z.μ.typical i →
    (0 ≤ z.f i ∧ z.f i ≤ 1) ∧
    (0 < z.f i → z.q + z.p i ≤ 1) ∧ (z.f i < 1 → 1 ≤ z.q + z.p i)
  intF : z.μ.integrable z.f
  intRow : z.μ.integrable (fun i => z.f i * (1 - z.p i))
  intP : z.μ.integrable z.p
  degree : z.μ.val z.f = m
  row : z.μ.val (fun i => z.f i * (1 - z.p i)) = c
  total : z.μ.val z.p = 3*s

structure StarLaws (z : Star F) (m c s : F) : Prop where
  windows : z.oldWindowPrice z.p
  filling : ∀ i, z.μ.typical i →
    (z.p i < 1-z.q → z.f i = 1) ∧ (1-z.q < z.p i → z.f i = 0)
  gamma : c-z.q*m = z.μ.val (fun i => posPart (1-z.q-z.p i))
  excess : z.μ.val (fun i => posPart (z.p i-(1-z.q))) = c-z.q*m+3*s-(1-z.q)

/-- On the tie there is no restriction other than `0 ≤ f ≤ 1`: its
contribution to the product is zero even when the entry is fractional. -/
theorem s2_star_pointwise (p q f : F) (box : 0 ≤ f ∧ f ≤ 1)
    (occupied : 0 < f → q+p ≤ 1) (nonfull : f < 1 → 1 ≤ q+p) :
    (p < 1-q → f = 1) ∧ (1-q < p → f = 0) ∧
    f * (1-q-p) = posPart (1-q-p) := by
  have cheap : p < 1-q → f = 1 := by grind only
  have dear : 1-q < p → f = 0 := by grind only
  refine ⟨cheap, dear, ?_⟩
  unfold posPart
  split
  · by_cases tie : p = 1-q
    · rw [tie]; grind only
    · rw [cheap (by grind only)]; grind only
  · rw [dear (by grind only)]; grind only

private theorem posPart_balance (p a : F) :
    posPart (p-a) = posPart (a-p) + p - a := by
  unfold posPart
  split <;> split <;> grind only

/-- Both integral identities concern the *same* S2 price with the old-window
marginals. The fresh cut price from S4 does not occur here. -/
theorem s2_star_filling {z : Star F} {m c s : F} (h : StarInputs z m c s) :
    StarLaws z m c s := by
  have point i (hi : z.μ.typical i) :=
    s2_star_pointwise (z.p i) z.q (z.f i) (h.spoke i hi).1
      (h.spoke i hi).2.1 (h.spoke i hi).2.2
  let low := fun i => posPart (1-z.q-z.p i)
  let high := fun i => posPart (z.p i-(1-z.q))
  obtain ⟨lowInt, lowAvg⟩ := z.μ.affine (h := low) 1 (-z.q) 0 h.intRow h.intF
    (fun i hi => calc
      low i = z.f i * (1-z.q-z.p i) := (point i hi).2.2.symm
      _ = _ := by grind only)
  have gamma : c-z.q*m = z.μ.val low := by
    rw [h.row, h.degree] at lowAvg; grind only
  obtain ⟨_, highAvg⟩ := z.μ.affine (h := high) 1 1 (-(1-z.q)) lowInt h.intP
    (fun i _ => calc
      high i = low i + z.p i - (1-z.q) := posPart_balance _ _
      _ = _ := by grind only)
  refine ⟨h.windows, fun i hi => ⟨(point i hi).1, (point i hi).2.1⟩, gamma, ?_⟩
  rw [← gamma, h.total] at highAvg
  change z.μ.val high = c-z.q*m+3*s-(1-z.q)
  rw [highAvg]; grind only

def Closed (lo x hi : F) : Prop := lo ≤ x ∧ x ≤ hi
def TopScore (β : F) : Prop := 14606/10000 ≤ β ∧ β < 1463878/1000000

def SmallMass (s w : F) : Prop :=
  0 < w ∧ w ≤ (6/1000)*s ∧ Closed 0 (w/s) (6/1000)

def WideMass (s w : F) : Prop :=
  Closed ((6/1000)*s) w ((1/100)*s) ∧ Closed (6/1000) (w/s) (1/100) ∧
  Closed (13/100000) w (167/100000)

def BridgeMass (s w : F) : Prop := (1/100)*s ≤ w ∧ Closed (23/100000) w (485/10000)

inductive UpperPiece (s w : F) : Prop where
  | zero (eq : w = 0)
  | small (bounds : SmallMass s w)
  | wide (bounds : WideMass s w)
  | bridge (bounds : BridgeMass s w)
  | extension (bounds : Closed (485/10000) w (495/10000))
  | large (lo : 495/10000 ≤ w)

inductive Leaf4Band (β s w : F) : Prop where
  | low (score : Closed (263/182) β (182/125))
  | middle (score : Closed (182/125) β (14606/10000))
  | upper (score : TopScore β) (mass : UpperPiece s w)

private theorem normalize_band {s w l h : F} (hs : 0 < s)
    (band : Closed (l*s) w (h*s)) : Closed l (w/s) h := by
  have hn : s ≠ 0 := by grind only
  have cancel : (w/s)*s = w := by
    rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel hn, Semiring.mul_one]
  obtain ⟨lower, upper⟩ := band
  constructor
  · apply Classical.byContradiction; intro neg
    have := OrderedRing.mul_lt_mul_of_pos_right (show w/s < l by grind only) hs
    grind only
  · apply Classical.byContradiction; intro neg
    have := OrderedRing.mul_lt_mul_of_pos_right (show h < w/s by grind only) hs
    grind only

/-- Physical box for 3013 `wide`. Even the weaker floor `.023` suffices. -/
theorem ratio_absolute_box {s w : F} (floor : 23/1000 < s) (ceil : s ≤ 1/6)
    (slopes : Closed ((6/1000)*s) w ((1/100)*s)) :
    Closed (13/100000) w (167/100000) := by
  obtain ⟨lower, upper⟩ := slopes
  constructor <;> grind only

private theorem small_of_slopes {s w : F} (sp : 0 < s) (wp : 0 < w)
    (hi : w ≤ (6/1000)*s) : SmallMass s w :=
  ⟨wp, hi, normalize_band sp ⟨by grind only, hi⟩⟩

private theorem wide_of_slopes {s w : F} (floor : 23/1000 < s) (ceil : s ≤ 1/6)
    (slopes : Closed ((6/1000)*s) w ((1/100)*s)) : WideMass s w :=
  ⟨slopes, normalize_band (by grind only) slopes, ratio_absolute_box floor ceil slopes⟩

/-- Every point of each sloping face belongs to both neighboring source
domains, including their normalized and physical box constraints. -/
theorem sloping_seams_overlap {s : F} (floor : 23/1000 < s) (ceil : s ≤ 1/6) :
    (SmallMass s ((6/1000)*s) ∧ WideMass s ((6/1000)*s)) ∧
    (WideMass s ((1/100)*s) ∧ BridgeMass s ((1/100)*s)) := by
  have sp : 0 < s := by grind only
  have order : (6/1000)*s ≤ (1/100)*s := by grind only
  exact ⟨⟨small_of_slopes sp (by grind only) (Std.le_refl _),
      wide_of_slopes floor ceil ⟨Std.le_refl _, order⟩⟩,
    ⟨wide_of_slopes floor ceil ⟨order, Std.le_refl _⟩,
      ⟨Std.le_refl _, by grind only, by grind only⟩⟩⟩

/-- The coarse outward score enclosure implies the floor needed by *both*
absolute boxes, from the opposite-anchor budget in 3054 §4. -/
theorem upper_mass_floor {β s : F} (hβ : β < 1463878/1000000) (hs : 0 < s)
    (budget : 3/2-β < β*s) : 23/1000 < s := by
  have := OrderedRing.mul_lt_mul_of_pos_right hβ hs
  grind only

/-- The sharper root bracket in 3054 §0 gives its stated `.024676` floor;
one must not infer that stronger number from `1.463878` alone. -/
theorem manuscript_mass_floor {β s : F} (hβ : β < 1463877226962/1000000000000)
    (hs : 0 < s) (budget : 3/2-β < β*s) : 24676/1000000 < s := by
  have := OrderedRing.mul_lt_mul_of_pos_right hβ hs
  grind only

/-- All comparisons are against closed source bands, not rounded grid points.
There is deliberately no bound `w ≤ s` in this arithmetic theorem. -/
theorem leaf4_partition_of_floor {β s w : F} (lower : 263/182 < β)
    (upper : β < 1463878/1000000) (sp : 0 < s) (ceil : s ≤ 1/6) (wp : 0 ≤ w)
    (floor : 14606/10000 ≤ β → 23/1000 < s) : Leaf4Band β s w := by
  by_cases low : β ≤ 182/125
  · exact .low ⟨Std.le_of_lt lower, low⟩
  by_cases middle : β ≤ 14606/10000
  · exact .middle ⟨by grind only, middle⟩
  have top : 14606/10000 ≤ β := by grind only
  apply Leaf4Band.upper ⟨top, upper⟩
  have sf := floor top
  by_cases zero : w = 0
  · exact .zero zero
  by_cases small : w ≤ (6/1000)*s
  · exact .small (small_of_slopes sp (by grind only) small)
  by_cases wide : w ≤ (1/100)*s
  · exact .wide (wide_of_slopes sf ceil ⟨by grind only, wide⟩)
  by_cases bridge : w ≤ 485/10000
  · exact .bridge ⟨by grind only, by grind only, bridge⟩
  by_cases ext : w ≤ 495/10000
  · exact .extension ⟨by grind only, ext⟩
  exact .large (by grind only)

/-- The requested rational statement, including both absolute sides of 3013
and the physical lower edge of 3030. The extra floor is upper-strip only. -/
theorem leaf4_partition_exhaustive (β s w : Rat) (lower : 263/182 < β)
    (upper : β < 1463878/1000000) (sp : 0 < s) (ceil : s ≤ 1/6) (wp : 0 ≤ w)
    (floor : 14606/10000 ≤ β → 24676/1000000 < s) : Leaf4Band β s w :=
  leaf4_partition_of_floor lower upper sp ceil wp (fun ht => by have := floor ht; grind only)

/-- Data of one selected candidate. The four masses refer to a single chosen
interior subsequence; they are unused at the endpoint. The vertex space for
testing a cut is the space on which the S2 price lives. -/
structure Profile (F : Type) [Field F] where
  β : F
  m : F
  D : F
  s : F
  u : F
  q_m : F
  r : F
  w : F
  star : Star F
  degree : star.V → F
  entry : star.V → star.V → F
  aePair : (star.V → star.V → Prop) → Prop
  measurableCut : (star.V → Bool) → Prop
  capacity₀ : {k : star.V → Bool // measurableCut k} → F
  capacity₁ : {k : star.V → Bool // measurableCut k} → F

def Profile.t (x : Profile F) : F := x.β - x.m - x.D
def Profile.c (x : Profile F) : F := 1/2 - x.β*x.s
abbrev Profile.Cut (x : Profile F) := {k : x.star.V → Bool // x.measurableCut k}
def Profile.high (x : Profile F) (i j : x.star.V) : Prop :=
  0 < x.entry i j ∧ x.m+x.D < x.degree i + x.degree j
def Profile.globalCut (x : Profile F) (k : x.Cut) : Prop :=
  x.aePair fun i j => x.high i j → k.val i ≠ k.val j
def Endpoint (x : Profile F) : Prop := x.m < x.t ∧ x.t = x.D
def Interior (x : Profile F) : Prop := x.m < x.t ∧ x.t < x.D
def Saturated (x : Profile F) (k : x.Cut) : Prop :=
  (x.capacity₀ k = x.D ∧ x.D < x.capacity₁ k) ∨ (x.capacity₁ k = x.D ∧ x.D < x.capacity₀ k)

structure Active (x : Profile F) (y₀ : F) : Prop where
  above : 263/182 < x.β
  below : x.β < y₀
  masterHi : x.β ≤ 183/125

structure MasterContext (x : Profile F) (y₀ : F) : Prop extends Active x y₀ where
  star : StarLaws x.star x.m x.c x.s

/-- Upstream inputs only on the active interval. The S4 implication may use
its fresh cut price. The `r>0` exclusion is a structural argument, not a band test. -/
structure Selected (x : Profile F) : Prop where
  starInputs : StarInputs x.star x.m x.c x.s
  twoBottom : 2*x.m + x.D < x.β
  bottomRoot : x.β ≤ x.m + 2*x.D
  priceMass : 0 < 3*x.s ∧ 3*x.s < 1/2
  minRow : x.c ≤ x.m
  saturation : x.t = x.D → ∀ k, x.globalCut k → Saturated x k
  masses : Interior x → 0 < x.u ∧ 0 ≤ x.q_m ∧ 0 ≤ x.r ∧ 0 ≤ x.w ∧
    x.u + x.q_m + x.r + x.w = x.s
  noBottomOnly : Interior x → 0 < x.q_m → 0 < x.r → False
  opposite : Interior x → 0 < x.q_m → x.r = 0 → 0 < x.D + x.t - 1

def Leaf1 (x : Profile F) : Prop := Endpoint x ∧ ∃ k, x.globalCut k ∧ Saturated x k
def NoCutEndpoint (x : Profile F) : Prop := Endpoint x ∧ ¬ ∃ k, x.globalCut k
def Leaf2 (x : Profile F) : Prop := NoCutEndpoint x ∧
  (x.β ≤ 145269/100000 ∨ Closed (145269/100000) x.β (1464/1000))
def Leaf3 (x : Profile F) : Prop := Interior x ∧ x.q_m = 0

structure Leaf4 (x : Profile F) : Prop where
  interior : Interior x
  topOnly : 0 < x.q_m
  bottomOnly : x.r = 0
  size : 0 < x.s ∧ x.s ≤ 1/6
  neither : 0 ≤ x.w ∧ x.w < x.s
  floor : 23/1000 < x.s

/-- Stronger than starting at `11/8`: below or at the cutoff no S2–S4
witness is requested. Every surviving leaf retains `β < y₀`, not just the
rational enclosure, and has the star identities on its selected price. -/
theorem pathA_exhaustion {x : Profile F} {y₀ : F} (below : x.β < y₀)
    (enclosure : y₀ < 1463878/1000000) (select : Active x y₀ → Selected x) :
    x.β ≤ 263/182 ∨ MasterContext x y₀ ∧ (Leaf1 x ∨ Leaf2 x ∨ Leaf3 x ∨ Leaf4 x) := by
  by_cases cut : x.β ≤ 263/182
  · exact .inl cut
  have active : Active x y₀ := ⟨by grind only, below, by grind only⟩
  have h := select active
  refine .inr ⟨⟨active, s2_star_filling h.starInputs⟩, ?_⟩
  have ht : x.m < x.t ∧ x.t ≤ x.D := by
    have := h.twoBottom; have := h.bottomRoot
    unfold Profile.t; constructor <;> grind only
  by_cases endpt : x.t = x.D
  · have ep : Endpoint x := ⟨ht.1, endpt⟩
    by_cases cutExists : ∃ k, x.globalCut k
    · obtain ⟨k, hk⟩ := cutExists
      exact .inl ⟨ep, k, hk, h.saturation endpt k hk⟩
    · refine .inr (.inl ⟨⟨ep, cutExists⟩, ?_⟩)
      by_cases low : x.β ≤ 145269/100000
      · exact .inl low
      · exact .inr ⟨by grind only, by grind only⟩
  · have int : Interior x := ⟨ht.1, Std.lt_of_le_of_ne ht.2 endpt⟩
    obtain ⟨up, qp, rp, wp, total⟩ := h.masses int
    by_cases zero : x.q_m = 0
    · exact .inr (.inr (.inl ⟨int, zero⟩))
    have qpos : 0 < x.q_m := by grind only
    have rz : x.r = 0 := by have := h.noBottomOnly int qpos; grind only
    have size := h.priceMass
    have sp : 0 < x.s := by grind only
    have budget : 3/2 - x.β < x.β*x.s := by
      have hm := h.minRow; have hg := h.opposite int qpos rz
      unfold Profile.c at hm; unfold Profile.t at hg; grind only
    exact .inr (.inr (.inr ⟨int, qpos, rz, ⟨sp, by grind only⟩, ⟨wp, by grind only⟩,
      upper_mass_floor (Std.lt_trans below enclosure) sp budget⟩))

abbrev Refute4 (x : Profile F) (y₀ : F) (piece : Prop) : Prop :=
  MasterContext x y₀ → Leaf4 x → piece → False

abbrev RefuteUpper (x : Profile F) (y₀ : F) (piece : Prop) : Prop :=
  MasterContext x y₀ → Leaf4 x → TopScore x.β → piece → False

/-- Local proofs for a genuine strict subtarget, not assertions that the
displayed arithmetic boxes are empty. In particular `zero` may use `β < y₀`. -/
structure Refutations (x : Profile F) (y₀ : F) : Prop where
  lower : x.β ≤ 263/182 → False
  leaf1 : MasterContext x y₀ → Leaf1 x → False
  leaf2Low : MasterContext x y₀ → NoCutEndpoint x → x.β ≤ 145269/100000 → False
  leaf2High : MasterContext x y₀ → NoCutEndpoint x → Closed (145269/100000) x.β (1464/1000) → False
  leaf3 : MasterContext x y₀ → Leaf3 x → False
  low : Refute4 x y₀ (Closed (263/182) x.β (182/125))
  middle : Refute4 x y₀ (Closed (182/125) x.β (14606/10000))
  zero : RefuteUpper x y₀ (x.w = 0)
  small : RefuteUpper x y₀ (SmallMass x.s x.w)
  wide : RefuteUpper x y₀ (WideMass x.s x.w)
  bridge : RefuteUpper x y₀ (BridgeMass x.s x.w)
  extension : RefuteUpper x y₀ (Closed (485/10000) x.w (495/10000))
  large : RefuteUpper x y₀ (495/10000 ≤ x.w)

/-- `C` is the actual candidate type, not the set of free numeric tuples:
the producer of each refutation may use the underlying candidate `a`. -/
theorem erdos1033_from_leaves {C : Type} (data : C → Profile F) (y₀ : F)
    (enclosure : y₀ < 1463878/1000000)
    (select : ∀ a, Active (data a) y₀ → Selected (data a))
    (proofs : ∀ a, (data a).β < y₀ → Refutations (data a) y₀) :
    ¬ ∃ a : C, (data a).β < y₀ := by
  intro ⟨a, below⟩
  have h := proofs a below
  rcases pathA_exhaustion below enclosure (select a) with lower | ⟨ctx, l1 | l2 | l3 | l4⟩
  · exact h.lower lower
  · exact h.leaf1 ctx l1
  · obtain ⟨ep, lo | hi⟩ := l2
    · exact h.leaf2Low ctx ep lo
    · exact h.leaf2High ctx ep hi
  · exact h.leaf3 ctx l3
  · cases leaf4_partition_of_floor ctx.above (Std.lt_trans below enclosure) l4.size.1
        l4.size.2 l4.neither.1 (fun _ => l4.floor) with
    | low band => exact h.low ctx l4 band
    | middle band => exact h.middle ctx l4 band
    | upper score mass =>
      cases mass with
      | zero eq => exact h.zero ctx l4 score eq
      | small band => exact h.small ctx l4 score band
      | wide band => exact h.wide ctx l4 score band
      | bridge band => exact h.bridge ctx l4 score band
      | extension band => exact h.extension ctx l4 score band
      | large bound => exact h.large ctx l4 score bound


end Erdos1033.MasterGlue
