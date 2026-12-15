import AllNineBandsCoImportCheck
import Lean

/-! Indexed dispatch for the original Leaf 4 numerical models, in physical units.
The low/high index is the middle order, not the price. The wedge has a sloping
lower edge; the absolute mass windows alone do not describe the wedge. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.AllNineBandsUnifiedStripRefutation
open AllNineBands

abbrev BandIdx := Fin 9
inductive HalfIdx where | low | high deriving DecidableEq, Repr
/-- In order: noncheap, noforkcheap, smallH, empty, once, center. -/
abbrev BranchIdx := Fin 6

def slot (b : BandIdx) (h : HalfIdx) (br : BranchIdx) : Fin 108 :=
  ⟨12 * b.val + (match h with | .high => 0 | .low => 6) + br.val,
    by have := b.isLt; have := br.isLt; cases h <;> dsimp <;> omega⟩

def indices (i : Fin 108) : BandIdx × HalfIdx × BranchIdx :=
  (⟨i.val / 12, by have := i.isLt; omega⟩,
   if i.val % 12 < 6 then .high else .low, ⟨i.val % 6, by omega⟩)

def nativeRoot (b : BandIdx) (h : HalfIdx) (br : BranchIdx) : Root := rootAt (slot b h br)
def nativeIndices (r : Root) : BandIdx × HalfIdx × BranchIdx := indices (rootNumber r)

private theorem indices_slot (b : BandIdx) (h : HalfIdx) (br : BranchIdx) :
    indices (slot b h br) = (b, h, br) := by
  cases h <;> revert b br <;> decide +kernel

private theorem slot_indices (i : Fin 108) :
    slot (indices i).1 (indices i).2.1 (indices i).2.2 = i := by
  revert i; decide +kernel

/-- Inverse in both directions, on the imported native root type, not a census of labels. -/
theorem exact_native_roots :
    (∀ b h br, nativeIndices (nativeRoot b h br) = (b, h, br)) ∧
    (∀ r : Root, nativeRoot (nativeIndices r).1 (nativeIndices r).2.1 (nativeIndices r).2.2 = r) := by
  constructor
  · intro b h br
    unfold nativeIndices nativeRoot; rw [exact108Roots.1, indices_slot]
  · intro r
    unfold nativeRoot nativeIndices; rw [slot_indices, exact108Roots.2]

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Exactly the imported physical feasibility predicate, with its primitive assignment bound. -/
def All9NativeFeasible (b : BandIdx) (h : HalfIdx) (br : BranchIdx) : Prop :=
  ∃ u : Nat → F, (nativeRoot b h br).Feasible u

theorem all_108_roots_excluded :
    ∀ b h br, ¬ All9NativeFeasible (F := F) b h br := by
  rintro b h br ⟨u, hu⟩
  exact rootExcluded (nativeRoot b h br) u hu

def bandOf : Root → BandIdx
  | .band0Low _ | .band0High _ => 0
  | .band1Low _ | .band1High _ => 1
  | .band2 .. => 2 | .band3 .. => 3 | .band4 .. => 4 | .band5 .. => 5
  | .band6 .. => 6 | .band7 .. => 7 | .band8 .. => 8

theorem bandOf_nativeRoot (b : BandIdx) (h : HalfIdx) (br : BranchIdx) :
    bandOf (nativeRoot b h br) = b := by
  cases h <;> revert b br <;> decide +kernel

/-- Read the original primitive box. Only Band 0 low uses a record instead of an integer pair. -/
def primitiveInterval : Root → Nat → Option (Int × Int)
  | .band0High r, j => (Band0High.branch r).root.read j
  | .band0Low r, j =>
    ((Band0Low.Kernel.OctTree.get (Band0Low.rootBox r) j).map fun i => (i.lo, i.hi))
  | .band1High r, j => (Band1High.branch r).root.read j
  | .band1Low r, j => (Band1Low.branch r).root.read j
  | .band2 o r, j => (Band2Replay.branch o r).root.read j
  | .band3 o r, j => (Band3Replay.branch o r).root.read j
  | .band4 o r, j => (Band4V3.branch o r).root.read j
  | .band5 o r, j => (Band5Replay.branch o r).root.read j
  | .band6 o r, j => (Band6Replay.branch o r).root.read j
  | .band7 o r, j => (Band7Replay.branch o r).root.read j
  | .band8 o r, j => (Band8Replay.branch o r).root.read j

/-- Mass endpoints in the native 10⁻⁸ units. `original_boxes` checks the table against every root. -/
def massWindow : BandIdx → Int × Int
  | 0 => (13000,167000) | 1 => (23000,300000) | 2 => (300000,600000)
  | 3 => (600000,1000000) | 4 => (1000000,1800000) | 5 => (1800000,2700000)
  | 6 => (2700000,3400000) | 7 => (3400000,4000000) | 8 => (4000000,4950000)

set_option maxHeartbeats 2000000 in
theorem original_boxes (r : Root) :
    primitiveInterval r 1 = some (2300000,16666670) ∧
    primitiveInterval r 2 = some (50000000,94000000) ∧
    primitiveInterval r 6 = some (massWindow (bandOf r)) := by
  cases r <;> rename_i role <;> cases role <;> first | decide +kernel | (rename_i o; cases o <;> decide +kernel)

def InMassWindow (b : BandIdx) (w : F) : Prop :=
  Int.cast (massWindow b).1 ≤ 100000000*w ∧ 100000000*w ≤ Int.cast (massWindow b).2

/-- The verifier's closed mass window AND its slope rows; neither condition is dropped. -/
def InBand (b : BandIdx) (s w : F) : Prop :=
  InMassWindow b w ∧
    (if b = 0 then (3/500)*s ≤ w ∧ w ≤ s/100 else s/100 ≤ w)

/-- Edge 0 is the floor, edges 1–8 are shared, edge 9 is the ceiling. -/
def edge (s : F) : Nat → F
  | 0 => (3/500)*s | 1 => s/100 | 2 => 3/1000 | 3 => 6/1000 | 4 => 10/1000
  | 5 => 18/1000 | 6 => 27/1000 | 7 => 34/1000 | 8 => 40/1000 | _ => 495/10000

private theorem forBands {P : BandIdx → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) : ∀ b, P b
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5 | 6 => h6
  | 7 => h7 | 8 => h8

set_option maxHeartbeats 1000000 in
theorem interval_iff (b : BandIdx) {s w : F} (sl : 23/1000 ≤ s) (su : s ≤ 1666667/10000000) :
    InBand b s w ↔ edge s b.val ≤ w ∧ w ≤ edge s (b.val+1) := by
  revert b; apply forBands <;>
    simp +decide [InBand, InMassWindow, massWindow, edge] <;> grind only

private theorem step_lt (s : F) (sl : 23/1000 ≤ s) (su : s ≤ 1666667/10000000) :
    ∀ b : BandIdx, edge s b.val < edge s (b.val+1) := by
  apply forBands <;> change _ < _ <;> dsimp [edge] <;> grind only

private theorem edge_lt {s : F} (sl : 23/1000 ≤ s) (su : s ≤ 1666667/10000000)
    {i j : Nat} (h : i < j) (hj : j ≤ 9) : edge s i < edge s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := step_lt s sl su ⟨j, by omega⟩
    by_cases same : i = j
    · subst i; exact step
    · exact Std.lt_trans (ih (by omega) (by omega)) step

/-- Deterministic owner: an interior junction belongs to both bands; choose the lower one. -/
noncomputable def dispatchBand (s w : F) : BandIdx := by
  classical
  exact if w ≤ edge s 1 then 0 else if w ≤ edge s 2 then 1 else if w ≤ edge s 3 then 2
    else if w ≤ edge s 4 then 3 else if w ≤ edge s 5 then 4 else if w ≤ edge s 6 then 5
    else if w ≤ edge s 7 then 6 else if w ≤ edge s 8 then 7 else 8

theorem dispatch_mem {s w : F} (sl : 23/1000 ≤ s) (su : s ≤ 1666667/10000000)
    (wl : (3/500)*s ≤ w) (wu : w ≤ 495/10000) : InBand (dispatchBand s w) s w := by
  apply (interval_iff _ sl su).mpr
  unfold dispatchBand
  repeat' split
  all_goals dsimp [edge] at *; grind only

theorem exact_wedge {s w : F} (sl : 23/1000 ≤ s) (su : s ≤ 1666667/10000000) :
    (∃ b, InBand b s w) ↔ (3/500)*s ≤ w ∧ w ≤ 495/10000 := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨l,r⟩ := (interval_iff b sl su).mp hb
    have left : edge s 0 ≤ edge s b.val := by
      by_cases eq : b.val = 0
      · rw [eq]; exact Std.le_refl _
      · exact Std.le_of_lt (edge_lt sl su (by omega) (by have := b.isLt; omega))
    have right : edge s (b.val+1) ≤ edge s 9 := by
      by_cases eq : b.val+1 = 9
      · rw [eq]; exact Std.le_refl _
      · exact Std.le_of_lt (edge_lt sl su (by have := b.isLt; omega) (by decide))
    exact ⟨Std.le_trans left l, Std.le_trans r right⟩
  · rintro ⟨l,r⟩; exact ⟨_, dispatch_mem sl su l r⟩

/-- All eight adjacent intersections are exactly the indicated singleton. -/
theorem adjacent_intersection (j : Fin 8) {s w : F} (sl : 23/1000 ≤ s) (su : s ≤ 1666667/10000000) :
    InBand j.castSucc s w ∧ InBand j.succ s w ↔ w = edge s (j.val+1) := by
  rw [interval_iff _ sl su, interval_iff _ sl su]
  constructor
  · rintro ⟨⟨_,l⟩,r,_⟩; exact Std.le_antisymm l r
  · rintro rfl
    exact ⟨⟨Std.le_of_lt (step_lt s sl su j.castSucc), Std.le_refl _⟩,
           ⟨Std.le_refl _, Std.le_of_lt (step_lt s sl su j.succ)⟩⟩

theorem nonadjacent_disjoint (b c : BandIdx) {s w : F} (sl : 23/1000 ≤ s)
    (su : s ≤ 1666667/10000000) (apart : b.val+1 < c.val) :
    ¬ (InBand b s w ∧ InBand c s w) := by
  rintro ⟨hb,hc⟩
  have lt := edge_lt sl su apart (show c.val ≤ 9 by have := c.isLt; omega)
  exact (Std.not_le_of_gt lt) (Std.le_trans ((interval_iff c sl su).mp hc).1 ((interval_iff b sl su).mp hb).2)

/-- In the requested rectangle the wedge floor, and only the wedge floor, can fail. -/
theorem rectangle_point_iff {s w : F} (sl : 23/1000 ≤ s) (su : s ≤ 1666667/10000000)
    (_wl : 1/2000 ≤ w) (wu : w ≤ 495/10000) :
    (∃ b, InBand b s w) ↔ (3/500)*s ≤ w :=
  ⟨fun h => ((exact_wedge sl su).mp h).1, fun l => (exact_wedge sl su).mpr ⟨l,wu⟩⟩

theorem entire_rectangle_slice_iff {s : F} (sl : 23/1000 ≤ s) (su : s ≤ 1666667/10000000) :
    (∀ w : F, 1/2000 ≤ w → w ≤ 495/10000 → ∃ b, InBand b s w) ↔ s ≤ 1/12 := by
  constructor
  · intro all
    have l := ((exact_wedge sl su).mp (all (1/2000) (Std.le_refl _) (by grind only))).1
    grind only
  · intro hs w wl wu
    exact (exact_wedge sl su).mpr ⟨by grind only, wu⟩

/-- The first seam lies in the *clipped* rectangle exactly for `s ≥ 1/20`.
The other seven seams always lie in it; both neighboring bands own each one. -/
theorem rectangle_shared_iff (j : Fin 8) {s : F} (sl : 23/1000 ≤ s) (su : s ≤ 1666667/10000000) :
    (∃ w, 1/2000 ≤ w ∧ w ≤ 495/10000 ∧ InBand j.castSucc s w ∧ InBand j.succ s w) ↔
    j.val ≠ 0 ∨ 1/20 ≤ s := by
  have top : edge s (j.val+1) ≤ 495/10000 :=
    Std.le_of_lt (edge_lt sl su (j := 9) (by have := j.isLt; omega) (by decide))
  constructor
  · rintro ⟨w,wl,_,bands⟩
    rw [(adjacent_intersection j sl su).mp bands] at wl
    by_cases first : j.val = 0
    · rw [first] at wl; change 1/2000 ≤ s/100 at wl
      exact .inr (by grind only)
    · exact .inl first
  · intro test
    refine ⟨_, ?_, top, (adjacent_intersection j sl su).mpr rfl⟩
    by_cases first : j.val = 0
    · have h := test.resolve_left (by simp [first])
      rw [first]; change 1/2000 ≤ s/100; grind only
    · by_cases eq : j.val+1 = 2
      · rw [eq]; change (1/2000 : F) ≤ 3/1000; grind only
      · have lt := edge_lt sl su (show 2 < j.val+1 by omega)
          (show j.val+1 ≤ 9 by have := j.isLt; omega)
        exact Std.le_trans (show (1/2000 : F) ≤ edge s 2 by change (1/2000:F) ≤ 3/1000; grind only)
          (Std.le_of_lt lt)

theorem rectangle_counterexample :
    (23/1000 : Rat) ≤ 1/10 ∧ (1/10 : Rat) ≤ 1666667/10000000 ∧
    (1/2000 : Rat) ≤ 1/2000 ∧ (1/2000 : Rat) ≤ 495/10000 ∧
    ¬ ∃ b, InBand b (1/10 : Rat) (1/2000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have := ((exact_wedge (s := (1/10 : Rat)) (by decide +kernel) (by decide +kernel)).mp h).1
  exact (by decide +kernel : ¬ (3/500 : Rat)*(1/10) ≤ 1/2000) this

/-- The absolute root windows *do* cover the whole requested mass interval. -/
theorem rectangle_mass_windows (w : F) (wl : 1/2000 ≤ w) (wu : w ≤ 495/10000) :
    ∃ b, InMassWindow b w := by
  have h := dispatch_mem (s := (1/20 : F)) (by grind only) (by grind only) (by grind only) wu
  exact ⟨_, h.1⟩

def OtherInputs (r : Root) (u : Nat → F) : Prop :=
  ∀ j, j ≠ 6 → ∀ i, primitiveInterval r j = some i →
    Int.cast i.1 ≤ 100000000*u j ∧ 100000000*u j ≤ Int.cast i.2

/-- Evaluate the actual native static rows with their own lift, not a shared surrogate row list. -/
def NativeRows (r : Root) (u : Nat → F) : Prop :=
  let grid := fun j => 100000000*u j
  match r with
  | .band0High t => let m := Band0High.branch t
                    Band0High.C.Feasible Band0High.S m.rows.at? (Band0High.lift m grid)
  | .band0Low t => let m := Band0Low.model t
                   Band0Low.Kernel.AllPhysicalRowsSatisfied m (Band0Low.Kernel.liftPhysical m u)
  | .band1High t => let m := Band1High.branch t
                    Band1High.C.Feasible Band1High.S m.rows.at? (Band1High.lift m grid)
  | .band1Low t => let m := Band1Low.branch t
                   Band1Low.C.Feasible Band1Low.S m.rows.at? (Band1Low.lift m grid)
  | .band2 o t => let m := Band2Replay.branch o t
                  Band2Replay.C.Feasible Band2Replay.S m.rows.at? (Band2Replay.lift m grid)
  | .band3 o t => let m := Band3Replay.branch o t
                  Band3Replay.C.Feasible Band3Replay.S m.rows.at? (Band3Replay.lift m grid)
  | .band4 o t => let m := Band4V3.branch o t
                  Band4Replay.C.Feasible Band4Replay.S m.rows.at? (Band4Replay.lift m grid)
  | .band5 o t => let m := Band5Replay.branch o t
                  Band5Replay.C.Feasible Band5Replay.S m.rows.at? (Band5Replay.lift m grid)
  | .band6 o t => let m := Band6Replay.branch o t
                  Band6Replay.C.Feasible Band6Replay.S m.rows.at? (Band6Replay.lift m grid)
  | .band7 o t => let m := Band7Replay.branch o t
                  Band7Replay.C.Feasible Band7Replay.S m.rows.at? (Band7Replay.lift m grid)
  | .band8 o t => let m := Band8Replay.branch o t
                  Band8Replay.C.Feasible Band8Replay.S m.rows.at? (Band8Replay.lift m grid)

/-- Restore the missing mass/ratio hypotheses *on the same assignment* from its chosen band. -/
theorem native_of_dispatch (r : Root) (u : Nat → F) (sl : 23/1000 ≤ u 1)
    (inBand : InBand (bandOf r) (u 1) (u 6)) (box : OtherInputs r u) (rows : NativeRows r u) :
    r.Feasible u := by
  cases r with
  | band0High t =>
    obtain ⟨⟨l,h⟩,ratio⟩ := inBand
    change (3/500)*u 1 ≤ u 6 ∧ u 6 ≤ u 1/100 at ratio
    exact ⟨⟨by change Int.cast (13000 : Int) ≤ _ at l; grind only,
             by change _ ≤ Int.cast (167000 : Int) at h; grind only, ratio.1, by have := ratio.2; grind only⟩,
           box, rows⟩
  | band0Low t =>
    obtain ⟨⟨l,h⟩,ratio⟩ := inBand
    change (3/500)*u 1 ≤ u 6 ∧ u 6 ≤ u 1/100 at ratio
    refine ⟨⟨by change Int.cast (13000 : Int) ≤ _ at l; grind only,
              by change _ ≤ Int.cast (167000 : Int) at h; grind only⟩,
            ⟨by have := ratio.1; grind only, by have := ratio.2; grind only⟩, ?_, rows⟩
    intro j hj i hit
    have g := box j hj (i.lo,i.hi) (by dsimp [primitiveInterval]; rw [hit]; rfl)
    change Int.cast i.lo ≤ 100000000*u j ∧ 100000000*u j ≤ Int.cast i.hi at g
    unfold Band0Low.Kernel.scale
    grind only
  | band1High t =>
    obtain ⟨⟨l,h⟩,ratio⟩ := inBand
    change u 1/100 ≤ u 6 at ratio
    have hn : u 1 ≠ 0 := by grind only
    have eq : u 6 = u 1 * (u 6 / u 1) := by
      rw [Field.div_eq_mul_inv]; have := Field.mul_inv_cancel hn; grind only
    exact ⟨by change Int.cast (23000 : Int) ≤ _ at l; grind only,
           by change _ ≤ Int.cast (300000 : Int) at h; grind only,
           (Band1Low.ratioForm (by grind only) eq).mpr ratio, box, rows⟩
  | band1Low t =>
    obtain ⟨⟨l,h⟩,ratio⟩ := inBand
    exact ⟨by change Int.cast (23000 : Int) ≤ _ at l; grind only,
           by change _ ≤ Int.cast (300000 : Int) at h; grind only, ratio, box, rows⟩
  | band2 o t | band3 o t | band4 o t | band5 o t | band6 o t | band7 o t | band8 o t =>
    obtain ⟨⟨l,h⟩,_⟩ := inBand
    dsimp [bandOf, massWindow] at l h
    exact ⟨by grind only, by grind only, box, rows⟩

/-- The original root boxes alone rule out prices below one half; no tree proof is used. -/
theorem below_half_outside_every_box (u : Nat → F) (q : u 2 < 1/2) (r : Root) :
    ¬ OtherInputs r u := by
  intro box
  have l := (box 2 (by decide) _ (original_boxes r).2.1).1
  change Int.cast (50000000 : Int) ≤ 100000000*u 2 at l
  grind only

/-- All original half-face primitive bounds except price; price is supplied by the actual equality. -/
def OtherHalfCaps (u : Nat → F) : Prop :=
  ∀ j, j ≠ 2 → ∀ i, Leaf4QHalf.caps.lookup j = some i →
    Int.cast i.1 ≤ 100000000*u j ∧ 100000000*u j ≤ Int.cast i.2

theorem half_face_excluded (u : Nat → F) (hq : u 2 = 1/2) :
    ¬ (OtherHalfCaps u ∧ Leaf4QHalf.RowsHold Leaf4QHalf.essentials u) := by
  rintro ⟨other,rows⟩
  apply Leaf4QHalf.commonRowsExcluded (p := u) ?_ rows
  intro j i hit
  by_cases eq : j = 2
  · subst j
    have cap : Leaf4QHalf.caps.lookup 2 = some (50000000,50000000) := by decide
    rw [cap] at hit; cases hit
    change Int.cast (50000000 : Int) ≤ 100000000*u 2 ∧ 100000000*u 2 ≤ Int.cast (50000000 : Int)
    grind only
  · exact other j eq i hit

/-- Below half the price box fails. At half the analytical theorem excludes the common
rows. Above half every middle order and every role fails on the actual dispatched band.
The mass interval and slope are conclusions of dispatch, not assumptions on a root. -/
theorem strip_and_qhalf_excluded (u : Nat → F) (sl : 23/1000 ≤ u 1) (su : u 1 ≤ 1666667/10000000)
    (wl : (3/500)*u 1 ≤ u 6) (wu : u 6 ≤ 495/10000) :
    InBand (dispatchBand (u 1) (u 6)) (u 1) (u 6) ∧
    ((u 2 < 1/2 ∧ ∀ r : Root, ¬ OtherInputs r u) ∨
     (u 2 = 1/2 ∧ ¬ (OtherHalfCaps u ∧ Leaf4QHalf.RowsHold Leaf4QHalf.essentials u)) ∨
     (1/2 < u 2 ∧ ∀ b, InBand b (u 1) (u 6) → ∀ h br,
       ¬ (OtherInputs (nativeRoot b h br) u ∧ NativeRows (nativeRoot b h br) u))) := by
  refine ⟨dispatch_mem sl su wl wu, ?_⟩
  by_cases lo : u 2 < 1/2
  · exact .inl ⟨lo, below_half_outside_every_box u lo⟩
  by_cases eq : u 2 = 1/2
  · exact .inr (.inl ⟨eq, half_face_excluded u eq⟩)
  refine .inr (.inr ⟨by grind only, ?_⟩)
  rintro b hb h br ⟨box,rows⟩
  exact all_108_roots_excluded b h br ⟨u, native_of_dispatch _ u sl
    (by rw [bandOf_nativeRoot]; exact hb) box rows⟩

/-- On the full constant-floor rectangle, the only missing geometric dispatch is
the open piece below the sloping floor. The below-half and half-price exclusions
do not need a band there either. No exclusion for a different model is inferred. -/
theorem rectangle_and_qhalf_frontier (u : Nat → F) (sl : 23/1000 ≤ u 1)
    (su : u 1 ≤ 1666667/10000000) (wl : 1/2000 ≤ u 6) (wu : u 6 ≤ 495/10000) :
    (u 2 < 1/2 ∧ ∀ r : Root, ¬ OtherInputs r u) ∨
    (u 2 = 1/2 ∧ ¬ (OtherHalfCaps u ∧ Leaf4QHalf.RowsHold Leaf4QHalf.essentials u)) ∨
    (1/2 < u 2 ∧
      ((u 6 < (3/500)*u 1 ∧ ¬ ∃ b, InBand b (u 1) (u 6)) ∨
       (InBand (dispatchBand (u 1) (u 6)) (u 1) (u 6) ∧
        ∀ h br, let r := nativeRoot (dispatchBand (u 1) (u 6)) h br
                ¬ (OtherInputs r u ∧ NativeRows r u)))) := by
  by_cases floor : (3/500)*u 1 ≤ u 6
  · obtain ⟨band, low | half | ⟨high,excluded⟩⟩ := strip_and_qhalf_excluded u sl su floor wu
    · exact .inl low
    · exact .inr (.inl half)
    · exact .inr (.inr ⟨high, .inr ⟨band, excluded _ band⟩⟩)
  · by_cases low : u 2 < 1/2
    · exact .inl ⟨low, below_half_outside_every_box u low⟩
    by_cases half : u 2 = 1/2
    · exact .inr (.inl ⟨half, half_face_excluded u half⟩)
    exact .inr (.inr ⟨by grind only, .inl ⟨by grind only,
      fun here => floor ((rectangle_point_iff sl su wl wu).mp here)⟩⟩)

/- Elaboration-time cross-check, not an axiom or a proof by native evaluation.
Inspect the *actual* selected constructor and its native model, the first model
argument of the saved root proof, and the proof-term dependency paths from the
master. Do not unfold the large numerical proof trees to enumerate these links. -/
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let env ← getEnv
  let roles := #["noncheap", "noforkcheap", "smallH", "empty", "once", "center"]
  let low0 := #["Noncheap", "Noforkcheap", "SmallH", "Empty", "Once", "Center"]
  let mut models : Std.HashSet Name := {}
  let mut proofs : Std.HashSet Name := {}
  for b in List.finRange 9 do
    for h in [HalfIdx.high, HalfIdx.low] do
      let high := h == .high
      let (ns, selector) := match b.val, h with
        | 0, .high => (`Erdos1033.Band0High, ``Band0High.branch)
        | 0, .low  => (`Erdos1033.Band0Low,  ``Band0Low.model)
        | 1, .high => (`Erdos1033.Band1High, ``Band1High.branch)
        | 1, .low  => (`Erdos1033.Band1Low,  ``Band1Low.branch)
        | 2, _ => (`Erdos1033.Band2Replay, ``Band2Replay.branch)
        | 3, _ => (`Erdos1033.Band3Replay, ``Band3Replay.branch)
        | 4, _ => (`Erdos1033.Band4V3,     ``Band4V3.branch)
        | 5, _ => (`Erdos1033.Band5Replay, ``Band5Replay.branch)
        | 6, _ => (`Erdos1033.Band6Replay, ``Band6Replay.branch)
        | 7, _ => (`Erdos1033.Band7Replay, ``Band7Replay.branch)
        | _, _ => (`Erdos1033.Band8Replay, ``Band8Replay.branch)
      for br in List.finRange 6 do
        let tag := if b.val == 0 && !high then low0[br.val]!
          else (if high then "H_" else "L_") ++ roles[br.val]!
        let model := (ns.str tag).str "model"
        let proofName := if b.val == 0 && !high then (ns.str tag).str "refutes"
          else if b.val == 3 && (if high then br.val == 5 else br.val ≥ 3) then
            ((ns.str "OctV2").str tag).str "rootExcluded"
          else (ns.str tag).str "checked"
        let indexH := mkConst (if high then ``HalfIdx.high else ``HalfIdx.low)
        let r ← whnf (mkApp3 (mkConst ``nativeRoot) (toExpr b) indexH (toExpr br))
        let selected ← mkAppM selector r.getAppArgs
        let some (.defnInfo _) := env.find? model | throwError "Missing native model {model}"
        unless (← whnfUntil selected model).isSome do throwError "Wrong selected model: {model}"
        let some (.thmInfo pf) := env.find? proofName | throwError "Missing saved theorem {proofName}"
        unless (← whnfUntil pf.type.getAppArgs[0]! model).isSome do
          throwError "Saved theorem {proofName} is not about {model}"
        unless (env.getModuleIdxFor? proofName).isSome do throwError "Not an imported proof: {proofName}"
        if models.contains model || proofs.contains proofName then throwError "Repeated root {model}"
        models := models.insert model
        proofs := proofs.insert proofName
  let bridges := ["rootExcluded", "band8Excluded", "band0_high_no_feasible_leaf4",
    "band0_low_no_feasible_leaf4", "band1_high_no_feasible_leaf4", "band1_low_no_feasible_leaf4",
    "band2_no_feasible_leaf4", "band3_no_feasible_leaf4", "band4_no_feasible_leaf4",
    "band5_no_feasible_leaf4", "noFeasibleLeaf4Band6", "band7_no_feasible_leaf4",
    "allSourcesCovered", "allChecked", "primitiveBand0LowExcluded", "allRefutes", "everyTree",
    "primitiveExcluded", "primitiveBandExcluded", "band3_point_excluded", "allBand3Roots",
    "oldRoot", "exclusions", "band4_false", "requestedPhysicalBand"]
  let mut todo := [``all_108_roots_excluded]
  let mut seen : Std.HashSet Name := {}
  while let n :: tail := todo do
    todo := tail
    if seen.contains n then continue
    seen := seen.insert n
    if proofs.contains n then continue
    if let some (.thmInfo t) := env.find? n then
      for dep in t.value.getUsedConstants do
        if proofs.contains dep || bridges.contains (dep.toString.splitOn ".").getLast! then
          todo := dep :: todo
  let missed := proofs.toArray.filter fun n => !seen.contains n
  unless models.size == 108 && proofs.size == 108 && missed.isEmpty do
    throwError "Incomplete compiled proof dispatch; unreached: {missed}"
  let some owner := env.getModuleIdxFor? ``QHalf.halfExcluded | throwError "Missing half-price proof"
  let some (.thmInfo face) := env.find? ``Leaf4QHalf.commonRowsExcluded | throwError "Missing face"
  unless env.header.moduleNames[owner.toNat]! == `Erdos1033.QHalfExclusion &&
      face.value.getUsedConstants.contains ``QHalf.halfExcluded do throwError "Wrong half-price proof"
  logInfo "108/108 distinct native model bindings; 108/108 distinct imported root theorems reachable; analytical half-price proof verified."

end Erdos1033.AllNineBandsUnifiedStripRefutation
