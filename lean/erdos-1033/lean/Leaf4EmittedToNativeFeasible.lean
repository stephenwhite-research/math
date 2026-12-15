import Leaf4Bands1To8AgreementClosure

/-! Band 0 uses the same factor circuits as Band 1, but the low octrees keep
the original column order. Its first two physical bills bound `w/s` from both
sides. Neither the Band 1 slope nor feasibility in Band 1 is assumed.
The emitted high and low certificates are replayed through the common native
feasibility interface below. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace Erdos1033.Leaf4Band0Emitted
open Lean.Grind Leaf4RawBills MarkedToLP MarkedBranch MainStripBandAssembler
open AllNineBandsUnifiedStripRefutation Leaf4OctTreeKernel
open Leaf4Bands1To8 (middle role coordinates)
namespace U
export Leaf4Bands1To8 (assignment selected nativeLift UpperBand runs_of_packed
  selected_present factors_of_packed Agreement PrimitiveBox)
end U
namespace W
export Leaf4Bands1To8.Wire (eval Runs Factors direct ordinal everyHelper reflectCover
  explicitCount Agreement)
end W
namespace L
export Band0Low.Kernel (Op dotListBelow liftScaled liftPhysical dotList PhysicalRowSatisfied)
namespace OctTree
export Band0Low.Kernel.OctTree (get get_of_ge)
end OctTree
end L
attribute [local instance] Ring.intCast Semiring.natCast

private def highRole : BranchIdx → Band0High.Role
  | 0 => .noncheap | 1 => .noforkcheap | 2 => .smallH | 3 => .empty
  | 4 => .once | 5 => .center
private def lowRole : BranchIdx → Band0Low.Role
  | 0 => .noncheap | 1 => .noforkcheap | 2 => .smallH | 3 => .empty
  | 4 => .once | 5 => .center

private def root : HalfIdx → BranchIdx → AllNineBands.Root
  | .high, r => .band0High (highRole r)
  | .low, r => .band0Low (lowRole r)

private theorem indexed (h : HalfIdx) (br : BranchIdx) : nativeRoot 0 h br = root h br := by
  cases h <;> match br with | 0 | 1 | 2 | 3 | 4 | 5 => rfl

/-- In the low octrees the first eleven primitives are consecutive; the
remaining primitives are interleaved with factors. Move just those to the
front, preserving the relative order of every other column. -/
private def extra : BranchIdx → List Nat
  | 0 => [125]
  | 1 => [171,185]
  | 2 => [162,175]
  | 3 => [153,163,176,188,208,209,213,214,223,238,290,291,310,311,330,342,350,354,358,359,380,381]
  | 4 => [153,165,178,190,209,210,215,216,225,240,292,293,312,313,331,343,351,355,359,360,381,382]
  | 5 => [153,154,165,179,191,212,213,218,219,229,250,333,334,359,360,379,391,399,403,407,408,429,430,458]

def column : HalfIdx → BranchIdx → Nat → Nat
  | .high, _, j => j
  | .low, br, j =>
    if j < 11 then j else
    let xs := extra br
    if xs.contains j then 11 + xs.idxOf j else j + (xs.filter (j < ·)).length

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

noncomputable def assignment (p : State F) (v : Inputs F) (h : HalfIdx)
    (br : BranchIdx) (k : Nat) : F := U.assignment p v h br (column h br k)

private def highOp : Band0High.Op → Op
  | .prim => .prim | .lin c d ts => .lin c d ts | .mul i j => .mul i j
  | .div i j => .div i j | .pos i => .pos i
private def lowOp : L.Op → Op
  | .prim => .prim | .lin c d ts => .lin c d ts | .mul i j => .mul i j
  | .div i j => .div i j | .pos i => .pos i

def op : HalfIdx → BranchIdx → Nat → Option Op
  | .high, br, k => ((Band0High.branch (highRole br)).ops.at? k).map highOp
  | .low, br, k => (L.OctTree.get (Band0Low.model (lowRole br)).ops k).map lowOp

/-- A read of the actual static row, in squared grid units. High rows store
their constant in grid units; low rows already store it in squared units. -/
def row : HalfIdx → BranchIdx → Nat → Option Row
  | .high, br, k => ((Band0High.branch (highRole br)).rows.at? k).map
      fun r => ⟨r.terms,r.rhs*100000000⟩
  | .low, br, k => (L.OctTree.get (Band0Low.model (lowRole br)).rows k).map
      fun r => ⟨r.terms,r.rhs⟩

private def renameTerms (f : Nat → Nat) (ts : List (Nat × Int)) :=
  ts.map fun (j,a) => (f j,a)
private def renameOp (f : Nat → Nat) : Op → Op
  | .prim => .prim | .lin c d ts => .lin c d (renameTerms f ts)
  | .mul i j => .mul (f i) (f j) | .div i j => .div (f i) (f j) | .pos i => .pos (f i)
private def renameRow (f : Nat → Nat) (r : Row) : Row := ⟨renameTerms f r.terms,r.rhs⟩
private def parents : Op → List Nat
  | .prim => [] | .lin _ _ ts => ts.map Prod.fst | .mul i j | .div i j => [i,j]
  | .pos i => [i]
private abbrev refM (h : HalfIdx) (br : BranchIdx) := (U.selected 0 h br).matrix

private def checkOp (h : HalfIdx) (br : BranchIdx) (k : Nat) : Bool :=
  match op h br k with
  | none => true
  | some t =>
    let f := column h br
    ((refM h br).ops.at? (f k) == some (renameOp f t)) &&
    (parents t).all (fun i => decide (i < k) && decide (f i < f k) && (op h br i).isSome)

private theorem opChecks (h : HalfIdx) (br : BranchIdx) :
    ∀ k : Fin 512, checkOp h br k.val = true := by
  cases h <;> revert br <;> decide +kernel

private def nonWedge (j : Nat) := j != 20 && j != 21
private def refIndex (j : Nat) := if j < 20 then j else j-1

private def checkRow (h : HalfIdx) (br : BranchIdx) (j : Nat) : Bool :=
  match row h br j with
  | none => true
  | some r =>
    let rr := renameRow (column h br) r
    (r.terms.all (fun t => (op h br t.1).isSome && decide (t.1 < 512))) &&
    if nonWedge j then (refM h br).rows.at? (refIndex j) == some rr
    else if j == 20 then rr == ⟨[(6,-100000000),(1,600000)],0⟩
    else rr == ⟨[(1,-1000000),(6,100000000)],0⟩

private theorem rowChecks (h : HalfIdx) (br : BranchIdx) :
    ∀ j : Fin 512, checkRow h br j.val = true := by
  cases h <;> revert br <;> decide +kernel

private theorem highRowsBound : ∀ br : BranchIdx,
    (Band0High.branch (highRole br)).rows.cap ≤ 512 := by decide +kernel

private theorem rowBound {h : HalfIdx} {br : BranchIdx} {j : Nat} {t : Row}
    (hit : row h br j = some t) : j < 512 := by
  cases h with
  | high =>
    obtain ⟨r,old,_⟩ := Option.map_eq_some_iff.mp hit
    exact Nat.lt_of_lt_of_le (Band0High.Table.index_lt _ old) (highRowsBound br)
  | low =>
    obtain ⟨r,old,_⟩ := Option.map_eq_some_iff.mp hit
    by_cases small : j < 512
    · exact small
    · rw [L.OctTree.get_of_ge _ (by omega)] at old
      contradiction

def bounds (h : HalfIdx) (br : BranchIdx) : List (Int × Int) :=
  let r := role br
  let w := massWindow 0
  let unit : Int × Int := (0,100000000)
  let half : Int × Int := (0,50000000)
  let fee : Int × Int := (0,16666670)
  [(3612270,3940000),(2300000,16666670),(50000000,94000000),(161000,18500100),
   (80500,9250100),(161000,16666670),w,unit,unit,(0,5000000),half] ++
  (if r = .center then [(0,w.2)] else []) ++
  (if fork r && h == .low then [(0,w.2)] else []) ++
  (if cheap r then [(0,3000000)] else []) ++ [(0,88000000)] ++
  (if fork r then [(0,8400000),unit,unit,fee,fee,unit,(0,5000000),half,half,half,
    unit,unit,unit,unit,unit,unit,unit,unit,unit] else []) ++
  (if r = .center then [unit] else [])

private theorem highBoxSize (br : BranchIdx) : (Band0High.branch (highRole br)).root.size ≤ 512 := by
  revert br; decide +kernel

/-- Exact readout of every original box slot, including absence. -/
theorem allPrimitiveBoxes (h : HalfIdx) (br : BranchIdx) (j : Nat) :
    primitiveInterval (nativeRoot 0 h br) j =
      (if j < 512 then (bounds h br)[column h br j]? else none) := by
  rw [indexed]
  by_cases lt : j < 512
  · rw [ite_eq_left lt]
    have hs : ∀ i : Fin 512, primitiveInterval (root h br) i.val =
        (bounds h br)[column h br i.val]? := by
      cases h <;> revert br <;> decide +kernel
    exact hs ⟨j,lt⟩
  · rw [ite_eq_right lt]
    cases h with
    | high =>
      change (Band0High.branch _).root.read _ = _
      simp only [Band0High.Packed.read,ite_eq_right (show ¬ j < _ from
        fun h => lt (Nat.lt_of_lt_of_le h (highBoxSize br)))]
    | low =>
      change (L.OctTree.get _ j).map _ = _
      rw [L.OctTree.get_of_ge _ (by omega)]; rfl

/-- Bounds on the physical coordinate list, before either native layout
is used. No derived factor is required to satisfy an interval. -/
def PhysicalBox (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx) : Prop :=
  ∀ j i, (bounds h br)[j]? = some i →
    Int.cast i.1 ≤ 100000000*U.assignment p v h br j ∧
      100000000*U.assignment p v h br j ≤ Int.cast i.2

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem rootBox_of_physical (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx)
    (box : PhysicalBox p v h br) : U.PrimitiveBox (nativeRoot 0 h br) (assignment p v h br) := by
  intro j i hit
  rw [allPrimitiveBoxes] at hit
  split at hit
  · exact box _ _ hit
  · contradiction

noncomputable def gridLift (h : HalfIdx) (br : BranchIdx) (u : Nat → F) : Nat → F :=
  match h with
  | .high => Band0High.lift (Band0High.branch (highRole br)) (fun k => 100000000*u k)
  | .low => L.liftScaled (Band0Low.model (lowRole br)) u

noncomputable abbrev refLift (h : HalfIdx) (br : BranchIdx) (u : Nat → F) :=
  U.nativeLift (nativeRoot (0 : U.UpperBand).succ h br) u

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem dotHigh (z : Nat → F) (ts : List (Nat × Int)) :
    dotList z ts = Band0High.C.dot z ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t; simp only [dotList,Band0High.C.dot,ih]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem dotBelow (z : Nat → F) (k : Nat) (ts : List (Nat × Int))
    (hs : ∀ i ∈ ts.map Prod.fst, i < k) :
    L.dotListBelow k (fun i _ => z i) ts = dotList z ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    simp only [L.dotListBelow,dotList,hs i (by simp),dite_true,ih (fun l h => hs l (by simp [h]))]

private theorem step {h : HalfIdx} {br : BranchIdx} {k : Nat} {t : Op} (u : Nat → F)
    (hit : op h br k = some t) (old : ∀ i ∈ parents t, i < k) :
    gridLift h br u k = W.eval (fun i => 100000000*u i) (gridLift h br u) k t := by
  classical
  cases h with
  | high =>
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp hit
    have hp : ∀ i ∈ o.parents, i < k := by cases o <;> exact old
    change Band0High.lift _ _ _ = _
    rw [Band0High.lift_eq _ ho hp]
    cases o <;> first | rfl | simp only [highOp,W.eval,Band0High.Op.eval,dotHigh,gridLift]
  | low =>
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp hit
    let z := L.liftScaled (Band0Low.model (lowRole br)) u
    change L.liftScaled _ _ k = W.eval _ z _ _
    rw [L.liftScaled,ho]
    cases o with
    | prim =>
      change (Int.cast (100000000 : Int) : F)*u k = 100000000*u k
      grind only
    | lin c d ts => change (_ + L.dotListBelow k (fun i _ => z i) ts) / _ = (_ + dotList z ts) / _
                    rw [dotBelow _ _ _ old]
    | mul i j =>
      have hi := old i (by simp [lowOp,parents]); have hj := old j (by simp [lowOp,parents])
      simp only [hi,hj,and_self,dite_true]; rfl
    | div i j =>
      have hi := old i (by simp [lowOp,parents]); have hj := old j (by simp [lowOp,parents])
      simp only [hi,hj,and_self,dite_true]
      change (Int.cast (100000000 : Int) : F)*z i/z j = z i*Int.cast (100000000 : Int)/z j
      rw [CommSemiring.mul_comm]
    | pos i =>
      have hi := old i (by simp [lowOp,parents])
      simp only [hi,dite_true]
      change (if 0 ≤ z i then z i else 0) = (if z i ≤ 0 then 0 else z i)
      split <;> split <;> grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem dotRename (f : Nat → Nat) (z z' : Nat → F) (ts : List (Nat × Int))
    (agree : ∀ i ∈ ts.map Prod.fst, z i = z' (f i)) :
    dotList z ts = dotList z' (renameTerms f ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    change _ * z i + dotList z ts = _ * z' (f i) + dotList z' (renameTerms f ts)
    rw [agree i (by simp),ih (fun l h => agree l (by simp [h]))]

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem evalRename (f : Nat → Nat) (u z z' : Nat → F) (k : Nat) (t : Op)
    (agree : ∀ i ∈ parents t, z i = z' (f i)) :
    W.eval (fun i => 100000000*u (f i)) z k t =
      W.eval (fun i => 100000000*u i) z' (f k) (renameOp f t) := by
  classical
  cases t with
  | prim => rfl
  | lin c d ts => simp only [W.eval,renameOp,dotRename f z z' ts agree]
  | mul i j | div i j =>
    simp only [W.eval,renameOp,agree i (by simp [parents]),agree j (by simp [parents])]
  | pos i =>
    exact congrArg (fun x : F => if x ≤ 0 then 0 else x) (agree i (by simp [parents]))

/-- Every actual factor slot agrees on the same physical input, not just
slots used by a particular dual proof. The low and high lifts are native. -/
theorem sameLift (h : HalfIdx) (br : BranchIdx) (u : Nat → F) (k : Nat)
    (small : k < 512) (present : (op h br k).isSome) :
    gridLift h br (fun j => u (column h br j)) k = refLift h br u (column h br k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp present
    have a := opChecks h br ⟨k,small⟩
    change checkOp h br k = true at a
    simp only [checkOp,hit,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
      decide_eq_true_eq] at a
    have run := U.runs_of_packed (U.selected_present 0 h br) u (column h br k)
    change refLift h br u _ = match (refM h br).ops.at? _ with
      | none => 0
      | some o => W.eval _ (fun i => if _lt : i < column h br k then refLift h br u i else 0)
          (column h br k) o at run
    rw [a.1] at run
    rw [step _ hit (fun i hi => (a.2 i hi).1.1),run]
    apply evalRename
    intro i hi
    obtain ⟨⟨old,older⟩,found⟩ := a.2 i hi
    rw [dite_eq_left older]
    exact ih i old (Nat.lt_trans old small) found

private theorem rowParts {h : HalfIdx} {br : BranchIdx} {j : Nat} {t : Row}
    (hit : row h br j = some t) :
    (∀ i ∈ t.terms.map Prod.fst, (op h br i).isSome ∧ i < 512) ∧
    (if nonWedge j then (refM h br).rows.at? (refIndex j) = some (renameRow (column h br) t)
     else if j = 20 then renameRow (column h br) t = ⟨[(6,-100000000),(1,600000)],0⟩
     else renameRow (column h br) t = ⟨[(1,-1000000),(6,100000000)],0⟩) := by
  have a := rowChecks h br ⟨j,rowBound hit⟩
  change checkRow h br j = true at a
  simp only [checkRow,hit,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at a
  constructor
  · intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    exact a.1 t ht
  · split <;> rename_i b <;> simp only [b,Bool.false_eq_true,ite_true,ite_false] at a
    · exact eq_of_beq a.2
    · split <;> rename_i c
      · subst j; exact eq_of_beq a.2
      · exact eq_of_beq (by simpa only [beq_eq_false_iff_ne.mpr c,Bool.false_eq_true,ite_false] using a.2)

private theorem dotTransport (h : HalfIdx) (br : BranchIdx) (u : Nat → F) {j : Nat} {r : Row}
    (hit : row h br j = some r) :
    dotList (gridLift h br (fun k => u (column h br k))) r.terms =
      dotList (refLift h br u) (renameRow (column h br) r).terms := by
  apply dotRename
  intro i hi
  obtain ⟨present,lt⟩ := (rowParts hit).1 i hi
  exact sameLift _ _ _ _ lt present

/-- The two wedge rows replace the first Band 1 row. All other physical
occurrences retain their order, including repeated loop labels. -/
def active (h : HalfIdx) (br : BranchIdx) (j : Nat) : Bool :=
  if nonWedge j then (W.direct h br).testBit (refIndex j) else true

def occurrence (h : HalfIdx) (br : BranchIdx) (j : Nat) : Nat :=
  if j = 20 then 0 else if j = 21 then 1 else W.ordinal (W.direct h br) (refIndex j) + 1

theorem allOccurrences (h : HalfIdx) (br : BranchIdx) :
    (((List.range 512).filter (active h br)).map
      fun j => (occurrence h br j,(row h br j).isSome)) =
    (List.range (W.explicitCount br + 1)).map (fun i => (i,true)) := by
  cases h <;> revert br <;> decide +kernel

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem emittedCount (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx) :
    (emitted p .b0 (middle h) (role br) v).length = W.explicitCount br + 1 := by
  cases h <;> match br with | 0 | 1 | 2 | 3 | 4 | 5 => rfl

private theorem refHelper (h : HalfIdx) (br : BranchIdx) (u : Nat → F) {j : Nat} {r : Row}
    (hit : (refM h br).rows.at? j = some r) (off : (W.direct h br).testBit j = false) :
    RowSatisfied (refLift h br u) r := by
  have ok := List.all_eq_true.mp (W.everyHelper 0 h br) j
    (List.mem_range.mpr (Leaf4Bands1To8.Wire.Tree.bounded hit))
  simp only [hit,off,Bool.false_or] at ok
  apply W.reflectCover (bills := []) (rows := fun _ => some r) (mask := 0)
    (U.factors_of_packed (U.selected_present 0 h br) u) _ _ _ 0 r rfl
  · intro i t e; cases e; simp only [Nat.zero_testBit,Bool.false_or]; exact ok
  · intro i t _ bad; simp only [Nat.zero_testBit] at bad; contradiction
  · simp

namespace Wire
/-- Every unmarked row of every original Band 0 model is automatic. This
uses the native lift and requires no primitive bounds or physical payments. -/
theorem everyHelper (h : HalfIdx) (br : BranchIdx) (u : Nat → F) {j : Nat} {r : Row}
    (hit : row h br j = some r) (off : active h br j = false) :
    RowSatisfied (gridLift h br (fun i => u (column h br i))) r := by
  unfold active at off
  split at off
  · rename_i nw
    have refHit := (rowParts hit).2
    rw [ite_eq_left nw] at refHit
    have ok := refHelper h br u refHit off
    unfold RowSatisfied at ok ⊢
    rw [dotTransport h br u hit]
    exact ok
  · contradiction
end Wire

noncomputable def Band0Agreement (p : State F) (v : Inputs F) (h : HalfIdx)
    (br : BranchIdx) : Prop :=
  ∀ j r, row h br j = some r → active h br j = true →
    ∃ t, (emitted p .b0 (middle h) (role br) v)[occurrence h br j]? = some t ∧
      Int.cast r.rhs - dotList (gridLift h br (assignment p v h br)) r.terms =
        10000000000000000*t.2

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem firstTwo (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx) :
    let rows := emitted p .b0 (middle h) (role br) v
    rows[0]? = some (1,p.w-(3/500)*p.s) ∧ rows[1]? = some (2,(1/100)*p.s-p.w) := by
  cases h <;> match br with | 0 | 1 | 2 | 3 | 4 | 5 => exact ⟨rfl,rfl⟩

private theorem dropCommon {α : Type} (x y xs : List α) (a b c : α)
    (hx : x = xs ++ [a,b]) (hy : y = xs ++ [c]) :
    x.reverse.drop 2 = y.reverse.drop 1 := by
  rw [hx,hy]
  simp only [List.reverse_append]
  rfl

-- Expose the accumulator before `reverse`, without unfolding any bill.
-- The kernel checks both accumulator equalities against the physical emitter.
open Lean Meta Elab Tactic in
omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem emittedTail (p : Leaf4RawBills.State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx) :
    (emitted p .b0 (middle h) (role br) v).drop 2 =
    (emitted p .b1 (middle h) (role br) v).drop 1 := by
  match br with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    cases h <;> run_tac withMainContext do
      let target ← whnf (← getMainTarget)
      let_expr Eq _ lhs rhs := target | throwError "expected equality, found {target.getAppFn}"
      let raw (side : Expr) : MetaM Expr := do
        let side ← withCanUnfoldPred (fun _ i => pure (i.name != ``List.drop)) (whnf side)
        let_expr List.drop _ _ bills := side | throwError "expected list drop, found {side.getAppFn}"
        let e ← withCanUnfoldPred (fun _ i => pure (i.name != ``List.reverse)) (whnf bills)
        let_expr List.reverse _ acc := e | throwError "expected emitter's final reverse, found {e.getAppFn}"
        return acc
      let spine (e : Expr) : MetaM (List Expr) := do
        let mut cur := e
        let mut acc := []
        for _ in [:513] do
          let node ← whnf cur
          if node.isAppOf ``List.nil then return acc.reverse
          let_expr List.cons _ a tail := node | throwError "expected a physical row list"
          acc := a :: acc
          cur := tail
        throwError "more than 512 rows"
      let x ← raw lhs
      let y ← raw rhs
      let left ← spine x
      let right ← spine y
      let common := left.dropLast.dropLast
      let [a,b] := left.drop common.length | throwError "expected two Band 0 wedge rows"
      let [c] := right.drop common.length | throwError "expected one Band 1 wedge row"
      unless common == right.take common.length do throwError "different physical suffix"
      let xs ← mkListLit (← inferType a) common
      let proof ← mkAppM ``dropCommon #[x,y,xs,a,b,c,← mkEqRefl x,← mkEqRefl y]
      (← getMainGoal).assign proof
      replaceMainGoal []

private theorem maskStart (h : HalfIdx) (br : BranchIdx) :
    (W.direct h br).testBit 20 = true ∧
      ∀ i : Fin 20, (W.direct h br).testBit i = false := by
  cases h <;> revert br <;> decide +kernel

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem primRef (h : HalfIdx) (br : BranchIdx) (u : Nat → F) {i : Nat}
    (hit : (refM h br).ops.at? i = some .prim) : refLift h br u i = 100000000*u i := by
  have run := U.runs_of_packed (U.selected_present 0 h br) u i
  change refLift h br u i = match (refM h br).ops.at? i with
    | none => 0 | some t => W.eval _ _ _ t at run
  rw [hit] at run; exact run

private theorem wedgePrims (h : HalfIdx) (br : BranchIdx) :
    (refM h br).ops.at? 1 = some .prim ∧ (refM h br).ops.at? 6 = some .prim := by
  cases h <;> revert br <;> decide +kernel

/-- Only the 12 *existing* signed reference circuits are ever needed. The
new R001 and R002 are proved directly, including their signs and scales. -/
theorem agreement_of_reference (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx)
    (ref : U.Agreement p v 0 h br) : Band0Agreement p v h br := by
  let u := U.assignment p v h br
  have sv : u 1 = p.s := rfl
  have wv : u 6 = p.w := rfl
  have z1 := primRef h br u (wedgePrims h br).1
  have z6 := primRef h br u (wedgePrims h br).2
  rw [sv] at z1; rw [wv] at z6
  intro j r hit act
  have diff := dotTransport h br u hit
  change dotList (gridLift h br (assignment p v h br)) _ = _ at diff
  let rr := renameRow (column h br) r
  change dotList _ _ = dotList (refLift h br u) rr.terms at diff
  have same := (rowParts hit).2
  change (if nonWedge j then _ = some rr else if j = 20 then rr = _ else rr = _) at same
  by_cases nw : nonWedge j = true
  · rw [ite_eq_left nw] at same
    have on : (W.direct h br).testBit (refIndex j) = true := by simpa only [active,nw,ite_true] using act
    have not20 : j ≠ 20 := by rintro rfl; contradiction
    have not21 : j ≠ 21 := by rintro rfl; contradiction
    have big : 20 < refIndex j := by
      by_cases small : j < 20
      · have zero := (maskStart h br).2 ⟨j,small⟩
        simp only [refIndex,ite_eq_left small] at on
        exact False.elim (Bool.noConfusion (zero.symm.trans on))
      · simp only [refIndex,ite_eq_right small]; omega
    have ordPos : 0 < W.ordinal (W.direct h br) (refIndex j) :=
      List.countP_pos_iff.mpr ⟨20,List.mem_range.mpr big,(maskStart h br).1⟩
    obtain ⟨t,mem,eq⟩ := ref _ _ same on
    refine ⟨t,?_,?_⟩
    · let n := W.ordinal (W.direct h br) (refIndex j)
      have tail := congrArg (fun a : List (Nat × F) => a[n-1]?) (emittedTail p v h br)
      simp only [List.getElem?_drop] at tail
      change (emitted p .b1 (middle h) (role br) v)[n]? = some t at mem
      change 0 < n at ordPos
      rw [show 1+(n-1) = n by omega,show 2+(n-1) = n+1 by omega] at tail
      simpa only [occurrence,ite_eq_right not20,ite_eq_right not21] using tail.trans mem
    · rw [diff]; exact eq
  · rw [ite_eq_right nw] at same
    by_cases first : j = 20
    · subst j
      rw [ite_eq_left rfl] at same
      refine ⟨_,(firstTwo p v h br).1,?_⟩
      rw [diff]
      change Int.cast rr.rhs - dotList (refLift h br u) rr.terms = _ 
      rw [same]
      simp only [dotList,z1,z6]; grind only
    · have second : j = 21 := by
        by_cases second : j = 21
        · exact second
        · simp [nonWedge,first,second] at nw
      subst j
      rw [ite_eq_right first] at same
      refine ⟨_,(firstTwo p v h br).2,?_⟩
      rw [diff]
      change Int.cast rr.rhs - dotList (refLift h br u) rr.terms = _
      rw [same]
      simp only [dotList,z1,z6]; grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem dotPhysical (z : Nat → F) (ts : List (Nat × Int)) :
    L.dotList (fun i => z i / 100000000) ts = dotList z ts / 100000000 := by
  induction ts with
  | nil => simp only [L.dotList,dotList]; grind only
  | cons t ts ih => cases t; simp only [L.dotList,dotList,ih]; grind only

theorem nativeRows_of_agreement (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx)
    (agree : Band0Agreement p v h br)
    (paid : ∀ t ∈ emitted p .b0 (middle h) (role br) v, 0 ≤ t.2) :
    NativeRows (nativeRoot 0 h br) (assignment p v h br) := by
  have all : ∀ j r, row h br j = some r →
      RowSatisfied (gridLift h br (assignment p v h br)) r := by
    intro j r hit
    cases on : active h br j with
    | false => exact Wire.everyHelper h br (U.assignment p v h br) hit on
    | true =>
      obtain ⟨t,mem,eq⟩ := agree j r hit on
      have nn := paid t (List.mem_of_getElem? mem)
      unfold RowSatisfied; grind only
  rw [indexed]
  cases h with
  | high =>
    intro j r hit
    have a := all j ⟨r.terms,r.rhs*100000000⟩ (by
      change Option.map _ _ = _; rw [hit]; rfl)
    unfold RowSatisfied at a
    rw [dotHigh] at a
    exact a
  | low =>
    intro j r hit
    have a := all j ⟨r.terms,r.rhs⟩ (by change Option.map _ _ = _; rw [hit]; rfl)
    let z := gridLift .low br (assignment p v .low br)
    change dotList z r.terms ≤ Int.cast r.rhs at a
    change L.dotList (fun i => z i / Int.cast (100000000 : Int)) r.terms ≤
      Int.cast r.rhs / Int.cast (100000000 : Int)
    rw [Ring.intCast_ofNat]
    rw [dotPhysical]; grind only

theorem toNative_of_agreement (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx)
    (box : U.PrimitiveBox (nativeRoot 0 h br) (assignment p v h br))
    (agree : Band0Agreement p v h br)
    (paid : ∀ t ∈ emitted p .b0 (middle h) (role br) v, 0 ≤ t.2) :
    (nativeRoot 0 h br).Feasible (assignment p v h br) := by
  let u := assignment p v h br
  have sv : u 1 = p.s := by cases h <;> rfl
  have wv : u 6 = p.w := by cases h <;> rfl
  have base := original_boxes (nativeRoot 0 h br)
  have bs := (box 1 _ base.1).1
  have bw := box 6 _ base.2.2
  have lo := paid _ (List.mem_of_getElem? (firstTwo p v h br).1)
  have hi := paid _ (List.mem_of_getElem? (firstTwo p v h br).2)
  change 0 ≤ p.w-(3/500)*p.s at lo
  change 0 ≤ (1/100)*p.s-p.w at hi
  apply native_of_dispatch _ u _ _ (fun j _ => box j) (nativeRows_of_agreement p v h br agree paid)
  · change Int.cast (2300000 : Int) ≤ 100000000*u 1 at bs
    grind only
  · refine ⟨bw,?_⟩
    rw [bandOf_nativeRoot,sv,wv]
    change (3/500)*p.s ≤ p.w ∧ p.w ≤ p.s/100
    grind only

theorem excluded_of_agreement (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx)
    (box : U.PrimitiveBox (nativeRoot 0 h br) (assignment p v h br))
    (agree : Band0Agreement p v h br)
    (paid : ∀ t ∈ emitted p .b0 (middle h) (role br) v, 0 ≤ t.2) : False :=
  all_108_roots_excluded 0 h br ⟨_,toNative_of_agreement p v h br box agree paid⟩

/-- All signed identities in all twelve Band 0 models, with no row,
primitive-box, strict-order or nonzero-divisor hypothesis. -/
theorem agreement (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx) :
    Band0Agreement p v h br :=
  agreement_of_reference p v h br (Leaf4Bands1To8.Closure.reference p v h br)

theorem toNative (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx)
    (box : U.PrimitiveBox (nativeRoot 0 h br) (assignment p v h br))
    (paid : ∀ t ∈ emitted p .b0 (middle h) (role br) v, 0 ≤ t.2) :
    (nativeRoot 0 h br).Feasible (assignment p v h br) :=
  toNative_of_agreement p v h br box (agreement p v h br) paid

theorem excluded (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx)
    (box : U.PrimitiveBox (nativeRoot 0 h br) (assignment p v h br))
    (paid : ∀ t ∈ emitted p .b0 (middle h) (role br) v, 0 ≤ t.2) : False :=
  all_108_roots_excluded 0 h br ⟨_,toNative p v h br box paid⟩

theorem physical_excluded (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx)
    (box : PhysicalBox p v h br)
    (paid : ∀ t ∈ emitted p .b0 (middle h) (role br) v, 0 ≤ t.2) : False :=
  excluded p v h br (rootBox_of_physical p v h br box) paid

namespace Control
def state : State Rat := ⟨0,4/25,1/2,1/50,3/200,1/40,1/1000⟩
def inputs : Inputs Rat := ⟨1,1,0,1/50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

private theorem otherBounds : ∀ k : Fin (bounds .high 0).length, k.val ≠ 0 →
    let i := (bounds .high 0)[k.val]'k.isLt
    let v := 100000000*assignment state inputs .high 0 k
    (Int.cast i.1 : Rat) ≤ v ∧ v ≤ Int.cast i.2 := by decide +kernel

/-- Every actual physical occurrence is paid at `d = 0`. Of the twelve
primitive intervals just the score interval fails. No refutation is used. -/
theorem nearMiss :
    let u := assignment state inputs .high 0
    let r := nativeRoot 0 .high 0
    Leaf4RawBills.InBand .b0 state.s state.w ∧ StrictOrder state .high ∧
      StrictRole state (0 : Rat) 0 .noncheap ∧
      (∀ t ∈ emitted state .b0 .high .noncheap inputs, 0 ≤ t.2) ∧
      (∀ j, j ≠ 0 → ∀ i, primitiveInterval r j = some i →
        (Int.cast i.1 : Rat) ≤ 100000000*u j ∧ 100000000*u j ≤ Int.cast i.2) ∧
      u 0 = 0 ∧ ¬ U.PrimitiveBox r u := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,by decide +kernel,?_⟩
  · dsimp [Leaf4RawBills.InBand,window,lower,pivot]; decide +kernel
  · unfold StrictOrder; decide +kernel
  · unfold StrictRole; decide +kernel
  · decide +kernel
  · intro j ne i hit
    rw [allPrimitiveBoxes] at hit
    split at hit
    · obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp hit
      exact otherBounds ⟨j,bound⟩ ne
    · contradiction
  · intro b
    have x := (b 0 (3612270,3940000) (by decide +kernel)).1
    exact (by decide +kernel : ¬ (Int.cast (3612270 : Int) : Rat) ≤
      100000000*assignment state inputs .high 0 0) x

/-- In particular all 152 original static native rows hold at this
near-miss; the numerical contradiction is not used to construct it. -/
theorem allNativeRows :
    NativeRows (nativeRoot 0 .high 0) (assignment state inputs .high 0) :=
  nativeRows_of_agreement state inputs .high 0 (agreement state inputs .high 0) nearMiss.2.2.2.1

/-- In the other direction, changing the score alone realizes the full
native box while making the actual R010 strictly negative. -/
theorem boxWithoutRows :
    let p : State Rat := {state with d := 3/80}
    U.PrimitiveBox (nativeRoot 0 .high 0) (assignment p inputs .high 0) ∧
      (10,(-1/500 : Rat)) ∈ emitted p .b0 .high .noncheap inputs ∧ (-1/500 : Rat) < 0 := by
  dsimp only
  refine ⟨rootBox_of_physical _ _ _ _ ?_,by decide +kernel,by decide +kernel⟩
  let p : State Rat := {state with d := 3/80}
  have test : ∀ k : Fin (bounds .high 0).length,
      let i := (bounds .high 0)[k]
      let x := 100000000*U.assignment p inputs .high 0 k
      (Int.cast i.1 : Rat) ≤ x ∧ x ≤ Int.cast i.2 := by decide +kernel
  intro j i hit
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  exact test ⟨j,bound⟩
end Control
end Erdos1033.Leaf4Band0Emitted
