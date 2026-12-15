import AllNineBandsUnifiedStripRefutation
import Leaf4MarkedDataToBranchRows

/-! Bands 1–8 share the source emitter but not the Lean types of their saved
models. All coordinates in a `State` and in `assignment` are physical. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768

namespace Erdos1033.Leaf4Bands1To8
open Lean.Grind Leaf4RawBills MarkedToLP MarkedBranch MainStripBandAssembler
open AllNineBandsUnifiedStripRefutation
attribute [local instance] Ring.intCast Semiring.natCast

abbrev UpperBand := Fin 8

def physicalBand : UpperBand → Band
  | 0 => .b1 | 1 => .b2 | 2 => .b3 | 3 => .b4
  | 4 => .b5 | 5 => .b6 | 6 => .b7 | 7 => .b8

def middle : HalfIdx → MiddleOrder | .high => .high | .low => .low
def role : BranchIdx → MainRole
  | 0 => .noncheap | 1 => .noforkcheap | 2 => .smallH | 3 => .empty
  | 4 => .once | 5 => .center

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- The 3051 generator allocates these witnesses as *primitive* columns. The
physical emitter instead chooses their values. In particular neither an
arbitrary Jensen numerator nor an arbitrary perspective cost will do. -/
noncomputable def coordinates (p : State F) (v : Inputs F) (o : MiddleOrder)
    (r : MainRole) : List F :=
  let base := [p.d,p.s,p.q,p.g,p.x,p.b,p.w,v.ah,v.aj,v.pq,v.low]
  let n := if r = .center then v.n else 0*p.w
  let de := p.w-n
  let phi := if fork r && !o.toBool then v.phi else 0*p.w
  let missed := if r == .once then de else de-phi
  let k := K p
  let den := p.A*missed+k
  let C := p.m-p.c
  let rp := fun anchor diff xi => pos (p.T*missed*(diff+anchor)+xi*(missed*p.Eall-p.c*k))
  base ++ (if r = .center then [v.n] else []) ++
    (if fork r && !o.toBool then [v.phi] else []) ++
    (if cheap r then [v.adj] else []) ++ [v.u_pr] ++
    (if fork r then
      [eta p,v.lh,v.lj,v.hp,v.jp,(p.e+missed)/p.b,v.pn,v.used,v.extra_e,v.R_act,v.O_act,
       larger (p.T*den) (p.q*p.q*missed-p.A*den),
       rp (v.O_act-v.R_act) (p.c-1+3*p.s) p.A, rp v.R_act (C-3*p.s) p.q,
       rp v.O_act (p.m-1) 1,
       pos (p.T*missed-k)*pos (p.T*missed-k)/(p.q*den),
       pos (p.q*missed*missed/den-missed),v.xc,v.xu] else []) ++
    (if r = .center then [v.rate] else [])

noncomputable def assignment (p : State F) (v : Inputs F) (h : HalfIdx)
    (br : BranchIdx) (j : Nat) : F := (coordinates p v (middle h) (role br))[j]?.getD 0

def PrimitiveBox (r : AllNineBands.Root) (u : Nat → F) : Prop :=
  ∀ j i, primitiveInterval r j = some i →
    Int.cast i.1 ≤ 100000000*u j ∧ 100000000*u j ≤ Int.cast i.2

theorem dispatch_from_box (b : UpperBand) (h : HalfIdx) (br : BranchIdx) (u : Nat → F)
    (box : PrimitiveBox (nativeRoot b.succ h br) u) (slope : u 1 / 100 ≤ u 6)
    (rows : NativeRows (nativeRoot b.succ h br) u) :
    All9NativeFeasible (F := F) b.succ h br := by
  let r := nativeRoot b.succ h br
  have bs := (box 1 _ (original_boxes r).1).1
  have bw := box 6 _ (original_boxes r).2.2
  have band : bandOf r = b.succ := bandOf_nativeRoot ..
  have nz : bandOf r ≠ 0 := by rw [band]; exact Fin.succ_ne_zero _
  exact ⟨u,native_of_dispatch r u (by change Int.cast (2300000 : Int) ≤ _ at bs; grind only)
    ⟨bw,by simpa only [nz,ite_false] using slope⟩ (fun j _ => box j) rows⟩

set_option maxHeartbeats 2000000 in
omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem firstRow (p : State F) (v : Inputs F) (b : UpperBand) (h : HalfIdx)
    (br : BranchIdx) :
    (1, p.w - (1/100)*p.s) ∈ emitted p (physicalBand b) (middle h) (role br) v := by
  apply List.mem_of_head?
  generalize middle h = o
  generalize role br = r
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => cases o <;> cases r <;> rfl

theorem sourceSlope (p : State F) (v : Inputs F) (b : UpperBand) (h : HalfIdx)
    (br : BranchIdx) (bills : ∀ t ∈ emitted p (physicalBand b) (middle h) (role br) v,
        0 ≤ t.2) : assignment p v h br 1 / 100 ≤ assignment p v h br 6 := by
  have hs : assignment p v h br 1 = p.s := by rfl
  have hw : assignment p v h br 6 = p.w := by rfl
  have x := bills _ (firstRow p v b h br)
  rw [hs,hw]
  change 0 ≤ p.w - (1/100)*p.s at x
  grind only

namespace Wire
open Leaf4OctTreeKernel

inductive Tree (α : Type) where
  | nil
  | bin (a : α) (left right : Tree α)
  deriving DecidableEq

def Tree.at? {α : Type} : Tree α → Nat → Option α
  | .nil, _ => none
  | .bin a _ _, 0 => some a
  | .bin _ l r, n+1 => if n%2 = 0 then l.at? (n/2) else r.at? (n/2)

def Tree.count {α : Type} : Tree α → Nat
  | .nil => 0
  | .bin _ l r => 1+l.count+r.count

structure Matrix where
  ops : Tree Op
  rows : Tree Row
  deriving DecidableEq

structure Data where
  matrix : Matrix
  boxSize : Nat
  boxData : Nat

open Classical in
noncomputable def eval (u prev : Nat → F) (k : Nat) : Op → F
  | .prim => u k
  | .lin c d ts => (Int.cast c + dotList prev ts) / Int.cast d
  | .mul i j => prev i * prev j / Int.cast (100000000 : Int)
  | .div i j => prev i * Int.cast (100000000 : Int) / prev j
  | .pos i => if prev i ≤ 0 then 0 else prev i

def Runs (ops : Nat → Option Op) (u z : Nat → F) : Prop :=
  ∀ k, z k = match ops k with
    | none => 0
    | some t => eval u (fun i => if _h : i < k then z i else 0) k t

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Runs.unique {ops : Nat → Option Op} {u z z' : Nat → F} (a : Runs ops u z)
    (b : Runs ops u z') : z = z' := by
  funext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have same : (fun i => if _h : i < k then z i else 0) =
        (fun i => if _h : i < k then z' i else 0) := by
      funext i; split <;> first | apply ih; assumption | rfl
    rw [a k,b k,same]

/-- Only identities of earlier factors and the two elementary clipping
inequalities. This contains no physical or static row hypothesis. -/
structure Factors (ops : Nat → Option Op) (z : Nat → F) : Prop where
  affine : ∀ k c d ts, ops k = some (.lin c d ts) → 0 < d →
    (∀ i ∈ ts.map Prod.fst, i < k) →
    Int.cast d*z k = Int.cast c + dotList z ts
  clip : ∀ k j, ops k = some (.pos j) → j < k → 0 ≤ z k ∧ z j ≤ z k

theorem castPositive {a : Int} (h : 0 < a) : 0 < (Int.cast a : F) := by
  have h' := OrderedRing.nonneg_intCast_of_nonneg (R := F) (a-1) (by omega)
  rw [Ring.intCast_sub,Ring.intCast_ofNat] at h'; grind only

end Wire

set_option hygiene false in
open Lean Elab Command in
elab "packed_adapter " label:ident " from " ns:ident : command => do
  let pre := ns.getId
  let n := fun (s : Name) => mkIdent (pre ++ s)
  let cmd ← `(namespace $label
    open Leaf4OctTreeKernel
    def tree {α β : Type} (f : α → β) : $(n `Table) α → Wire.Tree β
      | .nil => .nil
      | .bin a l r => .bin (f a) (tree f l) (tree f r)
    def op : $(n `Op) → Leaf4OctTreeKernel.Op
      | .prim => .prim
      | .lin c d ts => .lin c d ts
      | .mul i j => .mul i j
      | .div i j => .div i j
      | .pos i => .pos i
    def row (r : $(n `C.Row) Nat) : Leaf4OctTreeKernel.Row := ⟨r.terms,r.rhs*100000000⟩
    def data (m : $(n `Model)) : Wire.Data :=
      ⟨⟨tree op m.ops,tree row m.rows⟩,m.root.size,m.root.data⟩
    theorem lookup {α β : Type} (f : α → β) (t : $(n `Table) α) (j : Nat) :
        (tree f t).at? j = (t.at? j).map f := by
      induction t generalizing j with
      | nil => rfl
      | bin a l r il ir =>
        cases j with
        | zero => rfl
        | succ k =>
          simp only [tree,Wire.Tree.at?,$(n `Table.at?):ident]
          split <;> first | apply il | apply ir
    theorem dot_eq {R : Type} [Lean.Grind.CommRing R] (z : Nat → R) (ts : List (Nat × Int)) :
        Leaf4OctTreeKernel.dotList z ts = $(n `C.dot) z ts := by
      induction ts with
      | nil => rfl
      | cons t ts ih => cases t; simp only [Leaf4OctTreeKernel.dotList,$(n `C.dot):ident,ih]
    theorem runs {R : Type} [Field R] [LE R] (m : $(n `Model)) (u : Nat → R) :
        Wire.Runs (data m).matrix.ops.at? u ($(n `lift) m u) := by
      intro k
      change $(n `lift) m u k = match (tree op m.ops).at? k with
        | none => 0
        | some t => Wire.eval u (fun i => if _h : i < k then $(n `lift) m u i else 0) k t
      rw [$(n `lift):ident,lookup]
      cases e : m.ops.at? k with
      | none => rfl
      | some o =>
        cases o <;> first | rfl | simp only [Option.map_some,op,Wire.eval,$(n `Op.eval):ident,dot_eq]
    theorem factors {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
        [Std.LawfulOrderLT R] [OrderedRing R] (m : $(n `Model)) (u : Nat → R) :
        Wire.Factors (data m).matrix.ops.at? ($(n `lift) m u) := by
      classical
      constructor
      · intro k c d ts hit pos parents
        change (tree op m.ops).at? k = _ at hit
        rw [lookup] at hit
        obtain ⟨o,ho,eq⟩ := Option.map_eq_some_iff.mp hit
        cases o <;> cases eq
        have e := $(n `lift_eq) u ho parents
        change _ = (Int.cast c + $(n `C.dot) _ ts) / Int.cast d at e
        rw [dot_eq,e]
        have nz : (Int.cast d : R) ≠ 0 := by have := Wire.castPositive (F := R) pos; grind only
        rw [CommSemiring.mul_comm,Field.div_mul_cancel nz]
      · intro k j hit lt
        change (tree op m.ops).at? k = _ at hit
        rw [lookup] at hit
        obtain ⟨o,ho,eq⟩ := Option.map_eq_some_iff.mp hit
        cases o <;> cases eq
        have e := $(n `lift_eq) u ho (by simpa only [$(n `Op.parents):ident,List.mem_singleton] using
          (fun i (h : i = j) => h ▸ lt))
        change _ = (if _ ≤ 0 then 0 else _) at e
        split at e <;> grind only
    theorem nativeRows {R : Type} [Lean.Grind.CommRing R] [LE R] (m : $(n `Model))
        (z : Nat → R)
        (all : ∀ j r, ((data m).matrix.rows.at? j) = some r →
          Leaf4OctTreeKernel.RowSatisfied z r) : $(n `C.Feasible) $(n `S) m.rows.at? z := by
      intro j r hit
      have here : (data m).matrix.rows.at? j = some (row r) := by
        change (tree row m.rows).at? j = _
        rw [lookup,hit]; rfl
      have h := all j _ here
      change Leaf4OctTreeKernel.dotList z r.terms ≤ Int.cast (r.rhs*100000000) at h
      rw [dot_eq] at h
      exact h
    end $label)
  elabCommand cmd

packed_adapter H1 from Erdos1033.Band1High
packed_adapter L1 from Erdos1033.Band1Low
packed_adapter B2 from Erdos1033.Band2Replay
packed_adapter B3 from Erdos1033.Band3Replay
packed_adapter B4 from Erdos1033.Band4Replay
packed_adapter B5 from Erdos1033.Band5Replay
packed_adapter B6 from Erdos1033.Band6Replay
packed_adapter B7 from Erdos1033.Band7Replay
packed_adapter B8 from Erdos1033.Band8Replay

def packed : AllNineBands.Root → Option Wire.Data
  | .band0Low _ | .band0High _ => none
  | .band1High r => some (H1.data (Band1High.branch r))
  | .band1Low r => some (L1.data (Band1Low.branch r))
  | .band2 h r => some (B2.data (Band2Replay.branch h r))
  | .band3 h r => some (B3.data (Band3Replay.branch h r))
  | .band4 h r => some (B4.data (Band4V3.branch h r))
  | .band5 h r => some (B5.data (Band5Replay.branch h r))
  | .band6 h r => some (B6.data (Band6Replay.branch h r))
  | .band7 h r => some (B7.data (Band7Replay.branch h r))
  | .band8 h r => some (B8.data (Band8Replay.branch h r))

noncomputable def nativeLift (r : AllNineBands.Root) (u : Nat → F) : Nat → F :=
  let grid := fun j => 100000000*u j
  match r with
  | .band0Low _ | .band0High _ => fun _ => 0
  | .band1High t => Band1High.lift (Band1High.branch t) grid
  | .band1Low t => Band1Low.lift (Band1Low.branch t) grid
  | .band2 h t => Band2Replay.lift (Band2Replay.branch h t) grid
  | .band3 h t => Band3Replay.lift (Band3Replay.branch h t) grid
  | .band4 h t => Band4Replay.lift (Band4V3.branch h t) grid
  | .band5 h t => Band5Replay.lift (Band5Replay.branch h t) grid
  | .band6 h t => Band6Replay.lift (Band6Replay.branch h t) grid
  | .band7 h t => Band7Replay.lift (Band7Replay.branch h t) grid
  | .band8 h t => Band8Replay.lift (Band8Replay.branch h t) grid

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem native_of_packed {r : AllNineBands.Root} {d : Wire.Data} (hd : packed r = some d)
    (u : Nat → F) (ok : ∀ j t, d.matrix.rows.at? j = some t →
      Leaf4OctTreeKernel.RowSatisfied (nativeLift r u) t) : NativeRows r u := by
  cases r <;> simp only [packed,Option.some.injEq,reduceCtorEq] at hd
  all_goals subst d
  all_goals first
    | exact H1.nativeRows _ _ ok | exact L1.nativeRows _ _ ok | exact B2.nativeRows _ _ ok
    | exact B3.nativeRows _ _ ok | exact B4.nativeRows _ _ ok | exact B5.nativeRows _ _ ok
    | exact B6.nativeRows _ _ ok | exact B7.nativeRows _ _ ok | exact B8.nativeRows _ _ ok

theorem factors_of_packed {r : AllNineBands.Root} {d : Wire.Data} (hd : packed r = some d)
    (u : Nat → F) : Wire.Factors d.matrix.ops.at? (nativeLift r u) := by
  cases r <;> simp only [packed,Option.some.injEq,reduceCtorEq] at hd
  all_goals subst d
  all_goals first
    | exact H1.factors _ _ | exact L1.factors _ _ | exact B2.factors _ _ | exact B3.factors _ _
    | exact B4.factors _ _ | exact B5.factors _ _ | exact B6.factors _ _ | exact B7.factors _ _
    | exact B8.factors _ _

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem runs_of_packed {r : AllNineBands.Root} {d : Wire.Data} (hd : packed r = some d)
    (u : Nat → F) : Wire.Runs d.matrix.ops.at? (fun i => 100000000*u i) (nativeLift r u) := by
  cases r <;> simp only [packed,Option.some.injEq,reduceCtorEq] at hd
  all_goals subst d
  all_goals first
    | exact H1.runs _ _ | exact L1.runs _ _ | exact B2.runs _ _ | exact B3.runs _ _
    | exact B4.runs _ _ | exact B5.runs _ _ | exact B6.runs _ _ | exact B7.runs _ _
    | exact B8.runs _ _

private def emptyData : Wire.Data := ⟨⟨.nil,.nil⟩,0,0⟩

def selected (b : UpperBand) (h : HalfIdx) (br : BranchIdx) : Wire.Data :=
  (packed (nativeRoot b.succ h br)).getD emptyData

theorem selected_present (b : UpperBand) (h : HalfIdx) (br : BranchIdx) :
    packed (nativeRoot b.succ h br) = some (selected b h br) := by
  have hr := bandOf_nativeRoot b.succ h br
  generalize he : nativeRoot b.succ h br = r at *
  unfold selected
  rw [he]
  cases r <;> first | rfl | exact False.elim (Fin.succ_ne_zero _ hr.symm)

set_option maxHeartbeats 6000000 in
/-- Every coefficient, right hand side and factor instruction, in its actual
slot, is shared by the eight bands of a fixed order/role. Boxes are separate. -/
theorem sameMatrix (b : UpperBand) (h : HalfIdx) (br : BranchIdx) :
    (selected b h br).matrix = (selected 0 h br).matrix := by
  cases h <;> revert b br <;> decide +kernel

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sameLift (b : UpperBand) (h : HalfIdx) (br : BranchIdx) (u : Nat → F) :
    nativeLift (nativeRoot b.succ h br) u = nativeLift (nativeRoot (0 : UpperBand).succ h br) u := by
  have a := runs_of_packed (selected_present b h br) u
  rw [sameMatrix b h br] at a
  exact a.unique (runs_of_packed (selected_present 0 h br) u)

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sameEmitted (p : State F) (v : Inputs F) (b : UpperBand) (o : MiddleOrder) (r : MainRole) :
    emitted p (physicalBand b) o r v = emitted p .b1 o r v := by
  have nb : physicalBand b ≠ .b0 := by
    match b with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +kernel
  simp (config := {zeta := false}) only [emitted,nb,reduceCtorEq,ite_false]

def bounds (b : UpperBand) (h : HalfIdx) (br : BranchIdx) : List (Int × Int) :=
  let r := role br
  let w := massWindow b.succ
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

private def encode (iv : Int × Int) : Nat :=
  (iv.1+140737488355328).toNat + (iv.2+140737488355328).toNat*2^48

private def packedBounds : List (Int × Int) → Nat
  | [] => 0
  | x::xs => encode x + 2^96 * packedBounds xs

theorem allPrimitiveBoxes (b : UpperBand) (h : HalfIdx) (br : BranchIdx) :
    (selected b h br).boxSize = (bounds b h br).length ∧
    (selected b h br).boxData = packedBounds (bounds b h br) := by
  cases h <;> revert b br <;> decide +kernel

namespace Wire
open Leaf4OctTreeKernel

def direct : HalfIdx → BranchIdx → Nat
  | .high, 0 => 0x43279f0fffffffffff80000000000000100000
  | .high, 1 => 0x243f0009e7f807c00000f0fffffffffff80000000000000100000
  | .high, 2 => 0x90fc009e67c00000f0fffffffffff80000000000000100000
  | .high, 3 => 0xff00c24924cff806490fe1f807c0fff000c03e7f3ff381ce1f90fc009e67c00000f0fffffffffff80000000000000100000
  | .high, 4 => 0x3fc030924933fe019243f87e01f03ffc00300f9fcffce07387e43f0027867c00000f0fffffffffff80000000000000100000
  | .high, 5 => 0x781fe0018492499ff00c921fc3f000c300038181ffe000006001f3f9fff381ce07e43f0027867c00000f0fffffffffff80000000000000100000
  | .low, 0 => 0x10c9e1f0fffffffffff80000000000000100000
  | .low, 1 => 0x90fc002787f807c00000f0fffffffffff80000000000000100000
  | .low, 2 => 0x243f0027867c00000f0fffffffffff80000000000000100000
  | .low, 3 => 0x3fc030924933fe019243f87e007c03ffc0000000c03e7f3ff381ce07e43f0027867c00000f0fffffffffff80000000000000100000
  | .low, 4 => 0x3fc030924933fe019243f87e007c03ffc0000000c03e7f3fe4e07387e43f0027867c00000f0fffffffffff80000000000000100000
  | .low, 5 => 0x1e07f80061249267fc032487f0fc000c3000381807ff80000000006001f3f9ff3ce07381f90fc009e067c00000f0fffffffffff80000000000000100000

private def timesTerms (d : Int) (ts : List (Nat × Int)) :=
  ts.map fun (j,a) => (j,d*a)

private def timesRow (d : Int) (r : Row) : Row := ⟨timesTerms d r.terms,d*r.rhs⟩
private def multiple (d : Int) (r pattern : Row) : Bool :=
  decide (0 < d) && decide (timesRow d r = timesRow 100000000 pattern)

private theorem dot_times {R : Type} [CommRing R] (z : Nat → R) (ts : List (Nat × Int)) (d : Int) :
    dotList z (timesTerms d ts) = Int.cast d * dotList z ts := by
  induction ts with
  | nil => simp [timesTerms,dotList,Semiring.mul_zero]
  | cons t ts ih =>
    obtain ⟨j,a⟩ := t
    change Int.cast (d*a)*z j + dotList z (timesTerms d ts) = Int.cast d*(Int.cast a*z j+dotList z ts)
    rw [Ring.intCast_mul,ih]; grind only

private theorem dot_cat {R : Type} [CommRing R] (z : Nat → R) (a b : List (Nat × Int)) :
    dotList z (a++b) = dotList z a + dotList z b := by
  induction a with
  | nil => change _ = 0 + _; grind only
  | cons t ts ih => cases t; simp only [List.cons_append,dotList,ih]; grind only

private theorem multiple_sound {z : Nat → F} {d : Int} {r p : Row} (m : multiple d r p)
    (sat : RowSatisfied z p) : RowSatisfied z r := by
  obtain ⟨hd,eq⟩ := Bool.and_eq_true_iff.mp m
  have pos : 0 < (Int.cast d : F) := castPositive (_root_.of_decide_eq_true hd)
  have same := _root_.of_decide_eq_true eq
  have terms := congrArg (fun (t : Row) => dotList z t.terms) same
  change dotList z (timesTerms d r.terms) = dotList z (timesTerms 100000000 p.terms) at terms
  rw [dot_times,dot_times] at terms
  have constant := congrArg (fun (t : Row) => (Int.cast t.rhs : F)) same
  change Int.cast (d*r.rhs) = Int.cast (100000000*p.rhs) at constant
  rw [Ring.intCast_mul,Ring.intCast_mul] at constant
  unfold RowSatisfied at *
  apply Classical.byContradiction
  intro bad
  have lt := OrderedRing.mul_lt_mul_of_pos_left (Std.not_le.mp bad) pos
  grind only

private def pattern (k : Nat) (c d : Int) (ts : List (Nat × Int)) (forward : Bool) : Row :=
  if forward then ⟨(k,-d)::ts,-c⟩ else ⟨timesTerms (-1) ts ++ [(k,d)],c⟩

private theorem pattern_sound {z : Nat → F} {k : Nat} {c d : Int} {ts : List (Nat × Int)}
    (eq : Int.cast d * z k = Int.cast c + dotList z ts) (forward : Bool) :
    RowSatisfied z (pattern k c d ts forward) := by
  cases forward <;> simp only [pattern,Bool.false_eq_true,ite_true,ite_false,
    RowSatisfied,dotList,dot_cat,dot_times,Ring.intCast_neg] <;> grind only

private def older (k : Nat) (ts : List (Nat × Int)) : Bool := ts.all (fun t => t.1 < k)

private theorem older_ok {k : Nat} {ts : List (Nat × Int)} (ok : older k ts) :
    ∀ i ∈ ts.map Prod.fst, i < k := by
  intro i hi
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
  exact _root_.of_decide_eq_true (List.all_eq_true.mp ok t ht)

private def byFactor (ops : Nat → Option Op) (r : Row) (k : Nat) : Bool :=
  match ops k with
  | some (.lin c d ts) =>
    older k ts && (multiple d r (pattern k c d ts true) || multiple d r (pattern k c d ts false))
  | some (.pos j) => decide (j < k) &&
    (multiple 1 r ⟨[(k,-1)],0⟩ || multiple 1 r (pattern k 0 1 [(j,1)] true) ||
      match ops j with
      | some (.lin c d ts) => older j ts && multiple d r (pattern k c d ts true)
      | _ => false)
  | _ => false

private theorem byFactor_sound {z : Nat → F} {ops : Nat → Option Op} (f : Factors ops z)
    {r : Row} {k : Nat} (ok : byFactor ops r k) : RowSatisfied z r := by
  unfold byFactor at ok
  split at ok
  · rename_i c d ts hit
    obtain ⟨old,alts⟩ := Bool.and_eq_true_iff.mp ok
    rcases Bool.or_eq_true_iff.mp alts with a | b
    · have h := _root_.of_decide_eq_true (Bool.and_eq_true_iff.mp a).1
      exact multiple_sound a (pattern_sound (f.affine _ _ _ _ hit h (older_ok old)) _)
    · have h := _root_.of_decide_eq_true (Bool.and_eq_true_iff.mp b).1
      exact multiple_sound b (pattern_sound (f.affine _ _ _ _ hit h (older_ok old)) _)
  · rename_i j hit
    obtain ⟨lt,alts⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨zero,diff⟩ := f.clip k j hit (_root_.of_decide_eq_true lt)
    rcases Bool.or_eq_true_iff.mp alts with first | last
    · rcases Bool.or_eq_true_iff.mp first with a | b
      · apply multiple_sound a
        simp only [RowSatisfied,dotList]; grind only
      · apply multiple_sound b
        simp only [pattern,ite_true,RowSatisfied,dotList]; grind only
    · split at last
      · rename_i c d ts line
        obtain ⟨old,test⟩ := Bool.and_eq_true_iff.mp last
        have hd := _root_.of_decide_eq_true (Bool.and_eq_true_iff.mp test).1
        have eq := f.affine _ _ _ _ line hd (older_ok old)
        have le := OrderedRing.mul_le_mul_of_nonneg_left diff (Std.le_of_lt (castPositive (F := F) hd))
        apply multiple_sound test
        simp only [pattern,ite_true,RowSatisfied,dotList,Ring.intCast_neg]; grind only
      · contradiction
  · contradiction

private def covered (ops : Nat → Option Op) (r : Row) : Bool :=
  r.terms.any fun t => byFactor ops r t.1

private theorem covered_sound {ops : Nat → Option Op} {z : Nat → F} (f : Factors ops z)
    {r : Row} (ok : covered ops r) : RowSatisfied z r :=
  let ⟨_,_,test⟩ := List.any_eq_true.mp ok
  byFactor_sound f test

def Tree.cap {α : Type} : Tree α → Nat
  | .nil => 0 | .bin _ l r => 2 * max l.cap r.cap + 1

theorem Tree.bounded {α : Type} {t : Tree α} {j : Nat} {a : α} (e : t.at? j = some a) :
    j < t.cap := by
  induction t generalizing j with
  | nil => cases e
  | bin x l r il ir =>
    cases j with
    | zero => simp [Tree.cap]
    | succ k =>
      simp only [Tree.at?] at e
      unfold Tree.cap
      split at e
      · have := il e; omega
      · have := ir e; omega

def audit (m : Matrix) (mask : Nat) : Bool :=
  (List.range m.rows.cap).all fun j =>
    match m.rows.at? j with | none => true | some r => mask.testBit j || covered m.ops.at? r

set_option maxHeartbeats 6000000 in
/-- Every unmarked row in every original matrix is a proved consequence of
an affine definition or a positive part, not an extra physical inequality. -/
theorem everyHelper (b : UpperBand) (h : HalfIdx) (br : BranchIdx) :
    audit (selected b h br).matrix (direct h br) = true := by
  rw [sameMatrix b h br]
  cases h <;> revert br <;> decide +kernel

def ordinal (mask j : Nat) := (List.range j).countP (fun i => mask.testBit i)

def explicitCount : BranchIdx → Nat
  | 0 => 59 | 1 => 76 | 2 => 70 | 3 => 170 | 4 => 170 | 5 => 181

set_option maxHeartbeats 6000000 in
theorem masksComplete (b : UpperBand) (h : HalfIdx) (br : BranchIdx) :
    let m := (selected b h br).matrix
    let mask := direct h br
    mask >>> m.rows.cap = 0 ∧ ordinal mask m.rows.cap = explicitCount br ∧
      (List.range m.rows.cap).all (fun j => !mask.testBit j || (m.rows.at? j).isSome) = true := by
  rw [sameMatrix b h br]
  cases h <;> revert br <;> decide +kernel

set_option maxHeartbeats 1500000 in
omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem emittedCount (p : State F) (v : Inputs F) (b : UpperBand) (h : HalfIdx) (br : BranchIdx) :
    (emitted p (physicalBand b) (middle h) (role br) v).length = explicitCount br := by
  rw [sameEmitted]
  match br with | 0 | 1 | 2 | 3 | 4 | 5 => cases h <;> rfl

/-- A precise algebraic comparison: compare the signed *value*, not just its
sign, at the same occurrence (labels alone are ambiguous). -/
def Agreement (row : Nat → Option Row) (mask : Nat) (z : Nat → F) (bills : List (Nat × F)) :=
  ∀ j r, row j = some r → mask.testBit j = true →
    ∃ t, bills[ordinal mask j]? = some t ∧
      Int.cast r.rhs - dotList z r.terms = 10000000000000000*t.2

theorem reflectCover {ops : Nat → Option Op} {rows : Nat → Option Row} {z : Nat → F}
    {mask : Nat} {bills : List (Nat × F)} (f : Factors ops z)
    (others : ∀ j r, rows j = some r → mask.testBit j || covered ops r)
    (values : Agreement rows mask z bills) (paid : ∀ t ∈ bills, 0 ≤ t.2) :
    ∀ j r, rows j = some r → RowSatisfied z r := by
  intro j r hit
  rcases Bool.or_eq_true_iff.mp (others j r hit) with active | helper
  · obtain ⟨t,mem,eq⟩ := values j r hit active
    have nonneg := paid t (List.mem_of_getElem? mem)
    unfold RowSatisfied; grind only
  · exact covered_sound f helper

/-- Applies also to the native radix-eight representation; its absent slots
do not contribute fake rows. -/
theorem octreeReflection (m : Leaf4OctTreeKernel.Model) {z : Nat → F} {mask : Nat}
    {bills : List (Nat × F)} (f : Factors m.ops.get z)
    (others : ∀ j r, m.rows.get j = some r → mask.testBit j || covered m.ops.get r)
    (values : Agreement m.rows.get mask z bills) (paid : ∀ t ∈ bills, 0 ≤ t.2) :
    ∀ j r, m.rows.get j = some r → RowSatisfied z r := reflectCover f others values paid
end Wire

noncomputable def Agreement (p : State F) (v : Inputs F) (b : UpperBand) (h : HalfIdx)
    (br : BranchIdx) : Prop :=
  Wire.Agreement (selected b h br).matrix.rows.at? (Wire.direct h br)
    (nativeLift (nativeRoot b.succ h br) (assignment p v h br))
    (emitted p (physicalBand b) (middle h) (role br) v)

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem agreement_iff_reference (p : State F) (v : Inputs F) (b : UpperBand) (h : HalfIdx)
    (br : BranchIdx) : Agreement p v b h br ↔ Agreement p v 0 h br := by
  unfold Agreement
  rw [sameMatrix b h br,sameLift b h br,sameEmitted p v b]
  rfl

theorem toNative (p : State F) (v : Inputs F) (b : UpperBand) (h : HalfIdx) (br : BranchIdx)
    (box : PrimitiveBox (nativeRoot b.succ h br) (assignment p v h br))
    (eqs : Agreement p v b h br)
    (paid : ∀ t ∈ emitted p (physicalBand b) (middle h) (role br) v, 0 ≤ t.2) :
    All9NativeFeasible (F := F) b.succ h br := by
  apply dispatch_from_box _ _ _ _ box (sourceSlope _ _ _ _ _ paid)
  apply native_of_packed (selected_present b h br)
  apply Wire.reflectCover (factors_of_packed (selected_present b h br) _) _ eqs paid
  intro j r hit
  have t := List.all_eq_true.mp (Wire.everyHelper b h br) j (List.mem_range.mpr (Wire.Tree.bounded hit))
  simpa only [hit] using t

theorem excluded (p : State F) (v : Inputs F) (b : UpperBand) (h : HalfIdx) (br : BranchIdx)
    (box : PrimitiveBox (nativeRoot b.succ h br) (assignment p v h br))
    (eqs : Agreement p v b h br)
    (paid : ∀ t ∈ emitted p (physicalBand b) (middle h) (role br) v, 0 ≤ t.2) : False :=
  all_108_roots_excluded _ _ _ (toNative p v b h br box eqs paid)

/-- This applies to *any* proposed replacement for the bridge hypotheses.
It is impossible to exhibit a rational inhabitant of all of them and also
prove that they suffice for native feasibility. -/
theorem noJointRationalControl (b : UpperBand) (h : HalfIdx) (br : BranchIdx) (P : Prop)
    (bridge : P → All9NativeFeasible (F := Rat) b.succ h br) : ¬ P :=
  fun hp => all_108_roots_excluded _ _ _ (bridge hp)

namespace Control
open Band1High

def state : State Rat := ⟨0,4/25,1/2,1/50,3/200,1/40,1/500⟩
def inputs : Inputs Rat := ⟨1,1,0,1/50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
noncomputable abbrev u := assignment state inputs .high 0
private abbrev model := Band1High.H_noncheap.model
private noncomputable def grid (i : Nat) : Rat := 100000000*u i

private def candidate : Array Int := #[
  0,16000000,50000000,2000000,1500000,2500000,200000,100000000,100000000,0,2000000,0,
  0,50000000,1000000,750000,2000000,30000,1000000,250000,2500,48000000,24000000,5000000,
  0,0,3500000,0,0,4500000,720000,0,0,5000000,13300000,26600000,48000000,96000000,
  4000000,2000000,2000000,70000,2000000,1000000,6000000,960000,19500000,487500,2000000,
  320000,17500000,437500,266000,-3800000,-505400,100000000,2500000,2500000,13300000,200000,
  0,0,-1750000,-875000,-1750000,0,0,48500000,24250000,2500000,332500,15800000,6700000,
  1058600,62500,332500,0,1000000,2000000,31600000,0,2000000,20000,100000000,27500,27500,
  1250000,0,0,26800000,670000,670000,0,13750,0,0,0,0,1750000,0,7000,339500,0,31800000,
  0,0,0,0,0,0,0,0,0,0,3000000,750000,22500,5000,1000000,0,150000000,75000000,1250000,
  2500000,13700000,342500,-600400,13500000,0,0,25000000,50000000,50000000,50000000,0]

private def z (i : Nat) : Rat := if i < 256 then Int.cast (candidate[i]?.getD 0) else 0
private noncomputable def rhs (k : Nat) : Rat :=
  match model.ops.at? k with
  | none => 0
  | some op => op.eval grid (fun i => if i < k then z i else 0) k

private theorem validated : Band1High.lift model grid = z := by
  have test : ∀ i : Fin 256, z i.val = rhs i.val := by decide +kernel
  have cap : model.ops.cap ≤ 256 := by decide +kernel
  funext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [Band1High.lift]
    have same : (fun i => if _h : i < k then Band1High.lift model grid i else 0) =
        (fun i => if i < k then z i else 0) := by
      funext i; by_cases h : i < k <;> simp only [h,dite_true,dite_false,ite_true,ite_false]
      exact ih i h
    change (match model.ops.at? k with
      | none => 0
      | some op => op.eval grid (fun i => if _h : i < k then Band1High.lift model grid i else 0) k) = z k
    rw [same]
    by_cases h : k < 256
    · exact (test ⟨k,h⟩).symm
    · cases e : model.ops.at? k with
      | none => simp only [z,h,ite_false]
      | some o => exact False.elim (h (Nat.lt_of_lt_of_le (model.ops.index_lt e) cap))

private def rowTest : Option (C.Row Nat) → Bool
  | none => true
  | some r => decide (C.dot z r.terms ≤ (Int.cast (r.rhs*S) : Rat))

private noncomputable def boxTest (k : Nat) : Bool := match model.root.read k with
  | none => true
  | some i => decide ((Int.cast i.1 : Rat) ≤ grid k ∧ grid k ≤ Int.cast i.2)

private noncomputable def alignTest (j : Nat) : Bool :=
  if !(Wire.direct .high 0).testBit j then true else
    match (H1.data model).matrix.rows.at? j,
        (emitted state .b1 .high .noncheap inputs)[Wire.ordinal (Wire.direct .high 0) j]? with
    | none,_ => true
    | some r,some t => decide (Int.cast r.rhs - Leaf4OctTreeKernel.dotList z r.terms =
        10000000000000000*t.2)
    | _,_ => false

set_option maxHeartbeats 1500000 in
/-- Compare the exact signed values of all 59 occurrences at this point;
agreement does not just test whether the two lists have the same signs. -/
theorem actualAgreement : Agreement state inputs 0 .high 0 := by
  change Wire.Agreement (H1.data model).matrix.rows.at? (Wire.direct .high 0)
    (Band1High.lift model grid) (emitted state .b1 .high .noncheap inputs)
  rw [validated]
  have test : ∀ i : Fin (H1.data model).matrix.rows.cap, alignTest i.val = true := by decide +kernel
  intro j r hit active
  have ok := test ⟨j,Wire.Tree.bounded hit⟩
  change alignTest j = true at ok
  simp only [alignTest,active,Bool.not_true,Bool.false_eq_true,ite_false,hit] at ok
  cases e : (emitted state .b1 .high .noncheap inputs)[Wire.ordinal (Wire.direct .high 0) j]? with
  | none => rw [e] at ok; contradiction
  | some t => exact ⟨t,rfl,_root_.of_decide_eq_true (by simpa only [e] using ok)⟩

/-- All 59 active physical inequalities and all 151 native matrix rows hold.
Only the score interval fails. No numerical exclusion is used in this proof. -/
theorem allRowsExceptScoreBox :
    Leaf4RawBills.InBand .b1 state.s state.w ∧ StrictOrder state .high ∧
    StrictRole state (0 : Rat) 0 .noncheap ∧
    (∀ row ∈ emitted state .b1 .high .noncheap inputs, 0 ≤ row.2) ∧
    C.Feasible S model.rows.at? (Band1High.lift model grid) ∧
    (∀ j, j ≠ 0 → ∀ i, model.root.read j = some i → Band1High.Within (grid j) i) ∧
    model.root.read 0 = some (3612270,3940000) ∧ grid 0 = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,by decide +kernel,by decide +kernel⟩
  · dsimp [Leaf4RawBills.InBand,window,lower,pivot]; decide +kernel
  · unfold StrictOrder; decide +kernel
  · unfold StrictRole; decide +kernel
  · decide +kernel
  · rw [validated]
    have t : ∀ j : Fin model.rows.cap, rowTest (model.rows.at? j.val) = true := by decide +kernel
    intro j r hit
    have hj := t ⟨j,model.rows.index_lt hit⟩
    change rowTest (model.rows.at? j) = true at hj
    rw [hit] at hj
    change C.dot z r.terms ≤ (Int.cast (r.rhs*S) : Rat)
    exact _root_.of_decide_eq_true hj
  · have t : ∀ j : Fin model.root.size, j.val ≠ 0 → boxTest j.val = true := by decide +kernel
    intro j ne i hit
    by_cases small : j < model.root.size
    · have h := t ⟨j,small⟩ ne
      change boxTest j = true at h
      unfold boxTest at h; rw [hit] at h
      change (Int.cast i.1 : Rat) ≤ grid j ∧ grid j ≤ Int.cast i.2
      exact _root_.of_decide_eq_true h
    · simp [Packed.read,small] at hit

/-- In the other direction, a point strictly inside the score interval has
every native primitive bound. Here emitted R010, not a box, really fails. -/
theorem boxWithoutRows :
    let p : State Rat := { state with d := 3/80 }
    let u' := assignment p inputs .high 0
    PrimitiveBox (nativeRoot (0 : UpperBand).succ .high 0) u' ∧
      (10,(-1/500 : Rat)) ∈ emitted p .b1 .high .noncheap inputs ∧ (-1/500 : Rat) < 0 := by
  dsimp only
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  let u' := assignment ({ state with d := 3/80 } : State Rat) inputs .high 0
  let good := fun j => match model.root.read j with
    | none => true
    | some i => decide ((Int.cast i.1 : Rat) ≤ 100000000*u' j ∧ 100000000*u' j ≤ Int.cast i.2)
  have all : ∀ j : Fin model.root.size, good j.val = true := by decide +kernel
  intro j i hit
  change model.root.read j = some i at hit
  by_cases small : j < model.root.size
  · have t := all ⟨j,small⟩
    change (match model.root.read j with
      | none => true
      | some i => decide ((Int.cast i.1 : Rat) ≤ 100000000*u' j ∧
        100000000*u' j ≤ Int.cast i.2)) = true at t
    rw [hit] at t
    exact _root_.of_decide_eq_true t
  · simp [Packed.read,small] at hit
end Control

end Erdos1033.Leaf4Bands1To8
