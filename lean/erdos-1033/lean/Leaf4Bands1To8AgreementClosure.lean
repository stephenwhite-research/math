import Leaf4Bands1To8EmittedBridge
import Init.Grind.FieldNormNum

/-! Signed agreement uses physical units inside the factor DAG. In particular,
division and clipping do not introduce a nonvanishing or strict-sign premise. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace Erdos1033.Leaf4Bands1To8.Closure
open Lean.Grind Leaf4RawBills MarkedToLP MarkedBranch MainStripBandAssembler
open AllNineBandsUnifiedStripRefutation Leaf4OctTreeKernel
attribute [local instance] Ring.intCast Semiring.natCast
private local instance : Ord Rat := ⟨fun a b =>
  match compare a.num b.num with | .eq => compare a.den b.den | k => k⟩

private inductive E where
  | var (i : Nat)
  | lit (n : Nat)
  | rat (c : Rat)
  | add (a b : E)
  | sub (a b : E)
  | mul (a b : E)
  | div (a b : E)
  | inv (a : E)
  | pos (a : E)
  | max (a b : E)
  deriving Inhabited, BEq, ReflBEq, LawfulBEq

private def order (a b : E) : Ordering :=
  match a,b with
  | .var i,.var j | .lit i,.lit j => compare i j
  | .rat c,.rat d => compare c d
  | .inv a,.inv b | .pos a,.pos b => order a b
  | .add a b,.add c d | .sub a b,.sub c d | .mul a b,.mul c d
  | .div a b,.div c d | .max a b,.max c d => (order a c).then (order b d)
  | a,b => compare a.ctorIdx b.ctorIdx
termination_by structural a

private local instance : Ord E := ⟨order⟩

private abbrev Mon := List E
private abbrev Poly := List (Mon × Rat)

variable {F : Type} [Field F] [LE F]
open Field.NormNum

private noncomputable def val (x : Nat → F) : E → F
  | .var i => x i
  | .lit n => OfNat.ofNat n
  | .rat c => ofRat c
  | .add a b => val x a + val x b
  | .sub a b => val x a - val x b
  | .mul a b => val x a * val x b
  | .div a b => val x a / val x b
  | .inv a => (val x a)⁻¹
  | .pos a => Leaf4RawBills.pos (val x a)
  | .max a b => larger (val x a) (val x b)

private def monKey : Mon → E
  | [] => .lit 1
  | a::m => .mul a (monKey m)

private def key : Poly → E
  | [] => .lit 0
  | (m,c)::p => .add (.mul (.rat c) (monKey m)) (key p)

private noncomputable abbrev value (x : Nat → F) (p : Poly) := val x (key p)
private noncomputable abbrev monVal (x : Nat → F) (m : Mon) := val x (monKey m)

private def insertVar (a : E) : Mon → Mon
  | [] => [a]
  | b::m => if compare a b == .lt then a::b::m else b::insertVar a m

private def product : Mon → Mon → Mon
  | [], n => n
  | a::m, n => insertVar a (product m n)

private def term (m : Mon) (c : Rat) (p : Poly) : Poly :=
  if c == 0 then p else (m,c)::p

private def before (m n : Mon) := (compare m.length n.length).then (compare m n) == .lt

private def insert (m : Mon) (c : Rat) : Poly → Poly
  | [] => term m c []
  | (n,d)::p =>
    if m == n then term n (c+d) p
    else if before m n then term m c ((n,d)::p)
    else (n,d)::insert m c p

private def slowPlus : Poly → Poly → Poly
  | [], q => q
  | (m,c)::p, q => insert m c (slowPlus p q)

private def merge : Nat → Poly → Poly → Poly
  | 0,p,q => slowPlus p q
  | _+1,[],q => q
  | _+1,p,[] => p
  | k+1,(m,c)::p,(n,d)::q =>
    if m == n then term m (c+d) (merge k p q)
    else if before m n then (m,c)::merge k p ((n,d)::q)
    else (n,d)::merge k ((m,c)::p) q

private def plus := merge 256

private def timesMon (m : Mon) (c : Rat) : Poly → Poly
  | [] => []
  | (n,d)::p => term (product m n) (c*d) (timesMon m c p)

private def times : Poly → Poly → Poly
  | [], _ => []
  | (m,c)::p, q => plus (timesMon m c q) (times p q)

private def scale (c : Rat) : Poly → Poly
  | [] => []
  | (m,d)::p => term m (c*d) (scale c p)

private def const (c : Rat) : Poly := term [] c []
private def atom (a : E) : Poly := [([a],1)]
private def minus (p q : Poly) : Poly := plus p (scale (-1) q)
private def inverse : Poly → Poly
  | [] => []
  | [([],c)] => const c⁻¹
  | p => atom (.inv (key p))

private def norm : E → Poly
  | .var i => atom (.var i)
  | .lit n => const n
  | .rat c => const c
  | .add a b => plus (norm a) (norm b)
  | .sub a b => minus (norm a) (norm b)
  | .mul a b => times (norm a) (norm b)
  | .div a b => times (norm a) (inverse (norm b))
  | .inv a => inverse (norm a)
  | .pos a => atom (.pos (key (norm a)))
  | .max a b => atom (.max (key (norm a)) (key (norm b)))

omit [LE F] in
private theorem num_zero : (ofRat (0 : Rat) : F) = 0 := by
  change Int.cast (0 : Int) / Nat.cast 1 = (0 : F)
  rw [Ring.intCast_zero,Semiring.natCast_one,Field.div_eq_mul_inv,Semiring.zero_mul]
omit [LE F] in
private theorem num_one : (ofRat (1 : Rat) : F) = 1 := by
  change Int.cast (1 : Int) / Nat.cast 1 = (1 : F)
  rw [Ring.intCast_one,Semiring.natCast_one,Field.div_eq_mul_inv,Field.inv_one,Semiring.one_mul]

omit [LE F] in
private theorem num (n : Nat) : (ofRat (n : Rat) : F) = OfNat.ofNat n :=
  (natCast_eq n).symm.trans (Semiring.natCast_eq_ofNat _)

private theorem mon_insert (x : Nat → F) (a : E) (m : Mon) :
    monVal x (insertVar a m) = val x a * monVal x m := by
  induction m with
  | nil => rfl
  | cons b m ih =>
    simp only [insertVar]
    split
    · rfl
    · change val x b * monVal x (insertVar a m) = val x a * (val x b * monVal x m)
      rw [ih]; grind only

private theorem mon_product (x : Nat → F) (m n : Mon) :
    monVal x (product m n) = monVal x m * monVal x n := by
  induction m with
  | nil => exact (Semiring.one_mul _).symm
  | cons a m ih =>
    rw [product,mon_insert,ih]
    exact (Semiring.mul_assoc ..).symm

private theorem vterm (x : Nat → F) (m : Mon) (c : Rat) (p : Poly) :
    value x (term m c p) = ofRat c * monVal x m + value x p := by
  unfold term
  split
  · rename_i h; obtain rfl := eq_of_beq h
    rw [num_zero,Semiring.zero_mul,AddCommMonoid.zero_add]
  · rfl

private theorem vconst (x : Nat → F) (c : Rat) : value x (const c) = ofRat c := by
  rw [const,vterm]; change ofRat c * 1 + 0 = _; grind only

private theorem vatom (x : Nat → F) (a : E) : value x (atom a) = val x a := by
  change ofRat (1 : Rat) * (val x a * 1) + 0 = _
  rw [num_one]; grind only

variable [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

private theorem vinsert (x : Nat → F) (m : Mon) (c : Rat) (p : Poly) :
    value x (insert m c p) = ofRat c * monVal x m + value x p := by
  induction p with
  | nil => exact vterm ..
  | cons hd p ih =>
    obtain ⟨n,d⟩ := hd
    rw [insert]
    split
    · rename_i h; obtain rfl := eq_of_beq h
      rw [vterm,ofRat_add]
      change _ = _ + (ofRat d * monVal x m + value x p)
      grind only
    · split
      · exact vterm ..
      · change ofRat d * monVal x n + value x (insert m c p) =
            _ + (ofRat d * monVal x n + value x p)
        rw [ih]; grind only

private theorem vslowPlus (x : Nat → F) (p q : Poly) :
    value x (slowPlus p q) = value x p + value x q := by
  induction p with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons hd p ih =>
    obtain ⟨m,c⟩ := hd
    rw [slowPlus,vinsert,ih]; exact (AddCommMonoid.add_assoc ..).symm

private theorem vmerge (x : Nat → F) (k : Nat) (p q : Poly) :
    value x (merge k p q) = value x p + value x q := by
  induction k generalizing p q with
  | zero => exact vslowPlus ..
  | succ k ih =>
    cases p with
    | nil => exact (AddCommMonoid.zero_add _).symm
    | cons hd p =>
      obtain ⟨m,c⟩ := hd
      cases q with
      | nil => exact (AddCommMonoid.add_zero _).symm
      | cons hd q =>
        obtain ⟨n,d⟩ := hd
        rw [merge]
        split
        · rename_i h; obtain rfl := eq_of_beq h
          rw [vterm,ofRat_add,ih]
          change _ = (ofRat c * monVal x m + value x p) + (ofRat d * monVal x m + value x q)
          grind only
        · split
          · change ofRat c * monVal x m + value x (merge k p ((n,d)::q)) = _
            rw [ih]; exact (AddCommMonoid.add_assoc ..).symm
          · change ofRat d * monVal x n + value x (merge k ((m,c)::p) q) =
                value x ((m,c)::p) + (ofRat d * monVal x n + value x q)
            rw [ih]; grind only

private theorem vplus (x : Nat → F) (p q : Poly) :
    value x (plus p q) = value x p + value x q := vmerge x 256 p q

private theorem vtimesMon (x : Nat → F) (m : Mon) (c : Rat) (p : Poly) :
    value x (timesMon m c p) = ofRat c * monVal x m * value x p := by
  induction p with
  | nil => exact (Semiring.mul_zero _).symm
  | cons hd p ih =>
    obtain ⟨n,d⟩ := hd
    rw [timesMon,vterm,ofRat_mul,mon_product,ih]
    change _ = _ * (ofRat d * monVal x n + value x p)
    grind only

private theorem vtimes (x : Nat → F) (p q : Poly) :
    value x (times p q) = value x p * value x q := by
  induction p with
  | nil => exact (Semiring.zero_mul _).symm
  | cons hd p ih =>
    obtain ⟨m,c⟩ := hd
    rw [times,vplus,vtimesMon,ih]
    exact (Semiring.right_distrib ..).symm

private theorem vscale (x : Nat → F) (c : Rat) (p : Poly) :
    value x (scale c p) = ofRat c * value x p := by
  induction p with
  | nil => exact (Semiring.mul_zero _).symm
  | cons hd p ih =>
    obtain ⟨m,d⟩ := hd
    rw [scale,vterm,ofRat_mul,ih]
    change _ = _ * (ofRat d * monVal x m + value x p)
    grind only

private theorem vminus (x : Nat → F) (p q : Poly) :
    value x (minus p q) = value x p - value x q := by
  rw [minus,vplus,vscale,ofRat_neg,num_one]; grind only

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem vinverse (x : Nat → F) (p : Poly) :
    value x (inverse p) = (value x p)⁻¹ := by
  unfold inverse
  split
  · exact Field.inv_zero.symm
  · rw [vconst,ofRat_inv]
    change _ = (ofRat _ * 1 + 0)⁻¹
    rw [Semiring.mul_one,AddCommMonoid.add_zero]
  · exact vatom ..

private theorem vnorm (x : Nat → F) (e : E) : value x (norm e) = val x e := by
  induction e with
  | var i => exact vatom ..
  | lit n =>
    rw [norm,vconst,← natCast_eq]; exact Semiring.natCast_eq_ofNat _
  | rat c => exact vconst ..
  | add _ _ a b => rw [norm,vplus,a,b]; rfl
  | sub _ _ a b => rw [norm,vminus,a,b]; rfl
  | mul _ _ a b => rw [norm,vtimes,a,b]; rfl
  | div e f a b => rw [norm,vtimes,vinverse,a,b,val,Field.div_eq_mul_inv]
  | inv _ a => rw [norm,vinverse,a]; rfl
  | pos e a => rw [norm,vatom]; exact congrArg Leaf4RawBills.pos a
  | max e f a b => rw [norm,vatom]; change larger (value x (norm e)) (value x (norm f)) = _; rw [a,b]; rfl

private def dotted (z : Nat → Poly) : List (Nat × Int) → Poly
  | [] => []
  | (i,c)::ts => plus (scale c (z i)) (dotted z ts)

private theorem vdotted (x : Nat → F) (z : Nat → Poly) (ts : List (Nat × Int)) :
    value x (dotted z ts) = dotList (fun i => value x (z i)) ts := by
  induction ts with
  | nil => rfl
  | cons hd ts ih =>
    obtain ⟨i,c⟩ := hd
    rw [dotted,vplus,vscale,← intCast_eq,ih,dotList]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem dot_scaled (s : F) (z : Nat → F) (ts : List (Nat × Int)) :
    dotList (fun i => s*z i) ts = s * dotList z ts := by
  induction ts with
  | nil => exact (Semiring.mul_zero _).symm
  | cons hd ts ih => obtain ⟨i,c⟩ := hd; rw [dotList,dotList,ih]; grind only

private def symOp (u prev : Nat → Poly) (k : Nat) : Op → Poly
  | .prim => u k
  | .lin c d ts => scale ((d : Rat)⁻¹) (plus (const ((c : Rat)/100000000)) (dotted prev ts))
  | .mul i j => times (prev i) (prev j)
  | .div i j => times (prev i) (inverse (prev j))
  | .pos i => atom (.pos (key (prev i)))

private theorem opSound (x : Nat → F) (u z : Nat → Poly) (k : Nat) (o : Op) :
    Wire.eval (fun i => 100000000*value x (u i)) (fun i => 100000000*value x (z i)) k o =
      100000000*value x (symOp u z k o) := by
  classical
  have hs : (100000000 : F) ≠ 0 := by grind only
  have castS : (ofRat (100000000 : Rat) : F) = 100000000 := num 100000000
  cases o with
  | prim => rfl
  | lin c d ts =>
    rw [symOp,vscale,ofRat_inv,← intCast_eq,vplus,vconst,ofRat_div,← intCast_eq,castS,vdotted]
    rw [Wire.eval,dot_scaled]
    simp only [Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel hs
    grind only
  | mul i j =>
    rw [Wire.eval,symOp,vtimes,Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel hs
    grind only
  | div i j =>
    rw [Wire.eval,symOp,vtimes,vinverse,Field.div_eq_mul_inv,Field.inv_mul]
    have := Field.mul_inv_cancel hs
    grind only
  | pos i =>
    rw [Wire.eval,symOp,vatom]
    change (if 100000000*value x (z i) ≤ 0 then 0 else _) =
      100000000*Leaf4RawBills.pos (value x (z i))
    unfold Leaf4RawBills.pos
    split <;> split <;> grind only

private def atP (a : Array Poly) (i : Nat) := a[i]?.getD []
private def build (ops : Wire.Tree Op) (u : Nat → Poly) : Nat → Array Poly
  | 0 => #[]
  | k+1 =>
    let a := build ops u k
    a.push (match ops.at? k with | none => [] | some o => symOp u (atP a) k o)

private theorem build_size (ops : Wire.Tree Op) (u : Nat → Poly) (k : Nat) :
    (build ops u k).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [build,Array.size_push,ih]

private theorem build_sound (x : Nat → F) (ops : Wire.Tree Op) (u : Nat → Poly)
    (z : Nat → F) (runs : Wire.Runs ops.at? (fun i => 100000000 * value x (u i)) z)
    (n i : Nat) : (if i < n then z i else 0) = 100000000 * value x (atP (build ops u n) i) := by
  induction n generalizing i with
  | zero => simp [build,atP,value,key,val,Semiring.mul_zero]
  | succ k ih =>
    rw [build,atP,Array.getElem?_push,build_size]
    by_cases atK : i = k
    · subst i
      simp only [Nat.lt_succ_self,ite_true,Option.getD_some]
      have prev : (fun i => if _h : i < k then z i else 0) =
          (fun i => 100000000 * value x (atP (build ops u k) i)) := funext (fun i => ih i)
      rw [runs k,prev]
      cases e : ops.at? k with
      | none => exact (Semiring.mul_zero _).symm
      | some o => exact opSound ..
    · simp only [atK,ite_false]
      simpa only [atP,show (i < k+1) = (i < k) by apply propext; omega] using ih i

private theorem build_full (x : Nat → F) (ops : Wire.Tree Op) (u : Nat → Poly)
    (z : Nat → F) (runs : Wire.Runs ops.at? (fun i => 100000000 * value x (u i)) z) :
    z = fun i => 100000000 * value x (atP (build ops u ops.cap) i) := by
  funext i
  have eq := build_sound x ops u z runs ops.cap i
  by_cases lt : i < ops.cap
  · simpa only [lt,ite_true] using eq
  · have absent : ops.at? i = none := by
      cases h : ops.at? i with
      | none => rfl
      | some o => exact False.elim (lt (Wire.Tree.bounded h))
    rw [runs i,absent]
    simpa only [lt,ite_false] using eq

private abbrev Source := List E × List (Nat × E)
private def args (p : State F) (v : Inputs F) (i : Nat) : F :=
  [p.d,p.s,p.q,p.g,p.x,p.b,p.w,v.ah,v.aj,v.pq,v.low,v.adj,v.u_pr,v.n,v.phi,
   v.lh,v.lj,v.hp,v.jp,v.pn,v.used,v.extra_e,v.R_act,v.O_act,v.xc,v.xu,v.rate][i]?.getD 0

/- The elaborator reads the original lists at symbolic inputs. It only proposes
syntax: the two list identities below must still hold by kernel conversion. -/
open Lean Meta Elab Term in
private partial def quoteScalar (e : Expr) : StateRefT (Std.HashMap Expr Expr) MetaM Expr := do
  if let some v := (← get)[e]? then return v
  let e' := e.consumeMData.headBeta
  let nm := e'.getAppFn.constName?.getD .anonymous
  let aa := e'.getAppArgs
  let leaf := #[``State.d,``State.s,``State.q,``State.g,``State.x,``State.b,``State.w,
    ``Inputs.ah,``Inputs.aj,``Inputs.pq,``Inputs.low,``Inputs.adj,``Inputs.u_pr,``Inputs.n,
    ``Inputs.phi,``Inputs.lh,``Inputs.lj,``Inputs.hp,``Inputs.jp,``Inputs.pn,``Inputs.used,
    ``Inputs.extra_e,``Inputs.R_act,``Inputs.O_act,``Inputs.xc,``Inputs.xu,``Inputs.rate]
  let r ← do
    if let some i := leaf.idxOf? nm then return mkApp (mkConst ``E.var) (mkNatLit i)
    if nm == ``OfNat.ofNat then
      let some i ← getNatValue? aa[1]! | throwError "nonliteral numeral in physical source"
      return mkApp (mkConst ``E.lit) (mkNatLit i)
    if nm == ``Leaf4RawBills.pos then return mkApp (mkConst ``E.pos) (← quoteScalar aa.back!)
    for (f,n) in #[( ``HAdd.hAdd,``E.add),( ``HSub.hSub,``E.sub),( ``HMul.hMul,``E.mul),
        ( ``HDiv.hDiv,``E.div),( ``larger,``E.max)] do
      if nm == f then
        return mkApp2 (mkConst n) (← quoteScalar aa[aa.size-2]!) (← quoteScalar aa.back!)
    if nm == ``ite then
      let d ← whnf aa[2]!
      if d.isAppOf ``Decidable.isTrue then return ← quoteScalar aa[3]!
      if d.isAppOf ``Decidable.isFalse then return ← quoteScalar aa[4]!
    if let some e'' ← unfoldDefinition? e' (ignoreTransparency := true) then
      return ← quoteScalar e''
    if let some e'' ← reduceRecMatcher? e' then return ← quoteScalar e''
    let e'' ← whnfCore e'
    if e' != e'' then return ← quoteScalar e''
    throwError "unsupported physical scalar {e'} (head {nm})"
  modify (·.insert e r)
  return r

open Lean Meta Elab Term in
private partial def listValues (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return []
  unless e.isAppOf ``List.cons do throwError "not a concrete list"
  return e.getAppArgs[1]! :: (← listValues e.getAppArgs[2]!)

open Lean Meta Elab Term in
elab "quotePhysical " h:term:max " / " br:term:max : term => do
  let f ← elabTerm (← `(fun (p : State Rat) (v : Inputs Rat) =>
    (coordinates p v (middle $h) (role $br), emitted p .b1 (middle $h) (role $br) v))) none
  lambdaTelescope (← instantiateMVars f) fun _ pair => do
    let pair := pair.getAppArgs
    let coords ← listValues pair[pair.size-2]!
    let bills ← listValues pair.back!
    let (result,_) ← (do
      let cs ← coords.mapM quoteScalar
      let bs ← bills.mapM fun t => do
        let t ← whnf t
        let a := t.getAppArgs
        let some tag ← getNatValue? a[a.size-2]! | throwError "nonliteral occurrence label"
        mkAppM ``Prod.mk #[mkNatLit tag,← quoteScalar a.back!]
      let left ← mkListLit (mkConst ``E) cs
      let pairTy ← mkAppM ``Prod #[mkConst ``Nat,mkConst ``E]
      mkAppM ``Prod.mk #[left,← mkListLit pairTy bs]).run ({} : Std.HashMap Expr Expr)
    return result

private def high0 : Source := quotePhysical .high / 0
private def high1 : Source := quotePhysical .high / 1
private def high2 : Source := quotePhysical .high / 2
private def high3 : Source := quotePhysical .high / 3
private def high4 : Source := quotePhysical .high / 4
private def high5 : Source := quotePhysical .high / 5
private def low0 : Source := quotePhysical .low / 0
private def low1 : Source := quotePhysical .low / 1
private def low2 : Source := quotePhysical .low / 2
private def low3 : Source := quotePhysical .low / 3
private def low4 : Source := quotePhysical .low / 4
private def low5 : Source := quotePhysical .low / 5

private def source : HalfIdx → BranchIdx → Source
  | .high,0 => high0 | .high,1 => high1 | .high,2 => high2 | .high,3 => high3
  | .high,4 => high4 | .high,5 => high5
  | .low,0 => low0 | .low,1 => low1 | .low,2 => low2 | .low,3 => low3
  | .low,4 => low4 | .low,5 => low5

private def prim (s : Source) (i : Nat) : Poly :=
  norm (s.1[i]?.getD (.lit 0))

private noncomputable def tagged (x : Nat → F) (s : Source) :=
  s.2.map fun t => (t.1,val x t.2)

private def testRow (m : Wire.Matrix) (a : Array Poly) (mask : Nat) (s : Source) (j : Nat) : Bool :=
  if mask.testBit j then
    match m.rows.at? j, s.2[Wire.ordinal mask j]? with
    | none,_ => true
    | some r,some t => minus (const r.rhs) (scale 100000000 (dotted (atP a) r.terms)) ==
        scale 10000000000000000 (norm t.2)
    | _,_ => false
  else true

private def test (m : Wire.Matrix) (mask : Nat) (s : Source) : Bool :=
  let a := build m.ops (prim s) m.ops.cap
  (List.range m.rows.cap).all (testRow m a mask s)

private theorem ofTest (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx)
    (s : Source)
    (coords : s.1.map (val (args p v)) = coordinates p v (middle h) (role br))
    (rows : tagged (args p v) s = emitted p .b1 (middle h) (role br) v)
    (ok : test (selected 0 h br).matrix (Wire.direct h br) s = true) :
    Agreement p v 0 h br := by
  let m := (selected 0 h br).matrix
  let x := args p v
  let a := build m.ops (prim s) m.ops.cap
  have ueq : assignment p v h br = fun i => value x (prim s i) := by
    funext i
    rw [assignment,← coords,List.getElem?_map,prim,vnorm]
    cases s.1[i]? <;> rfl
  have run := runs_of_packed (selected_present 0 h br) (assignment p v h br)
  have gridEq := congrArg (fun u : Nat → F => fun i => 100000000*u i) ueq
  change (fun i => 100000000*assignment p v h br i) =
    (fun i => 100000000*value x (prim s i)) at gridEq
  rw [gridEq] at run
  have z := build_full x m.ops (prim s) _ run
  intro j r hit active
  have hj := List.all_eq_true.mp ok j (List.mem_range.mpr (Wire.Tree.bounded hit))
  simp only [testRow,active,ite_true,hit] at hj
  cases et : s.2[Wire.ordinal (Wire.direct h br) j]? with
  | none => rw [et] at hj; contradiction
  | some t =>
    rw [et] at hj
    have eq := congrArg (value x) (eq_of_beq hj)
    change value x (minus (const r.rhs) (scale 100000000 (dotted (atP a) r.terms))) =
      value x (scale 10000000000000000 (norm t.2)) at eq
    rw [vminus,vconst,← intCast_eq,vscale,vdotted,vscale,vnorm] at eq
    rw [show (ofRat (100000000 : Rat) : F) = 100000000 from num 100000000,
        show (ofRat (10000000000000000 : Rat) : F) = 10000000000000000 from num 10000000000000000] at eq
    refine ⟨(t.1,val x t.2),?_,?_⟩
    · change (emitted p .b1 (middle h) (role br) v)[_]? = _
      rw [← rows,tagged,List.getElem?_map,et]; rfl
    · rw [z,dot_scaled]; exact eq

private theorem allTests (h : HalfIdx) (br : BranchIdx) :
    test (selected 0 h br).matrix (Wire.direct h br) (source h br) = true := by
  match br with
  | 0 | 1 | 2 | 3 | 4 | 5 => cases h <;> decide +kernel

/-- Every signed occurrence agrees for each of the twelve original Band 1 circuits. -/
theorem reference (p : State F) (v : Inputs F) (h : HalfIdx) (br : BranchIdx) :
    Agreement p v 0 h br := by
  apply ofTest p v h br (source h br) _ _ (allTests h br)
  · match br with | 0 | 1 | 2 | 3 | 4 | 5 => cases h <;> rfl
  · match br with | 0 | 1 | 2 | 3 | 4 | 5 => cases h <;> rfl

theorem agreement (p : State F) (v : Inputs F) (b : UpperBand) (h : HalfIdx) (br : BranchIdx) :
    Agreement p v b h br :=
  (agreement_iff_reference p v b h br).2 (reference p v h br)

theorem toNative (p : State F) (v : Inputs F) (b : UpperBand) (h : HalfIdx) (br : BranchIdx)
    (box : PrimitiveBox (nativeRoot b.succ h br) (assignment p v h br))
    (paid : ∀ t ∈ emitted p (physicalBand b) (middle h) (role br) v, 0 ≤ t.2) :
    All9NativeFeasible (F := F) b.succ h br :=
  Leaf4Bands1To8.toNative p v b h br box (agreement p v b h br) paid

/-- No upper-band primitive-box assignment can pay its entire physical occurrence list. -/
theorem excluded (p : State F) (v : Inputs F) (b : UpperBand) (h : HalfIdx) (br : BranchIdx)
    (box : PrimitiveBox (nativeRoot b.succ h br) (assignment p v h br))
    (paid : ∀ t ∈ emitted p (physicalBand b) (middle h) (role br) v, 0 ≤ t.2) : False :=
  Leaf4Bands1To8.excluded p v b h br box (agreement p v b h br) paid

end Erdos1033.Leaf4Bands1To8.Closure
