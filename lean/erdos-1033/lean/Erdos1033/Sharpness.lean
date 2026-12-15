import Erdos1033.Balance
import Erdos1033.Wiring

namespace Erdos1033.Butterfly
open Lean.Grind
abbrev Tag := Fin 5
abbrev Block := Fin 6
abbrev Key := Tag × Nat

def size (p : Parts) : Tag → Nat
  | 0 => p.a | 1 => p.b | 2 => p.c | 3 => p.d | 4 => p.e

def ends : Block → Tag × Tag
  | 0 => (0,1) | 1 => (1,2) | 2 => (0,3) | 3 => (0,4)
  | 4 => (0,2) | 5 => (3,4)

structure Graph where
  p : Parts
  m : Nat
  r : Nat

noncomputable def G (n : Nat) : Graph := ⟨parts n,crossCount n,wingCount (parts n)⟩

def Graph.k (g : Graph) : Block → Nat
  | 0 => g.p.a*g.p.b | 1 => g.p.b*g.p.c | 2 => g.p.a*g.p.d
  | 3 => g.p.a*g.p.e | 4 => g.m | 5 => g.r

def Graph.edge (g : Graph) (b : Block) (t : Nat) : Key × Key :=
  let e := ends b
  ((e.1,Wire.row (size g.p e.1) (g.k b) t),(e.2,t%size g.p e.2))

def Graph.Valid (g : Graph) (x : Key) := x.2 < size g.p x.1
abbrev Graph.Vertex (g : Graph) := {x : Key // g.Valid x}
abbrev Graph.Edge (g : Graph) := (b : Block) × Fin (g.k b)

def offset (p : Parts) : Tag → Nat
  | 0 => 0 | 1 => p.a | 2 => p.a+p.b+p.d+p.e | 3 => p.a+p.b | 4 => p.a+p.b+p.d

def label (p : Parts) (x : Key) := offset p x.1+x.2
def unlabel (p : Parts) (t : Nat) : Key :=
  if t < p.a then (0,t)
  else if t < p.a+p.b then (1,t-p.a)
  else if t < p.a+p.b+p.d then (3,t-(p.a+p.b))
  else if t < p.a+p.b+p.d+p.e then (4,t-(p.a+p.b+p.d))
  else (2,t-(p.a+p.b+p.d+p.e))

/-- This is the original A,B,D,E,C labelling, not just an equality of formal part sizes. -/
theorem vertexLabelling {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) :
    (∀ x, g.Valid x → label g.p x < n ∧ unlabel g.p (label g.p x) = x) ∧
    (∀ t, t < n → g.Valid (unlabel g.p t) ∧ label g.p (unlabel g.p t) = t) := by
  have total := h.sum
  constructor
  · rintro ⟨j,i⟩ hi
    have all : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
    rcases all j with e|e|e|e|e <;> subst j <;>
      simp [Graph.Valid,size] at hi <;>
      simp [label,offset,unlabel] <;> (repeat' split) <;> simp_all <;> omega
  · intro t ht
    unfold unlabel
    (repeat' split) <;> simp [Graph.Valid,size,label,offset] <;> omega

/-- Every unordered edge is identified by its block and its unique cyclic index. -/
def Graph.Adj (g : Graph) (x y : Key) := ∃ b t, t < g.k b ∧
  (g.edge b t = (x,y) ∨ g.edge b t = (y,x))

private theorem sizePos {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) (i : Tag) : 0 < size g.p i := by
  have f : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  obtain ⟨a,b,c,d,e⟩ := h.sizes
  rcases f i with z|z|z|z|z <;> subst i <;> assumption

private theorem safeBlock {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) (b : Block) :
    g.k b ≤ size g.p (ends b).1*size g.p (ends b).2 := by
  have f : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  rcases f b with z|z|z|z|z|z <;> subst b <;> first | exact Nat.le_refl _ | exact Nat.le_of_lt h.cross.2 | exact Nat.le_of_lt h.wing.2

theorem edgeValid {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) (b : Block) {t : Nat}
    (ht : t < g.k b) : g.Valid (g.edge b t).1 ∧ g.Valid (g.edge b t).2 :=
  ⟨(Wire.row_spec (sizePos h _) ht).1,Nat.mod_lt _ (sizePos h _)⟩

private theorem uniqueTags : ∀ i j : Block, ends i = ends j → i=j := by decide +kernel
private theorem orderedTags : ∀ i : Block, (ends i).1 < (ends i).2 := by decide +kernel

theorem edgeUnique {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r)
    {i j : Block} {s t : Nat} (hs : s < g.k i) (ht : t < g.k j)
    (he : g.edge i s = g.edge j t) : i=j ∧ s=t := by
  have tags := congrArg (fun z : Key × Key => (z.1.1,z.2.1)) he
  have ij := uniqueTags i j tags
  subst j
  exact ⟨rfl, Wire.simple (sizePos h _) (safeBlock h i) hs ht
    (congrArg (fun z : Key × Key => z.1.2) he) (congrArg (fun z : Key × Key => z.2.2) he)⟩

theorem unorderedEdgeUnique {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r)
    {i j : Block} {s t : Nat} (hs : s < g.k i) (ht : t < g.k j)
    (same : g.edge i s = g.edge j t ∨ g.edge i s = ((g.edge j t).2,(g.edge j t).1)) :
    i=j ∧ s=t := by
  rcases same with he|he
  · exact edgeUnique h hs ht he
  · have tags := congrArg (fun z : Key × Key => (z.1.1,z.2.1)) he
    change ends i = ((ends j).2,(ends j).1) at tags
    have a := orderedTags i; have b := orderedTags j
    rw [tags] at a
    exact False.elim (Nat.lt_asymm b a)

theorem adjSymm {g : Graph} {x y : Key} : g.Adj x y → g.Adj y x := by
  rintro ⟨b,t,ht,he⟩; exact ⟨b,t,ht,he.symm⟩

theorem noLoops (g : Graph) (x : Key) : ¬g.Adj x x := by
  rintro ⟨b,t,_,he|he⟩ <;>
    have ee := congrArg (fun z : Key × Key => (z.1.1,z.2.1)) he <;>
    change ends b = (x.1,x.1) at ee <;>
    have h := orderedTags b <;> rw [ee] at h <;> exact (Nat.lt_irrefl _ h)

def Graph.edgeCount (g : Graph) : Nat :=
  ([0,1,2,3,4,5] : List Block).foldl (fun s b => s+(List.range (g.k b)).length) 0

theorem exactEdges (n : Nat) (hn : 100 ≤ n) : (G n).edgeCount = n*n/4+1 := by
  have h := (balance n hn).total
  simp only [Graph.edgeCount,List.foldl_cons,List.foldl_nil,List.length_range,Graph.k,G]
  unfold fixed target at h; grind only

/-- These lists enumerate *edges* meeting the vertex in the given block.
    Row tokens are consecutive; column tokens form an arithmetic progression. -/
def Graph.incident (g : Graph) (b : Block) (x : Key) : List Nat :=
  let s := ends b
  let u := size g.p s.1
  let v := size g.p s.2
  if x.1=s.1 then List.range' (Wire.start u (g.k b) x.2) (Wire.rowsize u (g.k b) x.2)
  else if x.1=s.2 then List.range' x.2 (Wire.colsize v (g.k b) x.2) v
  else []

theorem incidentNodup {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) (b : Block) (x : Key) :
    (g.incident b x).Nodup := by
  unfold Graph.incident
  dsimp only
  split
  · exact List.nodup_range'
  · split
    · exact List.nodup_range' _ (sizePos h _)
    · exact List.Pairwise.nil

theorem incidentSpec {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) (b : Block)
    (x : Key) (hx : g.Valid x) (t : Nat) :
    t ∈ g.incident b x ↔ t < g.k b ∧ ((g.edge b t).1 = x ∨ (g.edge b t).2 = x) := by
  obtain ⟨j,i⟩ := x
  let u := size g.p (ends b).1
  let v := size g.p (ends b).2
  have u0 : 0 < u := sizePos h _
  have v0 : 0 < v := sizePos h _
  have distinct := orderedTags b
  have neq : (ends b).1 ≠ (ends b).2 := by intro z; rw [z] at distinct; exact Nat.lt_irrefl _ distinct
  change t ∈ (if j = (ends b).1 then List.range' _ _ else if j = (ends b).2 then List.range' _ _ v else [])
    ↔ t < g.k b ∧ (((ends b).1,Wire.row u (g.k b) t) = (j,i) ∨ ((ends b).2,t%v) = (j,i))
  by_cases jl : j=(ends b).1
  · subst j
    have iff := Wire.rowNumbering (k := g.k b) u0 hx t
    rw [ite_eq_left rfl,List.mem_range']
    simp only [Nat.one_mul,Prod.mk.injEq,true_and,neq.symm,false_and,or_false]; exact iff.symm
  · rw [ite_eq_right jl]
    by_cases jr : j=(ends b).2
    · subst j
      rw [ite_eq_left rfl,List.mem_range']
      simp only [Prod.mk.injEq,neq,false_and,false_or,true_and]
      exact (Wire.colNumbering (k := g.k b) v0 hx t).symm
    · rw [ite_eq_right jr]
      simp [Ne.symm (show j ≠ (ends b).1 from jl),Ne.symm (show j ≠ (ends b).2 from jr)]

def Graph.degree (g : Graph) (x : Key) : Nat :=
  ([0,1,2,3,4,5] : List Block).foldl (fun s b => s+(g.incident b x).length) 0

private theorem fullRow {u : Nat} (hu : 0 < u) (v i : Nat) : Wire.rowsize u (u*v) i = v := by
  have step (i : Nat) : Wire.start u (u*v) i = i*v := by
    unfold Wire.start
    rw [show i*(u*v) = i*v*u by grind only, Nat.mul_div_cancel _ hu]
  rw [Wire.rowsize,step,step,Nat.add_mul,Nat.one_mul]; omega

private theorem fullCol {v : Nat} (hv : 0 < v) (u j : Nat) : Wire.colsize v (u*v) j = u := by
  simp [Wire.colsize,Nat.mul_div_cancel _ hv]

structure Counts (g : Graph) : Prop where
  a (i : Nat) : g.degree (0,i) = g.p.b+g.p.d+g.p.e+Wire.rowsize g.p.a g.m i
  b (i : Nat) : g.degree (1,i) = g.p.a+g.p.c
  c (i : Nat) : g.degree (2,i) = g.p.b+Wire.colsize g.p.c g.m i
  d (i : Nat) : g.degree (3,i) = g.p.a+Wire.rowsize g.p.d g.r i
  e (i : Nat) : g.degree (4,i) = g.p.a+Wire.colsize g.p.e g.r i

theorem degrees {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) : Counts g := by
  obtain ⟨a,b,c,d,e⟩ := h.sizes
  constructor <;> intro i <;>
    simp +decide [Graph.degree,Graph.incident,ends,size,Graph.k,fullRow,fullCol,a,b,c,d,e]

def support (a b : Tag) := ∃ i : Block, ends i = (a,b) ∨ ends i = (b,a)

private theorem supported {g : Graph} {x y : Key} (h : g.Adj x y) : support x.1 y.1 := by
  obtain ⟨b,t,_,he|he⟩ := h
  · exact ⟨b,Or.inl (congrArg (fun z : Key × Key => (z.1.1,z.2.1)) he)⟩
  · exact ⟨b,Or.inr (congrArg (fun z : Key × Key => (z.1.1,z.2.1)) he)⟩

def Shape (p q r a b c : Tag) : Prop :=
  (p=a ∧ q=b ∧ r=c) ∨ (p=a ∧ q=c ∧ r=b) ∨ (p=b ∧ q=a ∧ r=c) ∨
  (p=b ∧ q=c ∧ r=a) ∨ (p=c ∧ q=a ∧ r=b) ∨ (p=c ∧ q=b ∧ r=a)

private instance (a b : Tag) : Decidable (support a b) := by unfold support; infer_instance
private instance (p q r a b c : Tag) : Decidable (Shape p q r a b c) := by unfold Shape; infer_instance

private theorem tagTriangles : ∀ p q r : Tag, support p q → support q r → support r p →
    Shape p q r 0 1 2 ∨ Shape p q r 0 3 4 := by
  decide +kernel

def Graph.Triangle (g : Graph) (x y z : Key) := g.Adj x y ∧ g.Adj y z ∧ g.Adj z x

theorem triangleTypes {g : Graph} {x y z : Key} (t : g.Triangle x y z) :
    Shape x.1 y.1 z.1 0 1 2 ∨ Shape x.1 y.1 z.1 0 3 4 :=
  tagTriangles _ _ _ (supported t.1) (supported t.2.1) (supported t.2.2)

private theorem fullAdj {g : Graph} (b : Block) {i j : Nat}
    (hk : g.k b = size g.p (ends b).1*size g.p (ends b).2)
    (hi : i < size g.p (ends b).1) (hj : j < size g.p (ends b).2) :
    g.Adj ((ends b).1,i) ((ends b).2,j) := by
  let u := size g.p (ends b).1
  let v := size g.p (ends b).2
  change i < u at hi
  change j < v at hj
  change g.k b = u*v at hk
  have up : 0 < u := by omega
  have vp : 0 < v := by omega
  have endrow := Nat.mul_le_mul_right v (show i+1 ≤ u by omega)
  rw [Nat.add_mul,Nat.one_mul] at endrow
  let t := i*v+j
  have ht : t < g.k b := by rw [hk]; dsimp [t]; omega
  have step (i : Nat) : Wire.start u (g.k b) i = i*v := by
    rw [Wire.start,hk,show i*(u*v) = i*v*u by grind only,Nat.mul_div_cancel _ up]
  have ri : Wire.row u (g.k b) t = i := by
    apply (Wire.row_iff up (by omega)).mpr
    rw [step,step,Nat.add_mul,Nat.one_mul]; dsimp [t]; omega
  have cj : t%v = j := by simp [t,Nat.add_mod,Nat.mod_eq_of_lt hj]
  refine ⟨b,t,ht,Or.inl ?_⟩
  change (((ends b).1,Wire.row u (g.k b) t),((ends b).2,t%v)) = _
  rw [ri,cj]

theorem bothTriangleTypes {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) :
    (∃ i j k, g.Triangle (0,i) (1,j) (2,k)) ∧ (∃ i j k, g.Triangle (0,i) (3,j) (4,k)) := by
  constructor
  · let i := Wire.row g.p.a g.m 0
    let k := 0%g.p.c
    have ht : 0 < g.k 4 := h.cross.1
    have hv := edgeValid h 4 ht
    have ac : g.Adj (0,i) (2,k) := ⟨4,0,ht,Or.inl rfl⟩
    exact ⟨i,0,k,fullAdj 0 rfl hv.1 h.sizes.2.1,fullAdj 1 rfl h.sizes.2.1 hv.2,adjSymm ac⟩
  · let j := Wire.row g.p.d g.r 0
    let k := 0%g.p.e
    have ht : 0 < g.k 5 := h.wing.1
    have hv := edgeValid h 5 ht
    have de : g.Adj (3,j) (4,k) := ⟨5,0,ht,Or.inl rfl⟩
    exact ⟨0,j,k,fullAdj 2 rfl h.sizes.1 hv.1,de,adjSymm (fullAdj 3 rfl h.sizes.1 hv.2)⟩

private theorem castRow {u : Nat} (hu : 0 < u) (k i : Nat) :
    (Wire.rowsize u k i : Rat)*u < k+u := by
  simpa only [Rat.natCast_mul,Rat.natCast_add] using Rat.natCast_lt_natCast.mpr (Wire.rowBound (k := k) hu i)

private theorem castCol {v : Nat} (hv : 0 < v) (k j : Nat) :
    (Wire.colsize v k j : Rat)*v < k+v := by
  simpa only [Rat.natCast_mul,Rat.natCast_add] using Rat.natCast_lt_natCast.mpr (Wire.colBound (k := k) (j := j) hv)

private theorem abcScores {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) (i j k : Nat) :
    (g.degree (0,i) : Rat)+g.degree (1,j)+g.degree (2,k) < yHi*n+5 := by
  have de := degrees h
  have ap := Rat.natCast_pos.mpr h.sizes.1
  have cp := Rat.natCast_pos.mpr h.sizes.2.2.1
  have hr := OrderedRing.mul_lt_mul_of_pos_right (castRow h.sizes.1 g.m i) cp
  have hc := OrderedRing.mul_lt_mul_of_pos_right (castCol h.sizes.2.2.1 g.m k) ap
  have hs : (g.p.a : Rat)+g.p.b+g.p.c+g.p.d+g.p.e = n := by
    simpa only [Rat.natCast_add] using congrArg (fun t : Nat => (t : Rat)) h.sum
  have b := h.abc
  rw [de.a,de.b,de.c]
  simp only [Rat.natCast_add]
  have hh : (Wire.rowsize g.p.a g.m i : Rat)+(Wire.colsize g.p.c g.m k : Rat) <
      yHi*n-n-g.p.b+5 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (OrderedRing.mul_pos ap cp)).mp
    grind +distrib only
  grind only

private theorem adeScores {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) (i j k : Nat) :
    (g.degree (0,i) : Rat)+g.degree (3,j)+g.degree (4,k) < yHi*n+5 := by
  have de := degrees h
  have ap := Rat.natCast_pos.mpr h.sizes.1
  have dp := Rat.natCast_pos.mpr h.sizes.2.2.2.1
  have ep := Rat.natCast_pos.mpr h.sizes.2.2.2.2
  have hr := castRow h.sizes.1 g.m i
  have hd := castRow h.sizes.2.2.2.1 g.r j
  have he := castCol h.sizes.2.2.2.2 g.r k
  obtain ⟨q,rwgt,mmax⟩ := h.ade
  have hs : (g.p.a : Rat)+g.p.b+g.p.c+g.p.d+g.p.e = n := by
    simpa only [Rat.natCast_add] using congrArg (fun t : Nat => (t : Rat)) h.sum
  have dd : (Wire.rowsize g.p.d g.r j : Rat) < q*g.p.e+1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right dp).mp; grind +distrib only
  have ee : (Wire.colsize g.p.e g.r k : Rat) < q*g.p.d+1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right ep).mp; grind +distrib only
  have aa : (Wire.rowsize g.p.a g.m i : Rat) < yHi*n-n-g.p.a+g.p.c+3-q*(g.p.d+g.p.e) := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right ap).mp; grind +distrib only
  rw [de.a,de.d,de.e]
  simp only [Rat.natCast_add]; grind +distrib only

private theorem permScore (g : Graph) {p q r a b c : Tag} (h : Shape p q r a b c) (i j k : Nat)
    (y : Rat) (h0 : ∀ s t u, (g.degree (a,s) : Rat)+g.degree (b,t)+g.degree (c,u) < y) :
    (g.degree (p,i) : Rat)+g.degree (q,j)+g.degree (r,k) < y := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact h0 i j k
  · have := h0 i k j; grind only
  · have := h0 j i k; grind only
  · have := h0 k i j; grind only
  · have := h0 j k i; grind only
  · have := h0 k j i; grind only

/-- Integer version, with the upper endpoint less than `10⁻¹⁰` above the root.
    Degrees are lengths of disjoint lists of actual incident edges, not weights. -/
theorem sharpness (n : Nat) (hn : 100 ≤ n) (x y z : (G n).Vertex)
    (tri : (G n).Triangle x.val y.val z.val) :
    1000000000000*((G n).degree x.val+(G n).degree y.val+(G n).degree z.val)
      < 1463877226962*n+5000000000000 := by
  let g := G n
  have h : Balance n g.p g.m g.r := balance n hn
  have bound : (g.degree x.val : Rat)+g.degree y.val+g.degree z.val < yHi*n+5 := by
    obtain u|v := triangleTypes tri
    · exact permScore g u _ _ _ _ (abcScores h)
    · exact permScore g v _ _ _ _ (adeScores h)
  apply Rat.natCast_lt_natCast.mp
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
  change 1000000000000*((g.degree x.val : Rat)+g.degree y.val+g.degree z.val) <
    1463877226962*n+5000000000000
  unfold yHi at bound; grind only

theorem finiteSharpness (n : Nat) (hn : 100 ≤ n) :
    let g := G n
    g.p.a+g.p.b+g.p.c+g.p.d+g.p.e = n ∧
    (0 < g.p.a ∧ 0 < g.p.b ∧ 0 < g.p.c ∧ 0 < g.p.d ∧ 0 < g.p.e) ∧
    g.edgeCount = n*n/4+1 ∧ ∀ x y z : g.Vertex, g.Triangle x.val y.val z.val →
      (Shape x.val.1 y.val.1 z.val.1 0 1 2 ∨ Shape x.val.1 y.val.1 z.val.1 0 3 4) ∧
      1000000000000*(g.degree x.val+g.degree y.val+g.degree z.val) < 1463877226962*n+5000000000000 :=
  ⟨(balance n hn).sum,(balance n hn).sizes,exactEdges n hn,fun x y z t =>
    ⟨triangleTypes t,sharpness n hn x y z t⟩⟩

end Erdos1033.Butterfly
