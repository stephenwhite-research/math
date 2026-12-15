import Erdos1033.Leaf4MarkedDataToBranchRows
import Leaf4MarkedDataToLPRows
import Leaf4RawBillsAndSeams
import MainStripBandAssembler
import Erdos1033.EndToEndBridgeV3

/-! Remaining central-strip rows. All sums below are in physical units.
The specified integrals are not expectations normalized on a nonempty role. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section

namespace Erdos1033.MarkedBranch.Remaining
open Lean.Grind Leaf4RawBills MarkedToLP
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]
variable {X I : Type} {p : State F} {o : Observables X F} {mark : I → Mark X}
  {μ : TestIntegral X F} {ν : TestIntegral I F} {n φ pq pn paid low : F}

private theorem nn {a b : F} (ha : 0≤a) (hb : 0≤b) : 0≤a*b := OrderedRing.mul_nonneg ha hb
private theorem mulL {a b k : F} (h : a ≤ b) (s : 0 ≤ k) : k*a ≤ k*b :=
  OrderedRing.mul_le_mul_of_nonneg_left h s
private theorem cancel (a : F) {b : F} (hb : 0 < b) : a/b*b=a := by
  rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel (show b ≠ 0 by grind only),
    Semiring.mul_one]
private theorem square (x : F) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have := OrderedRing.mul_nonneg (show 0≤ -x by grind only) (show 0≤ -x by grind only)
    grind only

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem renameT {Y : Type} {τ : TestIntegral Y F} {f g : Y → F} {u v : F}
    (h : τ.has f u) (eq : ∀ i, f i=g i) (uv : u=v) : τ.has g v := (funext eq) ▸ uv ▸ h

private theorem prices (v : VertexLaws p o) (i : X) :
    0≤o.r p i ∧ 0≤o.G p i ∧ p.A*o.r p i+p.q*o.G p i=p.T ∧
      o.price i*o.r p i≤p.q-o.price i ∧ o.price i*o.G p i=pos (o.price i-p.A) :=
  priceIdentities v.interior.signs.1 (by dsimp [State.A]; grind only)
    (by have := v.interior.half; dsimp [State.A]; grind only) (v.price i).1 (v.price i).2

private theorem cheapId (v : VertexLaws p o) {i : X} (h : o.price i≤p.A) :
    p.A*o.r p i=p.T := by
  have e : o.G p i=0 := by simp [Observables.G,excess,h]
  have := (prices v i).2.2.1; grind only

private theorem rateSplit (v : VertexLaws p o) (i : X) :
    p.A*(p.q-o.price i-o.price i*o.r p i)=p.q*pos (p.A-o.price i) := by
  by_cases h : o.price i≤p.A
  · have e := congrArg (o.price i * ·) (cheapId v h)
    simp only [pos,show 0≤p.A-o.price i by grind only,ite_true]
    dsimp [State.T,State.A] at *; grind only
  · have posP : 0<o.price i := by have := v.interior.signs.1; grind only
    have := cancel p.q posP
    simp only [Observables.r,rate,h,ite_false,pos,show ¬0≤p.A-o.price i by grind only]
    grind only

private theorem deficit (g : GraphonTests p o mark μ ν n φ pq pn paid) :
    μ.has (fun i => pos (p.A-o.price i)) p.Γ := by
  apply renameT (μ.minus (μ.times p.A g.bottom) g.paidBottom)
  · intro i
    by_cases h : o.price i<p.A
    · rw [(g.filling i).1 h]; unfold pos; split <;> grind only
    by_cases h' : p.A<o.price i
    · rw [(g.filling i).2 h']; unfold pos; split <;> grind only
    rw [show o.price i=p.A by grind only]; unfold pos; split <;> grind only
  · dsimp [State.A,State.Γ]; grind only

private theorem excessPaid (g : GraphonTests p o mark μ ν n φ pq pn paid) :
    μ.has (fun i => o.price i*o.G p i) p.Eall := by
  apply renameT (μ.minus (μ.plus (deficit g) g.price) (μ.times p.A g.one))
  · intro i; rw [(prices g.vertex i).2.2.2.2]; unfold pos; split <;> split <;> grind only
  · dsimp [State.Eall]; grind only

private def exterior (p : State F) (o : Observables X F) (z : Mark X) :=
  z.total (o.G p)-(p.T/p.q)*z.kind.b

private theorem exteriorTest (g : GraphonTests p o mark μ ν n φ pq pn paid) :
    ν.has (fun i => exterior p o (mark i)) p.E :=
  renameT (ν.minus (g.excessMarginal _ (excessPaid g)) (ν.times (p.T/p.q) g.mixed))
    (fun _ => rfl) (by dsimp [State.Eall,State.E]; simp only [Field.div_eq_mul_inv]; grind only)

private def raw (p : State F) (o : Observables X F) (i : X) := p.D-o.deg i
omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem rawTotal (g : GraphonTests p o mark μ ν n φ pq pn paid) :
    μ.has (fun i => (p.q-o.price i)*raw p o i) p.V₀ :=
  renameT (μ.minus (μ.times p.D (μ.minus (μ.times p.q g.one) g.price))
    (μ.minus (μ.times p.q g.degree) g.paidDegree)) (fun _ => by dsimp [raw]; grind only)
    (by dsimp [State.V₀,State.D,State.N,State.β]; grind only)

/-- Ordinary test existence, the measured low cheap density, and the degree
and price of the mixed bridge. These do not assert any deficit inequality. -/
def RawSection (p : State F) (o : Observables X F) (mark : I → Mark X)
    (μ : TestIntegral X F) (low : F) : Prop :=
  μ.has (lowDensity p o) low ∧ Measured μ (fun i => o.price i*(raw p o i*o.r p i)) ∧
    ∀ i, (mark i).kind=.mixed → o.deg (mark i).j=p.t ∧ o.price (mark i).j≤p.A

private theorem rawFund (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (s : RawSection p o mark μ low) :
    ∃ v, ν.has (fun i => (mark i).total (fun k => raw p o k*o.r p k)) v ∧
      p.A*v+p.q*p.k*low ≤ p.A*p.V₀ := by
  obtain ⟨hl,⟨v,hv⟩,_⟩ := s
  refine ⟨v,marg _ _ hv,μ.mono (μ.plus (μ.times p.A hv) (μ.times (p.q*p.k) hl))
    (μ.times p.A (rawTotal g)) ?_⟩
  intro i
  have eq := congrArg (raw p o i * ·) (rateSplit g.vertex i)
  have qp := g.vertex.interior.signs.2.1
  have ch : 0≤p.q*pos (p.A-o.price i) :=
    nn (Std.le_of_lt qp) (by unfold pos; split <;> grind only)
  unfold lowDensity
  split
  · next le => have := mulL (show p.k≤raw p o i by dsimp [State.k,raw]; grind only) ch; grind only
  · have := nn ch (show 0≤raw p o i by have := (g.vertex.degree i).2; dsimp [raw]; grind only)
    grind only

private theorem reducedFund (g : GraphonTests p o mark μ ν n φ pq pn paid) : paid≤p.V := by
  have v : μ.has (fun i => (p.q-o.price i)*o.v p i) p.V :=
    renameT (μ.minus (rawTotal g) (μ.times p.k (μ.minus (μ.times p.q g.top) g.paidTop)))
      (fun i => by dsimp [raw,Observables.v]; grind only)
      (by dsimp [State.V,State.Z,State.A]; grind only)
  exact μ.mono g.reducedPrice v (fun i => by
    have := mulL (prices g.vertex i).2.2.2.1 (reducedRange g.vertex i).1; grind only)

private def bill (b Q w n φ pq pn cb cq cw cn cf cp cs : F) : F :=
  cb*b+cq*Q+cw*w+cn*n+cf*φ+cp*pq+cs*pn
private def atMark (o : Observables X F) (z : Mark X) (cb cq cw cn cf cp cs : F) :=
  bill z.kind.b z.kind.Q z.kind.w z.kind.n z.kind.φ
    (z.kind.Q*z.Δ o.deg) (z.kind.n*z.Δ o.deg) cb cq cw cn cf cp cs

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem billTest (g : GraphonTests p o mark μ ν n φ pq pn paid) (cb cq cw cn cf cp cs : F) :
    ν.has (fun i => atMark o (mark i) cb cq cw cn cf cp cs)
      (bill p.b p.Q p.w n φ pq pn cb cq cw cn cf cp cs) :=
  ν.plus (ν.plus (ν.plus (ν.plus (ν.plus (ν.plus (ν.times cb g.mixed) (ν.times cq g.wing))
    (ν.times cw g.neither)) (ν.times cn g.center)) (ν.times cf g.flat))
    (ν.times cp g.wingSpread)) (ν.times cs g.centerSpread)

private def offer (p : State F) (o : Observables X F) (u : X → F) (θ : F) (z : Mark X) :=
  p.A*z.total (fun i => u i*o.r p i)+(p.q*θ)*exterior p o z

private theorem book (g : GraphonTests p o mark μ ν n φ pq pn paid)
    {u : X → F} {v θ k cb cq cw cn cf cp cs a x : F} {extra : I → F}
    (hv : ν.has (fun i => (mark i).total (fun j => u j*o.r p j)) v)
    (he : ν.has extra x)
    (localBound : ∀ i, atMark o (mark i) cb cq cw cn cf cp cs + a*extra i ≤
      k*offer p o u θ (mark i)) :
    bill p.b p.Q p.w n φ pq pn cb cq cw cn cf cp cs+a*x ≤ k*(p.A*v+(p.q*θ)*p.E) :=
  ν.mono (ν.plus (billTest g ..) (ν.times a he))
    (ν.times k (ν.plus (ν.times p.A hv) (ν.times (p.q*θ) (exteriorTest g)))) localBound

private def unitPay (p : State F) (o : Observables X F) (u : X → F) (θ : F) (i : X) :=
  p.A*u i*o.r p i+p.q*θ*o.G p i

private theorem localOffer (v : VertexLaws p o) {z : Mark X} (s : MarkLaws p o z)
    {u : X → F} (un : ∀ i, 0≤u i) {θ : F} (θn : 0≤θ) :
    (z.kind=.mixed → p.A*u z.j*o.r p z.j≤offer p o u θ z) ∧
    (z.kind=.wing → unitPay p o u θ z.j+unitPay p o u θ z.l≤offer p o u θ z) ∧
    (z.kind.b=(0:F) → offer p o u θ z=z.total (unitPay p o u θ)) := by
  have sg := v.interior.signs
  have rp (i : X) := nn (nn (Std.le_of_lt sg.1) (un i)) (prices v i).1
  have gp (i : X) := nn (nn (Std.le_of_lt sg.2.1) θn) (prices v i).2.1
  have := rp z.i; have := rp z.l; have := gp z.i; have := gp z.j
  refine ⟨?_,?_,?_⟩
  · intro h; have sup := s.support; rw [h] at sup
    have bot : o.G p z.l=p.T/p.q := by
      dsimp [Observables.G]; rw [sup.2.2]; exact priceAtBottom sg.1 (by dsimp [State.A]; grind only)
        (by have := v.interior.half; dsimp [State.A]; grind only)
    simp only [offer,exterior,Mark.total,h,Kind.b,bot]; grind only
  · intro h; simp only [unitPay,offer,exterior,Mark.total,h,Kind.b]; grind only
  · intro h; simp only [unitPay,offer,exterior,Mark.total,h]; grind only

private theorem clipSlot (v : VertexLaws p o) (u : X → F) (θ r : F) (i : X)
    (rn : r≤o.r p i) :
    (p.T-p.A*r)*clip (u i) θ+p.A*r*u i ≤ unitPay p o u θ i := by
  have f := prices v i
  have cr := congrArg (clip (u i) θ * ·) f.2.2.1
  have h₁ := mulL (show clip (u i) θ≤u i by unfold clip; split <;> grind only)
    (nn (Std.le_of_lt v.interior.signs.1) (show 0≤o.r p i-r by grind only))
  have h₂ := mulL (show clip (u i) θ≤θ by unfold clip; split <;> grind only)
    (nn (Std.le_of_lt v.interior.signs.2.1) f.2.1)
  dsimp [unitPay]; grind only

/-- An observed least-rate column lives only on centered and nonflat uncentered
marks. The function can be zero there too, giving the baseline bills. -/
def LeastSection (p : State F) (o : Observables X F) (mark : I → Mark X)
    (ν : TestIntegral I F) (r : I → F) (xc xu : F) : Prop :=
  (∀ i, let z := mark i; 0≤r i ∧ r i≤o.r p z.i ∧ r i≤o.r p z.j ∧ r i≤o.r p z.l) ∧
  ν.has (fun i => (mark i).kind.n*r i) xc ∧
  ν.has (fun i => ((mark i).kind.w-(mark i).kind.n-(mark i).kind.φ)*r i) xu

private def activeRate (z : Mark X) (r : F) := (z.kind.w-z.kind.φ)*r
omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem activeTest {r : I → F} {xc xu : F} (h : LeastSection p o mark ν r xc xu) :
    ν.has (fun i => activeRate (mark i) (r i)) (xc+xu) :=
  renameT (ν.plus h.2.1 h.2.2) (fun i => by dsimp [activeRate]; grind only) rfl

private theorem zeroLeast (g : GraphonTests p o mark μ ν n φ pq pn paid) :
    LeastSection p o mark ν (fun _ => 0) 0 0 :=
  ⟨fun i => ⟨Std.le_refl _,(prices g.vertex _).1,(prices g.vertex _).1,(prices g.vertex _).1⟩,
   renameT g.zero (fun _ => by grind only) rfl,renameT g.zero (fun _ => by grind only) rfl⟩

def leastRate (p : State F) (o : Observables X F) (z : Mark X) :=
  clip (o.r p z.i) (clip (o.r p z.j) (o.r p z.l))

def LeastTests (p : State F) (o : Observables X F) (mark : I → Mark X) (ν : TestIntegral I F)
    (xc xu : F) : Prop :=
  ν.has (fun i => (mark i).kind.n*leastRate p o (mark i)) xc ∧
  ν.has (fun i => ((mark i).kind.w-(mark i).kind.n-(mark i).kind.φ)*leastRate p o (mark i)) xu

private theorem actualLeast (v : VertexLaws p o) {xc xu : F} (h : LeastTests p o mark ν xc xu) :
    LeastSection p o mark ν (fun i => leastRate p o (mark i)) xc xu := by
  refine ⟨?_,h⟩; intro i
  have f {a b : F} (ha : 0≤a) (hb : 0≤b) : 0≤clip a b ∧ clip a b≤a ∧ clip a b≤b := by
    unfold clip; split <;> grind only
  have pair := f (prices v (mark i).j).1 (prices v (mark i).l).1
  have := f (prices v (mark i).i).1 pair.1
  dsimp only [leastRate]; grind only

private theorem tripleClip (v : VertexLaws p o) (u : X → F) (z : Mark X) (θ r a total : F)
    (rr : 0≤r ∧ r≤o.r p z.i ∧ r≤o.r p z.j ∧ r≤o.r p z.l)
    (hc : a≤z.total (fun j => clip (u j) θ)) (hs : total≤z.total u) :
    p.T*a+p.A*(total-a)*r≤z.total (unitPay p o u θ) := by
  have f := prices v z.i
  have := mulL rr.2.1 (Std.le_of_lt v.interior.signs.1)
  have := nn (Std.le_of_lt v.interior.signs.2.1) f.2.1
  have := mulL hc (show 0≤p.T-p.A*r by grind only)
  have := mulL hs (nn (Std.le_of_lt v.interior.signs.1) rr.1)
  have := clipSlot v u θ r z.i rr.2.1
  have := clipSlot v u θ r z.j rr.2.2.1
  have := clipSlot v u θ r z.l rr.2.2.2
  dsimp only [Mark.total] at *; grind only

private theorem rawGeometry (v : VertexLaws p o) {z : Mark X} (s : MarkLaws p o z) :
    z.total (raw p o)=p.M+p.k ∧ (∀ i, 0≤raw p o i ∧ raw p o i≤p.M) := by
  have := s.tight; have := p.identities.1
  refine ⟨by dsimp [Mark.total,raw,State.M,State.k] at *; grind only,?_⟩
  intro i; have := v.degree i; dsimp [raw,State.M]; grind only

private theorem clipTripleHalf {x y z M k : F} (hx : 0≤x ∧ x≤M) (hy : 0≤y ∧ y≤M)
    (hz : 0≤z ∧ z≤M) (sum : x+y+z=M+k) (hk : k≤M) :
    (M+3*k)/2≤clip x ((M+k)/2)+clip y ((M+k)/2)+clip z ((M+k)/2) := by
  unfold clip; split <;> split <;> split <;> grind only

private theorem rawHalf (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (s : RawSection p o mark μ low)
    {r : I → F} {xc xu : F} (least : LeastSection p o mark ν r xc xu) :
    2*p.T*p.k*p.b+2*p.T*(p.M+p.k)*p.Q+p.T*(p.M+3*p.k)*p.w+
      p.T*p.F*φ-p.T*pq+p.A*p.F*(xc+xu) ≤
      2*p.A*p.V₀+p.q*(p.M+p.k)*p.E-2*p.q*p.k*low := by
  obtain ⟨pay,meas,budget⟩ := rawFund g marg s
  let θ := (p.M+p.k)/2
  have sg := g.vertex.interior.signs
  have fk := p.identities.2.1
  have tn : 0≤θ := by dsimp [θ]; grind only
  have h := book g (θ := θ) (k := 2) (cb := 2*p.T*p.k) (cq := 2*p.T*(p.M+p.k))
    (cw := p.T*(p.M+3*p.k)) (cn := 0) (cf := p.T*p.F) (cp := -p.T) (cs := 0)
    (a := p.A*p.F) meas (activeTest least) (fun i => by
      let z := mark i
      have geom := rawGeometry g.vertex (g.marks i)
      have off := localOffer g.vertex (g.marks i) (u := raw p o) (fun j => (geom.2 j).1) tn
      have supp := (g.marks i).support
      have rr := least.1 i
      cases e : (mark i).kind with
      | mixed =>
        have h := off.1 e
        obtain ⟨d,c⟩ := s.2.2 i e
        have q := congrArg (p.k * ·) (cheapId g.vertex c)
        have u : raw p o (mark i).j=p.k := by rw [raw,d]; rfl
        rw [u] at h
        simp only [atMark,bill,activeRate,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | wing =>
        rw [e] at supp
        have h := off.2.1 e
        have h₂ := clipSlot g.vertex (raw p o) θ 0 (mark i).j (prices g.vertex _).1
        have h₃ := clipSlot g.vertex (raw p o) θ 0 (mark i).l (prices g.vertex _).1
        have chord : 2*(p.M+p.k)-(mark i).Δ o.deg ≤
            2*(clip (raw p o (mark i).j) θ+clip (raw p o (mark i).l) θ) := by
          dsimp [raw,θ,State.M,State.k,Mark.Δ]; unfold clip; split <;> split <;> grind only
        have := mulL chord sg.2.2.1
        simp only [atMark,bill,activeRate,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | flat =>
        rw [e] at supp
        have clipped {j : X} (hd : p.t≤o.deg j) : clip (raw p o j) θ=raw p o j := by
          unfold clip; apply ite_eq_left; dsimp [raw,θ,State.M,State.k]; have := g.vertex.interior.mt; grind only
        have full := tripleClip g.vertex (raw p o) (mark i) θ 0 (p.M+p.k) (p.M+p.k)
          ⟨Std.le_refl _,(prices g.vertex _).1,(prices g.vertex _).1,(prices g.vertex _).1⟩
          (by dsimp only [Mark.total]; rw [clipped supp.1.1,clipped supp.1.2.1,clipped supp.1.2.2]
              exact Std.le_of_eq geom.1.symm) (Std.le_of_eq geom.1.symm)
        have eq := off.2.2 (by rw [e]; rfl)
        have := congrArg (p.T * ·) fk
        simp only [atMark,bill,activeRate,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | center | ordinary =>
        have half := clipTripleHalf (geom.2 (mark i).i) (geom.2 (mark i).j) (geom.2 (mark i).l)
          geom.1 (show p.k≤p.M by grind only)
        have full := tripleClip g.vertex (raw p o) (mark i) θ (r i) ((p.M+3*p.k)/2)
          (p.M+p.k) rr half (Std.le_of_eq geom.1.symm)
        have eq := off.2.2 (by rw [e]; rfl)
        have := congrArg (fun t => p.A*r i*t) fk
        simp only [atMark,bill,activeRate,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only)
  dsimp [bill,θ] at h; grind only

theorem row173 (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (s : RawSection p o mark μ low)
    {xc xu : F} (least : LeastTests p o mark ν xc xu) :
    0 ≤ Formula.r173 p.A p.V₀ p.q p.M p.k p.E low p.T p.b p.Q pq p.w p.F φ xc xu := by
  have := rawHalf g marg s (actualLeast g.vertex least); dsimp [Formula.r173]; grind only

theorem row134 (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (s : RawSection p o mark μ low) :
    0 ≤ Formula.r134 p.A p.V₀ p.q p.M p.k p.E low p.T p.b p.Q pq p.w p.F φ := by
  have := rawHalf g marg s (zeroLeast g); dsimp [Formula.r134]; grind only

theorem row056 (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (s : RawSection p o mark μ low) :
    0 ≤ Formula.r056 p.A p.V₀ p.q p.M p.k p.E low p.T p.b p.Q pq p.w := by
  have := rawHalf g marg s (zeroLeast g)
  have sg := g.vertex.interior.signs
  have := nn (nn sg.2.2.1 (Std.le_of_lt sg.2.2.2.1)) (markedAuxiliaryBounds g).2.1
  dsimp [Formula.r056]; grind only

theorem row055 (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (s : RawSection p o mark μ low) :
    0 ≤ Formula.r055 p.A p.V₀ p.q p.M p.E p.k low p.T p.b p.Q p.w := by
  obtain ⟨v,hv,bud⟩ := rawFund g marg s
  have sg := g.vertex.interior.signs
  have pt (j : X) : p.T*raw p o j ≤ unitPay p o (raw p o) p.M j := by
    have := clipSlot g.vertex (raw p o) p.M 0 j (prices g.vertex j).1
    have le : raw p o j≤p.M := by have := (g.vertex.degree j).1; dsimp [raw,State.M]; grind only
    rw [show clip (raw p o j) p.M=raw p o j by exact ite_eq_left le] at this
    grind only
  have h := book g (θ := p.M) (k := 1) (cb := p.T*p.k) (cq := p.T*(p.M+p.k))
    (cw := p.T*(p.M+p.k)) (cn := 0) (cf := 0) (cp := 0) (cs := 0) (a := 0) hv g.zero (fun i => by
      have geom := rawGeometry g.vertex (g.marks i)
      have off := localOffer g.vertex (g.marks i) (fun j => (geom.2 j).1) (Std.le_of_lt sg.2.2.2.2.2)
      have sup := (g.marks i).support
      have j := pt (mark i).j; have l := pt (mark i).l
      cases e : (mark i).kind with
      | mixed =>
        have h := off.1 e
        obtain ⟨d,c⟩ := s.2.2 i e
        have := congrArg (p.k * ·) (cheapId g.vertex c)
        rw [show raw p o (mark i).j=p.k by rw [raw,d]; rfl] at h
        simp only [atMark,bill,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | wing =>
        rw [e] at sup
        have sum : raw p o (mark i).j+raw p o (mark i).l=p.M+p.k := by
          dsimp [raw,State.M,State.k]; grind only
        have := congrArg (p.T * ·) sum; have := off.2.1 e
        simp only [atMark,bill,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | center | ordinary | flat =>
        have eq := off.2.2 (by rw [e]; rfl); have := pt (mark i).i
        have sum := congrArg (p.T * ·) geom.1
        dsimp only [Mark.total] at eq sum
        simp only [atMark,bill,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only)
  dsimp [bill] at h; dsimp [Formula.r055]; grind only

/-- Only the larger raw deficit of a centered pair can cross the half-window.
The branch with a clipped wing leaves the nonnegative product `2*k*u`. -/
private theorem centerChord {u l k M f : F} (un : 0≤u) (ul : u≤l) (kn : 0≤k)
    (fn : 0≤f) (sum : M=u+l) (fk : f=M-k) :
    2*M*(M+k)-f*(l-u) ≤ 2*M*(clip k ((M+k)/2)+clip u ((M+k)/2)+clip l ((M+k)/2)) := by
  have h := nn fn (show 0≤l-u by grind only)
  have j := nn kn un
  subst f; subst M
  unfold clip; split <;> split <;> split <;> grind only

theorem row135 (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (s : RawSection p o mark μ low) :
    0 ≤ Formula.r135 p.M p.A p.V₀ p.q p.k p.E low p.T p.b p.Q n φ pq
      (p.w-n-φ) p.F pn := by
  obtain ⟨v,hv,bud⟩ := rawFund g marg s
  let θ := (p.M+p.k)/2
  have sg := g.vertex.interior.signs
  have fk := p.identities.2.1
  have posM := Std.le_of_lt sg.2.2.2.2.2
  have h := book g (θ := θ) (k := 2*p.M) (cb := 2*p.M*p.T*p.k)
    (cq := 2*p.M*p.T*(p.M+p.k)) (cw := p.M*p.T*(p.M+3*p.k))
    (cn := p.M*p.T*p.F) (cf := p.M*p.T*p.F) (cp := -p.M*p.T) (cs := -p.T*p.F)
    (a := 0) hv g.zero (fun i => by
      let z := mark i
      have geom := rawGeometry g.vertex (g.marks i)
      have off := localOffer g.vertex (g.marks i) (fun j => (geom.2 j).1) (show 0≤θ by dsimp [θ]; grind only)
      have sup := (g.marks i).support
      have pt (j : X) : p.T*clip (raw p o j) θ ≤ unitPay p o (raw p o) θ j := by
        have := clipSlot g.vertex (raw p o) θ 0 j (prices g.vertex j).1; grind only
      have j := pt (mark i).j; have l := pt (mark i).l
      cases e : (mark i).kind with
      | mixed =>
        obtain ⟨d,c⟩ := s.2.2 i e
        have mult := congrArg (p.k * ·) (cheapId g.vertex c)
        have hh := off.1 e
        rw [show raw p o (mark i).j=p.k by rw [raw,d]; rfl] at hh
        have := mulL (show p.T*p.k≤_ from by grind only : p.T*p.k≤offer p o (raw p o) θ (mark i)) posM
        simp only [atMark,bill,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | wing =>
        rw [e] at sup
        have chord : 2*(p.M+p.k)-(mark i).Δ o.deg ≤
            2*(clip (raw p o (mark i).j) θ+clip (raw p o (mark i).l) θ) := by
          dsimp [raw,θ,State.M,State.k,Mark.Δ]; unfold clip; split <;> split <;> grind only
        have := mulL chord sg.2.2.1; have := off.2.1 e
        have := mulL (show p.T*(2*(p.M+p.k)-(mark i).Δ o.deg)≤2*offer p o (raw p o) θ (mark i)
          by grind only) posM
        simp only [atMark,bill,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | center | flat | ordinary =>
        have eq := off.2.2 (by rw [e]; rfl)
        have base : p.T*(mark i).total (fun j => clip (raw p o j) θ)≤offer p o (raw p o) θ (mark i) := by
          have := pt (mark i).i; dsimp only [Mark.total] at *; grind only
        have sc := mulL base posM
        rw [e] at sup
        first
        | have ci : o.deg (mark i).i=p.t := sup.1
          have order : o.deg (mark i).l≤o.deg (mark i).j := sup.2.2.1
          have uw := geom.2 (mark i).j
          have sum : raw p o (mark i).j+raw p o (mark i).l=p.M := by
            dsimp [raw,State.M]; have := sup.2.1; grind only
          have delta : (mark i).Δ o.deg=raw p o (mark i).l-raw p o (mark i).j := by dsimp [raw,Mark.Δ]; grind only
          have lim := nn (Std.le_of_lt sg.2.2.2.2.1) uw.1
          have non := nn (Std.le_of_lt sg.2.2.2.1) (show 0≤(mark i).Δ o.deg by dsimp [Mark.Δ]; grind only)
          have chord : 2*p.M*(p.M+p.k)-p.F*(mark i).Δ o.deg ≤
              2*p.M*(mark i).total (fun j => clip (raw p o j) θ) := by
            dsimp only [Mark.total,θ]
            rw [show raw p o (mark i).i=p.k by rw [raw,ci]; rfl,delta]
            exact centerChord uw.1 (by dsimp [raw]; grind only) (Std.le_of_lt sg.2.2.2.2.1)
              (Std.le_of_lt sg.2.2.2.1) sum.symm (by grind only)
          have := mulL chord sg.2.2.1
          have := congrArg (fun x => p.M*p.T*x) fk
          simp only [atMark,bill,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
        | have cf (i : X) (hi : p.t≤o.deg i) : clip (raw p o i) θ=raw p o i := by
            unfold clip; apply ite_eq_left; dsimp [raw,θ,State.k,State.M]; have := g.vertex.interior.mt; grind only
          have sum : (mark i).total (fun j => clip (raw p o j) θ)=p.M+p.k := by
            dsimp only [Mark.total]; rw [cf _ sup.1.1,cf _ sup.1.2.1,cf _ sup.1.2.2]; exact geom.1
          rw [sum] at sc; have := congrArg (fun x => p.M*p.T*x) fk
          simp only [atMark,bill,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
        | have half := clipTripleHalf (geom.2 (mark i).i) (geom.2 (mark i).j) (geom.2 (mark i).l)
            geom.1 (show p.k≤p.M by grind only)
          have := mulL half (nn posM sg.2.2.1)
          dsimp only [Mark.total,θ] at sc
          simp only [atMark,bill,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only)
  have := mulL bud posM
  have eq := congrArg (fun x => p.M*p.T*(n+φ)*x) fk
  dsimp [bill,θ] at h; dsimp [Formula.r135]; grind only

private theorem singleHit (v : VertexLaws p o) {z : Mark X} (s : MarkLaws p o z)
    (h : z.kind=.center ∨ z.kind=.ordinary) : z.total o.top ≤ 1 := by
  have ds := s.tight; dsimp [Mark.total] at ds
  have below : o.deg z.i<p.D ∧ o.deg z.j<p.D ∧ o.deg z.l<p.D := by
    rcases h with e|e <;> have t := s.support <;> rw [e] at t
    · have := v.interior.tD; grind only
    · exact t
  have zero {x y : X} (h : o.top x*o.top y=0) : o.top x=0 ∨ o.top y=0 := by
    by_cases h₁ : o.top x=0
    · exact Or.inl h₁
    by_cases h₂ : o.top y=0
    · exact Or.inr h₂
    have a := (v.top x).1; have b := (v.top y).1
    have := OrderedRing.mul_pos (show 0<o.top x by grind only) (show 0<o.top y by grind only)
    grind only
  have := zero (s.cap.1 (by grind only)); have := zero (s.cap.2.1 (by grind only))
  have := zero (s.cap.2.2 (by grind only))
  have := (v.top z.i).2; have := (v.top z.j).2; have := (v.top z.l).2
  dsimp [Mark.total]; grind only

private theorem reducedClip (g : GraphonTests p o mark μ ν n φ pq pn paid)
    {r : I → F} {xc xu θ k slope bridge : F} (least : LeastSection p o mark ν r xc xu)
    (level : (k=2 ∧ θ=p.F/2 ∧ slope=1) ∨ (k=1 ∧ θ=p.F ∧ slope=0))
    (mix : ∀ i, (mark i).kind=.mixed → bridge≤p.A*o.v p (mark i).j*o.r p (mark i).j) :
    k*bridge*p.b+k*p.T*p.F*p.Q+k*p.T*θ*(p.w+2*φ)-slope*p.T*pq+
      k*p.A*(p.M-θ)*(xc+xu) ≤ k*(p.A*p.V+p.q*θ*p.E) := by
  have sg := g.vertex.interior.signs
  have fk := p.identities.2.1
  have kn : 0≤k := by rcases level with h|h <;> grind only
  have θn : 0≤θ := by rcases level with h|h <;> grind only
  have θf : θ≤p.F := by rcases level with h|h <;> grind only
  have h := book g (θ := θ) (k := k) (cb := k*bridge) (cq := k*p.T*p.F) (cw := k*p.T*θ)
    (cn := 0) (cf := 2*k*p.T*θ) (cp := -slope*p.T) (cs := 0) (a := k*p.A*(p.M-θ))
    g.reducedMarginal (activeTest least) (fun i => by
      let z := mark i
      have off := localOffer g.vertex (g.marks i) (fun j => (reducedRange g.vertex j).1) θn
      have sup := (g.marks i).support
      have red (j : X) := reducedRange g.vertex j
      have pt (j : X) : p.T*clip (o.v p j) θ ≤ unitPay p o (o.v p) θ j := by
        have := clipSlot g.vertex (o.v p) θ 0 j (prices g.vertex j).1; grind only
      cases e : (mark i).kind with
      | mixed =>
        have := mulL (Std.le_trans (mix i e) (off.1 e)) kn
        simp only [atMark,bill,activeRate,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | wing =>
        rw [e] at sup
        have j := red (mark i).j; have l := red (mark i).l
        have d := (g.vertex.degree (mark i).l).1
        have chord : k*p.F-slope*(mark i).Δ o.deg ≤
            k*(clip (o.v p (mark i).j) θ+clip (o.v p (mark i).l) θ) := by
          rcases level with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
          all_goals dsimp only [State.F,Mark.Δ]; unfold clip; split <;> split <;> grind only
        have := mulL chord sg.2.2.1
        have pay := mulL (show p.T*(clip (o.v p (mark i).j) θ+clip (o.v p (mark i).l) θ) ≤
          offer p o (o.v p) θ (mark i) by
            have := off.2.1 e; have := pt (mark i).j; have := pt (mark i).l; grind only) kn
        simp only [atMark,bill,activeRate,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | flat =>
        have f := (flatTrianglePayment g.vertex (g.marks i) e).1
        have ce {x : F} (h : p.F≤x) : clip x θ=θ := by unfold clip; split <;> grind only
        have lo := tripleClip g.vertex (o.v p) (mark i) θ 0 (3*θ) (3*θ)
          ⟨Std.le_refl _,(prices g.vertex _).1,(prices g.vertex _).1,(prices g.vertex _).1⟩
          (by dsimp only [Mark.total]; rw [ce f.1,ce f.2.1,ce f.2.2]; grind only)
          (by dsimp [Mark.total]; grind only)
        have eq := off.2.2 (by rw [e]; rfl)
        have := mulL (show 3*p.T*θ≤offer p o (o.v p) θ (mark i) by grind only) kn
        simp only [atMark,bill,activeRate,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | center | ordinary =>
        have hit := singleHit g.vertex (g.marks i) (by first | exact Or.inl e | exact Or.inr e)
        have hs := mulL hit (Std.le_of_lt sg.2.2.2.2.1)
        have total : p.M≤(mark i).total (o.v p) := by
          have h := (g.marks i).tight; have := p.identities.1
          dsimp [Mark.total,Observables.v,State.M,State.k] at hs h ⊢; grind only
        have cl : θ≤(mark i).total (fun j => clip (o.v p j) θ) := by
          have j := (red (mark i).j).1; have l := (red (mark i).l).1; have ii := (red (mark i).i).1
          dsimp only [Mark.total] at total ⊢; unfold clip; split <;> split <;> split <;> grind only
        have lo := tripleClip g.vertex (o.v p) (mark i) θ (r i) θ p.M (least.1 i) cl total
        have eq := off.2.2 (by rw [e]; rfl)
        rw [← eq] at lo
        have := mulL lo kn
        simp only [atMark,bill,activeRate,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only)
  have pr := mulL (reducedFund g) (nn kn (Std.le_of_lt sg.1))
  dsimp [bill] at h; grind only

private theorem noMixCharge (v : VertexLaws p o) (z : Mark X) :
    0≤p.A*o.v p z.j*o.r p z.j :=
  nn (nn (Std.le_of_lt v.interior.signs.1) (reducedRange v _).1) (prices v _).1

def BlindBridge (p : State F) (o : Observables X F) (mark : I → Mark X) : Prop :=
  ∀ i, (mark i).kind=.mixed →
    o.deg (mark i).j=p.t ∧ o.price (mark i).j≤p.A ∧ o.top (mark i).j=0

private theorem blindCharge (v : VertexLaws p o) (blind : BlindBridge p o mark)
    (i : I) (e : (mark i).kind=.mixed) :
    p.T*p.k ≤ p.A*o.v p (mark i).j*o.r p (mark i).j := by
  obtain ⟨d,c,m⟩ := blind i e
  have := congrArg (p.k * ·) (cheapId v c)
  dsimp [Observables.v]; rw [m,d]; dsimp [State.k] at *; grind only

private theorem excessBalance (p : State F) (hq : 0<p.q) :
    p.q*p.Eall=p.q*p.E+p.T*p.b := by
  have := congrArg (p.T * ·) (cancel p.b hq); dsimp [State.Eall,State.E]; grind only

theorem row171 (g : GraphonTests p o mark μ ν n φ pq pn paid) {xc xu : F}
    (least : LeastTests p o mark ν xc xu) :
    0 ≤ Formula.r171 p.A p.V p.q p.F p.E p.T p.Q p.w φ pq p.M xc xu := by
  have := reducedClip g (actualLeast g.vertex least) (Or.inl ⟨rfl,rfl,rfl⟩) (fun i _ => noMixCharge g.vertex (mark i))
  dsimp [Formula.r171]; grind only

theorem row172 (g : GraphonTests p o mark μ ν n φ pq pn paid) {xc xu : F}
    (least : LeastTests p o mark ν xc xu) :
    0 ≤ Formula.r172 p.A p.V p.F p.q p.Eall p.T p.s φ p.k xc xu := by
  have h := reducedClip g (actualLeast g.vertex least) (Or.inr ⟨rfl,rfl,rfl⟩) (fun i _ => noMixCharge g.vertex (mark i))
  have := congrArg (p.F * ·) (excessBalance p g.vertex.interior.signs.2.1)
  have := congrArg (fun x => p.A*(xc+xu)*x) p.identities.2.1
  dsimp only [Formula.r172,State.Q] at h ⊢; grind only

theorem row064 (g : GraphonTests p o mark μ ν n φ pq pn paid) (blind : BlindBridge p o mark) :
    0 ≤ Formula.r064 p.A p.V p.F p.q p.Eall p.T p.s p.k p.b := by
  have h := reducedClip g (zeroLeast g) (Or.inr ⟨rfl,rfl,rfl⟩) (blindCharge g.vertex blind)
  have := congrArg (p.F * ·) (excessBalance p g.vertex.interior.signs.2.1)
  have sg := g.vertex.interior.signs
  have := nn (nn sg.2.2.1 (Std.le_of_lt sg.2.2.2.1)) (markedAuxiliaryBounds g).2.1
  dsimp only [Formula.r064,State.Q] at h ⊢; grind only

theorem row065 (g : GraphonTests p o mark μ ν n φ pq pn paid) (blind : BlindBridge p o mark) :
    0 ≤ Formula.r065 p.A p.V p.q p.F p.E p.T p.k p.b p.Q p.w pq := by
  have h := reducedClip g (zeroLeast g) (Or.inl ⟨rfl,rfl,rfl⟩) (blindCharge g.vertex blind)
  have sg := g.vertex.interior.signs
  have := nn (nn sg.2.2.1 (Std.le_of_lt sg.2.2.2.1)) (markedAuxiliaryBounds g).2.1
  dsimp [Formula.r065]; grind only

private theorem pairFloor (v : VertexLaws p o) {i j : X} (h : o.price i+o.price j≤1) :
    4≤invPrice p o i+invPrice p o j ∧ 2*p.T≤o.r p i+o.r p j ∧ o.G p i+o.G p j≤2*p.T := by
  let a := clippedPrice p o i; let b := clippedPrice p o j
  have sg := v.interior.signs
  have hi := v.price i; have hj := v.price j; have hh := v.interior.half
  have ab : a+b≤1 := by
    unfold a b clippedPrice; split <;> split <;> dsimp [State.A] at * <;> grind only
  have cp (x : X) : 0<clippedPrice p o x := by unfold clippedPrice; split <;> grind only
  have ap : 0<a := cp _; have bp : 0<b := cp _
  have := square (a-b)
  have := mulL ab (show 0≤a+b by grind only)
  have := congrArg (b * ·) (cancel 1 ap); have := congrArg (a * ·) (cancel 1 bp)
  have inv : 4≤1/a+1/b := Std.not_lt.mp fun nlt => by
    have := OrderedRing.mul_lt_mul_of_pos_right nlt (OrderedRing.mul_pos ap bp); grind only
  have r (x : X) : o.r p x=p.q*(1/clippedPrice p o x)-1 := by
    unfold Observables.r rate clippedPrice; split <;> simp only [Field.div_eq_mul_inv] <;> grind only
  have ri := r i; have rj := r j
  have := mulL inv (Std.le_of_lt sg.2.1)
  have pair : 2*p.T≤o.r p i+o.r p j := by dsimp [State.T]; dsimp only [a,b] at *; grind only
  have := mulL pair (Std.le_of_lt sg.1)
  have fi := (prices v i).2.2.1; have fj := (prices v j).2.2.1
  refine ⟨inv,pair,Std.not_lt.mp (fun neg => ?_)⟩
  have := OrderedRing.mul_lt_mul_of_pos_left neg sg.2.1
  have := congrArg (fun x => (2*p.T)*x) (show p.A+p.q=1 by dsimp [State.A]; grind only)
  grind only

private def gpair (p : State F) (o : Observables X F) (z : Mark X) := o.G p z.j+o.G p z.l
def PairExcessTests (p : State F) (o : Observables X F) (mark : I → Mark X)
    (ν : TestIntegral I F) (eq ec : F) : Prop :=
  ν.has (fun i => (mark i).kind.Q*gpair p o (mark i)) eq ∧
  ν.has (fun i => (mark i).kind.n*gpair p o (mark i)) ec

private theorem pairExcessBounds (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (pairs : PairPrices o mark) {eq ec : F} (s : PairExcessTests p o mark ν eq ec) :
    eq+ec≤p.E ∧ ec≤2*p.T*n ∧ 0≤eq := by
  have f (i : I) := (pairFloor g.vertex (pairs i).2.2).2.2
  have b (i : I) (h : (mark i).kind=.mixed) : o.G p (mark i).l=p.T/p.q := by
    have sup := (g.marks i).support; rw [h] at sup
    rw [Observables.G,sup.2.2]; exact priceAtBottom g.vertex.interior.signs.1
      (by dsimp [State.A]; grind only) (by have := g.vertex.interior.half; dsimp [State.A]; grind only)
  refine ⟨ν.mono (ν.plus s.1 s.2) (exteriorTest g) (fun i => ?_),
    ν.mono s.2 (ν.times (2*p.T) g.center) (fun i => ?_),ν.mono g.zero s.1 (fun i => ?_)⟩
  · have := (prices g.vertex (mark i).i).2.1
    have := (prices g.vertex (mark i).j).2.1; have := (prices g.vertex (mark i).l).2.1
    cases e : (mark i).kind <;> simp only [exterior,gpair,Mark.total,e,Kind.Q,Kind.n,Kind.b] <;>
      first | (rw [b i e]; grind only) | grind only
  · have := f i
    cases e : (mark i).kind <;> simp only [gpair,Kind.n] <;> grind only
  · have := (prices g.vertex (mark i).j).2.1; have := (prices g.vertex (mark i).l).2.1
    cases (mark i).kind <;> dsimp [Kind.Q,gpair] <;> grind only

private theorem cheapTail (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (pairs : PairPrices o mark) (tops : TopCheap p o mark true) {eq : F}
    (qtest : ν.has (fun i => (mark i).kind.Q*gpair p o (mark i)) eq) : p.E≤eq+3*p.T*p.w := by
  apply ν.mono (exteriorTest g) (ν.plus qtest (ν.times (3*p.T) g.neither))
  intro i
  have ij := (pairFloor g.vertex (pairs i).1).2.2
  have il := (pairFloor g.vertex (pairs i).2.1).2.2
  have jl := (pairFloor g.vertex (pairs i).2.2).2.2
  have zero {j : X} (h : o.price j≤p.A) : o.G p j=0 := by simp [Observables.G,excess,h]
  cases e : (mark i).kind with
  | mixed =>
    have s := (g.marks i).support; rw [e] at s
    have h := (pairs i).2.2; rw [s.2.2] at h
    have cl : o.G p (mark i).l=p.T/p.q := by
      rw [Observables.G,s.2.2]; exact priceAtBottom g.vertex.interior.signs.1
        (by dsimp [State.A]; grind only) (by have := g.vertex.interior.half; dsimp [State.A]; grind only)
    simp only [exterior,gpair,Mark.total,e,Kind.Q,Kind.b,Kind.w,zero (tops i (Or.inl e)),
      zero (show o.price (mark i).j≤p.A by dsimp [State.A]; grind only),cl]; grind only
  | wing =>
    simp only [exterior,gpair,Mark.total,e,Kind.Q,Kind.b,Kind.w,zero (tops i (Or.inr ⟨rfl,e⟩))]; grind only
  | center | ordinary | flat => simp only [exterior,gpair,Mark.total,e,Kind.Q,Kind.b,Kind.w]; grind only

def momentValue (p : State F) := p.A*p.x+p.M*p.Eall-p.s*(3*p.x+p.d)
private def liftG (p : State F) (o : Observables X F) (i : X) := (o.deg i-p.m)*o.G p i
def MomentSection (p : State F) (o : Observables X F) (μ : TestIntegral X F) (low : F) : Prop :=
  μ.has (lowDensity p o) low ∧ Measured μ (fun i => o.price i*liftG p o i)

private theorem momentFund (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (s : MomentSection p o μ low) :
    ∃ v, ν.has (fun i => (mark i).total (liftG p o)) v ∧ v+p.k*low≤momentValue p := by
  obtain ⟨hl,⟨v,hv⟩⟩ := s
  have total := μ.plus (μ.times p.M (excessPaid g))
    (μ.minus (μ.times p.A (μ.minus (μ.times p.D g.one) g.degree))
      (μ.minus (μ.times p.D g.price) g.paidDegree))
  have h := μ.mono (μ.plus hv (μ.times p.k hl)) total (fun i => by
    have ee := (prices g.vertex i).2.2.2.2
    have pp : pos (o.price i-p.A)-pos (p.A-o.price i)=o.price i-p.A := by
      unfold pos; split <;> split <;> grind only
    have a := congrArg (raw p o i * ·) pp
    have b := congrArg (raw p o i * ·) ee
    have nz : 0≤pos (p.A-o.price i) := by unfold pos; split <;> grind only
    dsimp only [liftG,lowDensity]
    split
    · next le =>
        have := mulL (show p.k≤raw p o i by dsimp [raw,State.k]; grind only) nz
        dsimp only [raw,State.M] at *; grind only
    · have := nn nz (show 0≤raw p o i by have := (g.vertex.degree i).2; dsimp [raw]; grind only)
      dsimp only [raw,State.M] at *; grind only)
  exact ⟨v,marg _ _ hv,by dsimp [momentValue,State.β,State.D] at *; grind only⟩

private theorem pairAlgebra (v : VertexLaws p o) (j l : X) {x y : F}
    (order : x≤y) :
    p.q*(x+y)*(o.G p j+o.G p l)-p.T*(y-x) ≤ 2*p.q*(y*o.G p j+x*o.G p l) ∧
    2*p.T*(x+y)-p.q*(x+y)*(o.G p j+o.G p l)-p.T*(y-x) ≤
      2*p.A*(x*o.r p j+y*o.r p l) := by
  have f := prices v j; have h := prices v l; have sg := v.interior.signs
  have := nn (Std.le_of_lt sg.1) h.1; have := nn (Std.le_of_lt sg.2.1) f.2.1
  have := nn (show 0≤y-x by grind only) (show 0≤p.T+p.q*(o.G p j-o.G p l) by grind only)
  have := congrArg (x * ·) f.2.2.1; have := congrArg (y * ·) h.2.2.1
  constructor <;> grind only

private theorem sortedMoment (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (s : MomentSection p o μ low) {eq ec : F}
    (tests : PairExcessTests p o mark ν eq ec) (centers : Bool) :
    p.q*p.F*eq+(if centers then p.q*p.M else 0)*ec-p.T*pq-
      (if centers then p.T else 0)*pn ≤ 2*p.q*(momentValue p-p.k*low) := by
  obtain ⟨v,hv,bud⟩ := momentFund g marg s
  have qp := g.vertex.interior.signs.2.1
  have pos (i : X) : 0≤liftG p o i :=
    nn (by have := (g.vertex.degree i).1; grind only) (prices g.vertex i).2.1
  have h := ν.mono (ν.minus (ν.minus (ν.plus (ν.times (p.q*p.F) tests.1)
    (ν.times (if centers then p.q*p.M else 0) tests.2)) (ν.times p.T g.wingSpread))
    (ν.times (if centers then p.T else 0) g.centerSpread)) (ν.times (2*p.q) hv) (fun i => by
      let z := mark i
      have sup := (g.marks i).support
      have pi := nn (show 0≤2*p.q by grind only) (pos z.i)
      have pj := nn (show 0≤2*p.q by grind only) (pos z.j)
      have pl := nn (show 0≤2*p.q by grind only) (pos z.l)
      cases e : (mark i).kind with
      | wing | center =>
        rw [e] at sup
        have ord : o.deg z.l≤o.deg z.j := by first | exact sup.2.1 | exact sup.2.2.1
        have a := (pairAlgebra g.vertex z.j z.l (x := o.deg z.l-p.m) (y := o.deg z.j-p.m)
          (by grind only)).1
        have w : (o.deg z.l-p.m)+(o.deg z.j-p.m) =
            (if (mark i).kind=.wing then p.F else p.M) := by
          simp only [e,reduceCtorEq,ite_true,ite_false]; dsimp [z,State.F,State.M]; grind only
        rw [w] at a
        cases centers <;> simp only [e,Bool.false_eq_true,ite_true,ite_false,reduceCtorEq,
          Kind.Q,Kind.n,Mark.total,gpair,Mark.Δ,liftG,z] at * <;> grind only
      | mixed | ordinary | flat =>
        simp only [Kind.Q,Kind.n,Mark.total,z] at *; grind only)
  have := mulL bud (show 0≤2*p.q by grind only); grind only

theorem row054 (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (s : MomentSection p o μ low) (pairs : PairPrices o mark)
    (tops : TopCheap p o mark true) {eq ec : F} (tests : PairExcessTests p o mark ν eq ec) :
    0 ≤ Formula.r054 p.q (momentValue p) p.k low p.F p.E p.T p.w pq := by
  have h := sortedMoment g marg s tests false
  have sg := g.vertex.interior.signs
  have := mulL (cheapTail g pairs tops tests.1) (nn (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.2.2.2.1))
  dsimp only [Bool.false_eq_true,ite_false,Formula.r054] at *; grind only

theorem row145 (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (s : MomentSection p o μ low) {eq ec : F}
    (tests : PairExcessTests p o mark ν eq ec) :
    0 ≤ Formula.r145 p.q (momentValue p) p.k low p.F (eq+ec) ec p.T (pq+pn) := by
  have h := sortedMoment g marg s tests true
  have := congrArg (fun x => p.q*ec*x) p.identities.2.1
  dsimp only [ite_true,Formula.r145] at *; grind only

private theorem pairBill (v : VertexLaws p o) {j l : X} (pair : o.price j+o.price l≤1)
    {x y d f : F} (xn : 0≤x) (ord : x≤y) (sum : x+y=f) (dif : y-x=d) :
    p.T*(f-d) ≤ x*o.r p j+y*o.r p l ∧
    2*p.T*f-p.q*f*(o.G p j+o.G p l)-p.T*d ≤ 2*p.A*(x*o.r p j+y*o.r p l) := by
  have := mulL (pairFloor v pair).2.1 xn
  have := mulL ord (prices v l).1
  have h := (pairAlgebra v j l ord).2
  rw [sum,dif] at h; exact ⟨by rw [← sum,← dif]; grind only,h⟩

private def wingPay (p : State F) (o : Observables X F) (z : Mark X) (m : F) :=
  (m-o.deg z.j)*o.r p z.j+(m-o.deg z.l)*o.r p z.l
private def reducedPay (p : State F) (o : Observables X F) (z : Mark X) :=
  z.total (fun i => o.v p i*o.r p i)

private theorem refund (v : VertexLaws p o) {z : Mark X} (s : MarkLaws p o z)
    (e : z.kind=.center) (cc : o.price z.i≤p.A) : wingPay p o z p.D≤reducedPay p o z := by
  have hit := singleHit v s (Or.inl e)
  have sup := s.support; rw [e] at sup
  have rd := cheapId v cc; have sg := v.interior.signs
  have bound (j : X) : o.r p j≤o.r p z.i := Std.not_lt.mp fun nlt => by
    have := OrderedRing.mul_lt_mul_of_pos_left nlt sg.1
    have h := (prices v j).2.2.1; have := nn (Std.le_of_lt sg.2.1) (prices v j).2.1
    grind only
  have bj := mulL (bound z.j) (v.top z.j).1
  have bl := mulL (bound z.l) (v.top z.l).1
  have := mulL hit (prices v z.i).1
  dsimp only [Mark.total] at hit this
  have := mulL (show o.top z.i*o.r p z.i+o.top z.j*o.r p z.j+o.top z.l*o.r p z.l≤o.r p z.i
    by grind only) (Std.le_of_lt sg.2.2.2.2.1)
  dsimp only [wingPay,reducedPay,Mark.total,Observables.v]; rw [sup.1]
  dsimp only [State.k] at *; grind only

private theorem wingRefund (v : VertexLaws p o) (z : Mark X) : wingPay p o z p.t≤reducedPay p o z := by
  have := mulL (reducedRange v z.j).2.2 (prices v z.j).1
  have := mulL (reducedRange v z.l).2.2 (prices v z.l).1
  have := nn (reducedRange v z.i).1 (prices v z.i).1
  dsimp [wingPay,reducedPay,Mark.total]; grind only

private theorem flatPay (v : VertexLaws p o) {z : Mark X} (s : MarkLaws p o z)
    (e : z.kind=.flat) (caps : o.price z.i+o.price z.j≤1 ∧ o.price z.i+o.price z.l≤1 ∧
      o.price z.j+o.price z.l≤1) : 3*p.T*p.F≤reducedPay p o z := by
  have f := (flatTrianglePayment v s e).1
  have := (pairFloor v caps.1).2.1; have := (pairFloor v caps.2.1).2.1
  have := (pairFloor v caps.2.2).2.1
  have := mulL (show 3*p.T≤o.r p z.i+o.r p z.j+o.r p z.l by grind only)
    (Std.le_of_lt v.interior.signs.2.2.2.1)
  have := mulL f.1 (prices v z.i).1; have := mulL f.2.1 (prices v z.j).1
  have := mulL f.2.2 (prices v z.l).1
  dsimp [reducedPay,Mark.total]; grind only

private theorem pairLocal (v : VertexLaws p o) {z : Mark X} (s : MarkLaws p o z)
    (pair : o.price z.j+o.price z.l≤1) {d f : F}
    (h : (z.kind=.wing ∧ d=p.t ∧ f=p.F) ∨ (z.kind=.center ∧ d=p.D ∧ f=p.M)) :
    p.T*(f-z.Δ o.deg)≤wingPay p o z d ∧
    2*p.T*f-p.q*f*gpair p o z-p.T*z.Δ o.deg≤2*p.A*wingPay p o z d := by
  apply pairBill v pair (x := d-o.deg z.j) (y := d-o.deg z.l)
  all_goals rcases h with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩ <;> have sup := s.support <;>
    rw [e] at sup <;> (try dsimp [State.F,State.M,Mark.Δ]) <;> grind only

private theorem reducedPositive (v : VertexLaws p o) (z : Mark X) : 0≤reducedPay p o z := by
  have a (i : X) := nn (reducedRange v i).1 (prices v i).1
  have := a z.i; have := a z.j; have := a z.l
  dsimp [reducedPay,Mark.total]; grind only

theorem row128 (g : GraphonTests p o mark μ ν n φ pq pn paid) (pairs : PairPrices o mark)
    (cc : ∀ i, (mark i).kind=.center → o.price (mark i).i≤p.A) :
    0 ≤ Formula.r128 p.V p.T p.F p.Q p.M n (pq+pn) φ := by
  have h := ν.mono (billTest g 0 (p.T*p.F) 0 (p.T*p.M) (3*p.T*p.F) (-p.T) (-p.T))
    g.reducedMarginal (fun i => by
      change atMark .. ≤ reducedPay p o (mark i)
      cases e : (mark i).kind with
      | wing =>
        have := (pairLocal g.vertex (g.marks i) (pairs i).2.2 (Or.inl ⟨e,rfl,rfl⟩)).1
        have := wingRefund g.vertex (mark i)
        simp only [atMark,bill,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | center =>
        have := (pairLocal g.vertex (g.marks i) (pairs i).2.2 (Or.inr ⟨e,rfl,rfl⟩)).1
        have := refund g.vertex (g.marks i) e (cc i e)
        simp only [atMark,bill,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | flat =>
        have := flatPay g.vertex (g.marks i) e (pairs i)
        simp only [atMark,bill,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | ordinary | mixed =>
        have := reducedPositive g.vertex (mark i)
        simp only [atMark,bill,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only)
  have := reducedFund g; dsimp [bill] at h; dsimp [Formula.r128]; grind only

theorem row063 (g : GraphonTests p o mark μ ν n φ pq pn paid) (pairs : PairPrices o mark)
    (blind : BlindBridge p o mark) :
    0 ≤ Formula.r063 p.A p.V p.T p.k p.b p.F p.Q pq := by
  have sg := g.vertex.interior.signs
  have h := ν.mono (billTest g (p.T*p.k) (p.A*p.T*p.F) 0 0 0 (-p.A*p.T) 0)
    (ν.times p.A g.reducedMarginal) (fun i => by
      cases e : (mark i).kind with
      | mixed =>
        have := blindCharge g.vertex blind i e
        have a (k : X) := nn (Std.le_of_lt sg.1) (nn (reducedRange g.vertex k).1 (prices g.vertex k).1)
        have := a (mark i).i; have := a (mark i).l
        simp only [atMark,bill,Mark.total,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
      | wing =>
        have := mulL (Std.le_trans (pairLocal g.vertex (g.marks i) (pairs i).2.2 (Or.inl ⟨e,rfl,rfl⟩)).1
          (wingRefund g.vertex (mark i))) (Std.le_of_lt sg.1)
        simp only [atMark,bill,reducedPay,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ] at *; grind only
      | center | ordinary | flat =>
        have := nn (Std.le_of_lt sg.1) (reducedPositive g.vertex (mark i))
        simp only [atMark,bill,reducedPay,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ] at *; grind only)
  have := mulL (reducedFund g) (Std.le_of_lt sg.1); dsimp [bill] at h; dsimp [Formula.r063]; grind only

private theorem separated (g : GraphonTests p o mark μ ν n φ pq pn paid) (pairs : PairPrices o mark)
    (cc : ∀ i, (mark i).kind=.center → o.price (mark i).i≤p.A)
    {eq ec : F} (tests : PairExcessTests p o mark ν eq ec) :
    2*p.T*(p.F*p.Q+p.M*n)-p.T*(pq+pn)-p.q*(p.F*eq+p.M*ec)≤2*p.A*(p.V-3*p.T*p.F*φ) := by
  have sg := g.vertex.interior.signs
  have posA : 0≤2*p.A := by grind only
  have h := ν.mono (ν.minus (ν.minus
    (billTest g 0 (2*p.T*p.F) 0 (2*p.T*p.M) (6*p.A*p.T*p.F) (-p.T) (-p.T))
    (ν.times (p.q*p.F) tests.1)) (ν.times (p.q*p.M) tests.2)) (ν.times (2*p.A) g.reducedMarginal)
    (fun i => by
      cases e : (mark i).kind with
      | wing =>
        have := (pairLocal g.vertex (g.marks i) (pairs i).2.2 (Or.inl ⟨e,rfl,rfl⟩)).2
        have := mulL (wingRefund g.vertex (mark i)) posA
        simp only [atMark,bill,reducedPay,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ] at *; grind only
      | center =>
        have := (pairLocal g.vertex (g.marks i) (pairs i).2.2 (Or.inr ⟨e,rfl,rfl⟩)).2
        have := mulL (refund g.vertex (g.marks i) e (cc i e)) posA
        simp only [atMark,bill,reducedPay,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ] at *; grind only
      | flat =>
        have := mulL (flatPay g.vertex (g.marks i) e (pairs i)) posA
        simp only [atMark,bill,reducedPay,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ] at *; grind only
      | mixed | ordinary =>
        have := nn posA (reducedPositive g.vertex (mark i))
        simp only [atMark,bill,reducedPay,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ] at *; grind only)
  have := mulL (reducedFund g) posA
  dsimp [bill] at h; grind only

theorem row146 (g : GraphonTests p o mark μ ν n φ pq pn paid) (pairs : PairPrices o mark)
    (cc : ∀ i, (mark i).kind=.center → o.price (mark i).i≤p.A) {eq ec : F}
    (tests : PairExcessTests p o mark ν eq ec) :
    0 ≤ Formula.r146 p.A p.V p.T p.F φ p.Q p.M n p.q p.E p.k (pq+pn) := by
  have := separated g pairs cc tests; have h := pairExcessBounds g pairs tests
  have sg := g.vertex.interior.signs
  have := mulL h.1 (nn (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.2.2.2.1))
  have := mulL (show ec≤p.E by grind only) (nn (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.2.2.2.2.1))
  have := congrArg (fun x => p.q*ec*x) p.identities.2.1
  dsimp [Formula.r146]; grind only

theorem row147 (g : GraphonTests p o mark μ ν n φ pq pn paid) (pairs : PairPrices o mark)
    (cc : ∀ i, (mark i).kind=.center → o.price (mark i).i≤p.A) {eq ec : F}
    (tests : PairExcessTests p o mark ν eq ec) :
    0 ≤ Formula.r147 p.A p.V p.T p.F φ p.Q p.M n p.q p.E p.k (pq+pn) := by
  have := separated g pairs cc tests; have h := pairExcessBounds g pairs tests
  have sg := g.vertex.interior.signs
  have := mulL h.1 (nn (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.2.2.2.1))
  have := mulL h.2.1 (nn (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.2.2.2.2.1))
  have := congrArg (fun x => p.q*ec*x) p.identities.2.1
  dsimp [Formula.r147]; grind only

theorem row148 (g : GraphonTests p o mark μ ν n φ pq pn paid) (marg : PaidMarginal o mark μ ν)
    (s : RawSection p o mark μ low) (pairs : PairPrices o mark)
    (cc : ∀ i, (mark i).kind=.center → o.price (mark i).i≤p.A) :
    0 ≤ Formula.r148 p.A p.V₀ p.q p.k low p.T (p.b+n) p.M p.Q n (pq+pn) := by
  obtain ⟨v,hv,bud⟩ := rawFund g marg s
  have sg := g.vertex.interior.signs
  have pt (j : X) := nn (Std.le_of_lt sg.1) (nn
    (show 0≤raw p o j by have := (g.vertex.degree j).2; dsimp [raw]; grind only) (prices g.vertex j).1)
  have h := ν.mono (billTest g (p.T*p.k) (p.A*p.T*(p.M+p.k)) 0 (p.k*p.T+p.A*p.T*p.M) 0
    (-p.A*p.T) (-p.A*p.T)) (ν.times p.A hv) (fun i => by
      have sup := (g.marks i).support
      have a := pt (mark i).i; have b := pt (mark i).j; have c := pt (mark i).l
      cases e : (mark i).kind with
      | mixed =>
        obtain ⟨d,r⟩ := s.2.2 i e
        have := congrArg (p.k * ·) (cheapId g.vertex r)
        simp only [atMark,bill,Mark.total,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ,
          show raw p o (mark i).j=p.k by rw [raw,d]; rfl]; grind only
      | wing | center =>
        rw [e] at sup
        let l := raw p o (mark i).l; let j := raw p o (mark i).j
        have uj : 0≤j := by have := (g.vertex.degree (mark i).j).2; dsimp [j,raw]; grind only
        have ul : j≤l := by dsimp [l,j,raw]; grind only
        have dif : l-j=(mark i).Δ o.deg := by dsimp [l,j,raw,Mark.Δ]; grind only
        have pair := mulL (pairBill g.vertex (pairs i).2.2 uj ul rfl dif).1 (Std.le_of_lt sg.1)
        first
        | have su : j+l=p.M+p.k := by dsimp [j,l,raw,State.M,State.k]; grind only
          rw [su] at pair; dsimp only [j,l] at pair
          simp only [atMark,bill,Mark.total,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
        | have su : j+l=p.M := by dsimp [j,l,raw,State.M]; grind only
          rw [su] at pair; dsimp only [j,l] at pair
          have := congrArg (p.k * ·) (cheapId g.vertex (cc i e))
          simp only [atMark,bill,Mark.total,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ,
            show raw p o (mark i).i=p.k by rw [raw,sup.1]; rfl]; grind only
      | ordinary | flat =>
        simp only [atMark,bill,Mark.total,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only)
  dsimp [bill] at h; dsimp [Formula.r148]; grind only

private def missing (o : Observables X F) (f : X → F) (i : X) := (1-o.top i)*f i

private theorem pairMiss {x y z a b c k : F} (h : x+y+z≤1) (pos : 0≤x ∧ 0≤y ∧ 0≤z)
    (cn : 0≤c) (ab : k≤a+b) (ac : k≤a+c) (bc : k≤b+c) :
    k≤(1-x)*a+(1-y)*b+(1-z)*c := by
  have := mulL (show k≤a+b+c by grind only) (show 0≤1-x-y-z by grind only)
  have := mulL ab pos.2.2; have := mulL ac pos.2.1; have := mulL bc pos.1; grind only

private theorem flatMiss (v : VertexLaws p o) {z : Mark X} (s : MarkLaws p o z) (e : z.kind=.flat) :
    o.top z.i=0 ∧ o.top z.j=0 ∧ o.top z.l=0 := by
  have sup := s.support; rw [e] at sup
  have miss (i : X) (ge : p.t≤o.deg i) (out : ¬o.bridge i) : o.top i=0 := by
    by_cases h : p.t<o.deg i
    · exact v.highMiss i h
    have := v.tieBridge i (show o.deg i=p.t by grind only)
    have := (v.top i).1; grind only
  exact ⟨miss _ sup.1.1 sup.2.1,miss _ sup.1.2.1 sup.2.2.1,miss _ sup.1.2.2 sup.2.2.2⟩

private theorem rootMiss (v : VertexLaws p o) {z : Mark X} (s : MarkLaws p o z)
    (e : z.kind=.mixed ∨ z.kind=.wing) : o.top z.i=0 := by
  have sup := s.support; have ti := s.tight; have ids := p.identities.1
  apply v.highMiss; have := v.interior.tD
  rcases e with e|e <;> rw [e] at sup <;> dsimp [Mark.total] at ti <;> grind only

private theorem missCount (g : GraphonTests p o mark μ ν n φ pq pn paid)
    {f : X → F} {u j k bonus cost surplus : F} {gain : I → F}
    (meas : ν.has (fun i => (mark i).total (missing o f)) cost) (gj : ν.has gain surplus)
    (fn : ∀ x, 0≤f x)
    (top : ∀ i, (mark i).kind=.mixed ∨ (mark i).kind=.wing → u≤f (mark i).i)
    (bridge : ∀ i, (mark i).kind=.mixed → j≤missing o f (mark i).j)
    (noGain : ∀ i, (mark i).kind=.mixed ∨ (mark i).kind=.wing → gain i=0)
    (pf : ∀ i, (mark i).kind.w=(1:F) → let z := mark i;
      k+gain i≤f z.i+f z.j ∧ k+gain i≤f z.i+f z.l ∧ k+gain i≤f z.j+f z.l)
    (ff : ∀ i, (mark i).kind=.flat → k+bonus+gain i≤(mark i).total f) :
    u*p.a+j*p.b+k*p.w+bonus*φ+surplus≤cost := by
  have nz (x : X) : 0≤missing o f x :=
    nn (by have := (g.vertex.top x).2; grind only) (fn x)
  have h := ν.mono (ν.plus (billTest g (u+j) u k 0 bonus 0 0) gj) meas (fun i => by
    let z := mark i
    have a := nz z.i; have b := nz z.j; have c := nz z.l
    cases e : (mark i).kind with
    | mixed | wing =>
      have he : (mark i).kind=.mixed ∨ (mark i).kind=.wing := by first | exact Or.inl e | exact Or.inr e
      have miss := rootMiss g.vertex (g.marks i) he
      have pay : u≤missing o f (mark i).i := by have := top i he; dsimp [missing]; rw [miss]; grind only
      have zero := noGain i he
      simp only [atMark,bill,Mark.total,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]
      dsimp only [z] at *; first | (have := bridge i e; grind only) | grind only
    | center | ordinary =>
      have hp := singleHit g.vertex (g.marks i) (by first | exact Or.inl e | exact Or.inr e)
      have hh := pf i (by rw [e]; rfl)
      have := pairMiss hp ⟨(g.vertex.top _).1,(g.vertex.top _).1,(g.vertex.top _).1⟩
        (fn _) hh.1 hh.2.1 hh.2.2
      simp only [atMark,bill,Mark.total,missing,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]; grind only
    | flat =>
      have ms := flatMiss g.vertex (g.marks i) e
      have hh := ff i e; dsimp only [Mark.total] at hh
      simp only [atMark,bill,Mark.total,missing,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ,ms.1,ms.2.1,ms.2.2]
      grind only)
  dsimp [bill,State.a,State.Q] at *; grind only

def MissSection (p : State F) (o : Observables X F) (μ : TestIntegral X F) (low : F) : Prop :=
  μ.has (lowDensity p o) low ∧ Measured μ (fun i => o.price i*missing o (o.r p) i)

private theorem missFund (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (s : MissSection p o μ low) :
    ∃ v, ν.has (fun i => (mark i).total (missing o (o.r p))) v ∧
      p.A*v+p.q*(p.Γ-low)≤p.A*(p.N-p.Z) := by
  obtain ⟨hl,⟨v,hv⟩⟩ := s
  have h := μ.mono (μ.plus (μ.times p.A hv) (μ.times p.q (μ.minus (deficit g) hl)))
    (μ.times p.A (μ.minus (μ.minus (μ.times p.q g.one) g.price)
      (μ.minus (μ.times p.q g.top) g.paidTop))) (fun i => by
        have fs := rateSplit g.vertex i
        have t := mulL (prices g.vertex i).2.2.2.1
          (show 0≤1-o.top i by have := (g.vertex.top i).2; grind only)
        have cap := mulL t (Std.le_of_lt g.vertex.interior.signs.1)
        unfold lowDensity missing
        split
        · grind only
        · next h => rw [g.vertex.highMiss i (by grind only)]; grind only)
  exact ⟨v,marg _ _ hv,by dsimp [State.N,State.Z,State.A] at *; grind only⟩

private theorem cheapRate (v : VertexLaws p o) {x : X} (h : o.price x≤p.A) : o.r p x=p.T/p.A := by
  have eq := cheapId v h; have c := cancel p.T v.interior.signs.1
  apply Std.le_antisymm <;> apply Std.not_lt.mp <;> intro neg <;>
    have := OrderedRing.mul_lt_mul_of_pos_left neg v.interior.signs.1 <;> grind only

private theorem topMiss (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (s : MissSection p o μ low)
    (pairs : PairPrices o mark) (tops : TopCheap p o mark true)
    {j : F} (bridge : ∀ i, (mark i).kind=.mixed → j≤missing o (o.r p) (mark i).j) :
    p.A*(H₀ p+j*p.b+p.T*(2*p.w+φ))+p.q*(p.Γ-low)≤p.A*(p.N-p.Z) := by
  obtain ⟨v,hv,bud⟩ := missFund g marg s
  have h := missCount g (k := 2*p.T) (bonus := p.T) hv g.zero (fun x => (prices g.vertex x).1)
    (u := p.T/p.A) (fun i h => by
      rw [cheapRate g.vertex (tops i (by rcases h with e|e; exact Or.inl e; exact Or.inr ⟨rfl,e⟩))]
      exact Std.le_refl _)
    bridge (fun _ _ => rfl) (fun i _ => by
      have h := pairs i; have := (pairFloor g.vertex h.1).2.1
      have := (pairFloor g.vertex h.2.1).2.1; have := (pairFloor g.vertex h.2.2).2.1
      dsimp only; grind only) (fun i _ => by
      have h := pairs i; have := (pairFloor g.vertex h.1).2.1
      have := (pairFloor g.vertex h.2.1).2.1; have := (pairFloor g.vertex h.2.2).2.1
      dsimp only [Mark.total]; grind only)
  have := mulL h (Std.le_of_lt g.vertex.interior.signs.1)
  dsimp [H₀]; simp only [Field.div_eq_mul_inv] at *; grind only

theorem row132 (g : GraphonTests p o mark μ ν n φ pq pn paid) (marg : PaidMarginal o mark μ ν)
    (s : MissSection p o μ low) (pairs : PairPrices o mark) (tops : TopCheap p o mark true) :
    0 ≤ Formula.r132 low p.Γ p.A (H₀ p) p.T p.w φ p.N p.Z p.q := by
  have h := topMiss g marg s pairs tops (j := 0) (fun i _ =>
    nn (by have := (g.vertex.top (mark i).j).2; grind only) (prices g.vertex _).1)
  have sg := g.vertex.interior.signs
  have := cancel (p.A*(H₀ p+p.T*(2*p.w+φ)-p.N+p.Z)) sg.2.1
  dsimp [Formula.r132]
  apply Std.not_lt.mp; intro neg; have := OrderedRing.mul_lt_mul_of_pos_right neg sg.2.1; grind only

private theorem blindMiss (g : GraphonTests p o mark μ ν n φ pq pn paid) (marg : PaidMarginal o mark μ ν)
    (s : MissSection p o μ low) (pairs : PairPrices o mark) (tops : TopCheap p o mark true)
    (blind : BlindBridge p o mark) :
    p.A*(H₀ p+p.T*(p.b/p.A)+2*p.T*p.w)+p.q*(p.Γ-low)≤p.A*(p.N-p.Z) := by
  have h := topMiss g marg s pairs tops (j := p.T/p.A) (fun i e => by
    have b := blind i e
    simp only [missing,b.2.2,cheapRate g.vertex b.2.1]; grind only)
  have sg := g.vertex.interior.signs
  have := nn (nn (Std.le_of_lt sg.1) sg.2.2.1) (markedAuxiliaryBounds g).2.1
  simp only [Field.div_eq_mul_inv] at *; grind only

theorem row062 (g : GraphonTests p o mark μ ν n φ pq pn paid) (marg : PaidMarginal o mark μ ν)
    (s : MissSection p o μ low) (pairs : PairPrices o mark) (tops : TopCheap p o mark true)
    (blind : BlindBridge p o mark) :
    0 ≤ Formula.r062 p.q low p.Γ p.A (H₀ p) p.T (p.b/p.A) p.w p.N p.Z := by
  have := blindMiss g marg s pairs tops blind; dsimp [Formula.r062]; grind only

theorem row060 (g : GraphonTests p o mark μ ν n φ pq pn paid) (marg : PaidMarginal o mark μ ν)
    (s : MissSection p o μ low) (pairs : PairPrices o mark) (tops : TopCheap p o mark true)
    (blind : BlindBridge p o mark) :
    0 ≤ Formula.r060 p.N p.Z (H₀ p) p.T (p.b/p.A) p.w := by
  have := blindMiss g marg s pairs tops blind; have sg := g.vertex.interior.signs
  have := mulL (lowRows g s.1).2.1 (Std.le_of_lt sg.2.1)
  dsimp [Formula.r060]
  apply Std.not_lt.mp; intro neg; have := OrderedRing.mul_lt_mul_of_pos_left neg sg.1; grind only

theorem row061 (g : GraphonTests p o mark μ ν n φ pq pn paid) (marg : PaidMarginal o mark μ ν)
    (pairs : PairPrices o mark) (tops : TopCheap p o mark true) (blind : BlindBridge p o mark)
    (integr : Measured μ (fun i => o.price i*missing o (invPrice p o) i)) :
    0 ≤ Formula.r061 p.D (p.a/p.A) (p.b/p.A) p.w := by
  obtain ⟨v,hv⟩ := integr
  have cp (x : X) : 0<clippedPrice p o x ∧ o.price x≤clippedPrice p o x := by
    have := g.vertex.interior.signs.1; unfold clippedPrice; split <;> grind only
  have inv (x : X) : 0≤invPrice p o x := Std.not_lt.mp fun nlt => by
    have := OrderedRing.mul_lt_mul_of_pos_right nlt (cp x).1; have := cancel 1 (cp x).1
    dsimp [invPrice] at *; grind only
  have upper := μ.mono hv (μ.minus g.one g.top) (fun i => by
    have := mulL (cp i).2 (inv i); have eq := cancel 1 (cp i).1
    have pay := mulL (show o.price i*invPrice p o i≤1 by dsimp [invPrice] at *; grind only)
      (show 0≤1-o.top i by have := (g.vertex.top i).2; grind only)
    dsimp [missing]; grind only)
  have cheap {x : X} (h : o.price x≤p.A) : invPrice p o x=1/p.A := by simp [invPrice,clippedPrice,h]
  have h := missCount g (k := 4) (bonus := 0) (marg _ _ hv) g.zero inv
    (u := 1/p.A) (j := 1/p.A) (fun i e => by
      rw [cheap (tops i (by rcases e with e|e; exact Or.inl e; exact Or.inr ⟨rfl,e⟩))]
      exact Std.le_refl _)
    (fun i e => by have b := blind i e; simp only [missing,b.2.2,cheap b.2.1]; grind only)
    (fun _ _ => rfl) (fun i _ => by
      have h := pairs i; have := (pairFloor g.vertex h.1).1
      have := (pairFloor g.vertex h.2.1).1; have := (pairFloor g.vertex h.2.2).1
      dsimp only; grind only) (fun i _ => by
      have := (pairFloor g.vertex (pairs i).2.2).1
      have := inv (mark i).i; dsimp [Mark.total]; grind only)
  dsimp [Formula.r061]; simp only [Field.div_eq_mul_inv] at *; grind only

def keptMass (p : State F) (n φ : F) (once : Bool) :=
  if once then p.w-n else p.w-n-φ
private def takeKind (once : Bool) (k : Kind) : F :=
  match k with | .ordinary => 1 | .flat => if once then 1 else 0 | _ => 0

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem keptTest (g : GraphonTests p o mark μ ν n φ pq pn paid) (once : Bool) :
    ν.has (fun i => takeKind once (mark i).kind) (keptMass p n φ once) := by
  cases once
  · exact renameT (ν.minus (ν.minus g.neither g.center) g.flat)
      (fun i => by cases (mark i).kind <;> dsimp [Kind.w,Kind.n,Kind.φ,takeKind] <;> grind only) rfl
  · exact renameT (ν.minus g.neither g.center)
      (fun i => by cases (mark i).kind <;> dsimp [Kind.w,Kind.n,takeKind] <;> grind only) rfl

/- The bridge's Q bill is integrated on all three slots. A projection of
a different type can coincide as a vertex; we never disjointize vertices. -/
def WingProbe (mark : I → Mark X) (ν : TestIntegral I F)
    (W f : X → F) (root pair cost lost : F) : Prop :=
  ν.has (fun i => (mark i).kind.Q*(mark i).total (fun x => (1-W x)*f x)) cost ∧
  ν.has (fun i => (mark i).kind.Q*(1-W (mark i).i)) lost ∧
  ∀ i, (mark i).kind=.wing → let z := mark i;
    0≤W z.i ∧ W z.i≤1 ∧ W z.i≤1-W z.j ∧ W z.i≤1-W z.l ∧
    root≤f z.i ∧ 0≤f z.j ∧ 0≤f z.l ∧ pair≤f z.j+f z.l

private theorem bridgeWings (g : GraphonTests p o mark μ ν n φ pq pn paid) {W f : X → F}
    {a b v d : F} (h : WingProbe mark ν W f a b v d) : b*p.Q-(b-a)*d≤v := by
  apply ν.mono (ν.minus (ν.times b g.wing) (ν.times (b-a) h.2.1)) h.1
  intro i
  cases e : (mark i).kind with
  | wing =>
    obtain ⟨pn,pu,j,l,r,rj,rl,rjl⟩ := h.2.2 i e
    have := mulL r (show 0≤1-W (mark i).i by grind only)
    have := mulL j rj; have := mulL l rl; have := mulL rjl pn
    dsimp [Kind.Q,Mark.total]; grind only
  | mixed | center | ordinary | flat => dsimp [Kind.Q]; grind only

def BridgeRoles (p : State F) (o : Observables X F) (mark : I → Mark X) (W : X → F)
    (once : Bool) : Prop :=
  (∀ x, 0≤W x ∧ W x≤1) ∧
  (∀ i, (mark i).kind=.mixed → W (mark i).j=0 ∧ o.price (mark i).j≤p.A) ∧
  (∀ i, (mark i).kind=.center → W (mark i).i=0 ∧ o.price (mark i).i≤p.A) ∧
  (∀ i, takeKind (F := F) once (mark i).kind=1 →
    ∃ x, (x=(mark i).i ∨ x=(mark i).j ∨ x=(mark i).l) ∧ W x=0) ∧
  (once=true → ∀ i, (mark i).kind=.ordinary ∨ (mark i).kind=.flat → (mark i).total W≤1)

private def missW (W f : X → F) (x : X) := (1-W x)*f x

private theorem bridgePacking (g : GraphonTests p o mark μ ν n φ pq pn paid)
    {W f : X → F} {once : Bool} (roles : BridgeRoles p o mark W once)
    {anchor d qr lost qcost total : F} (sec : WingProbe mark ν W f qr d qcost lost)
    (meas : ν.has (fun i => (mark i).total (missW W f)) total) (fn : ∀ x, 0≤f x)
    (jm : ∀ i, (mark i).kind=.mixed → anchor≤f (mark i).j)
    (jc : ∀ i, (mark i).kind=.center → anchor≤f (mark i).i)
    {per : F} (un : ∀ i, takeKind (F := F) once (mark i).kind=1 → per≤(mark i).total (missW W f)) :
    anchor*(p.b+n)+d*p.Q-(d-qr)*lost+per*keptMass p n φ once≤total := by
  have nz (x : X) : 0≤missW W f x := nn (by have := (roles.1 x).2; grind only) (fn x)
  have h := ν.mono (ν.plus (ν.plus (ν.times anchor (ν.plus g.mixed g.center)) sec.1)
    (ν.times per (keptTest g once))) meas (fun i => by
      have a := nz (mark i).i; have b := nz (mark i).j; have c := nz (mark i).l
      cases e : (mark i).kind with
      | mixed | center =>
        first
        | have m := (roles.2.1 i e).1; have := jm i e
          dsimp only [missW] at a b c
          simp only [e,Kind.b,Kind.n,Kind.Q,takeKind,Mark.total,missW,m] at *; grind only
        | have m := (roles.2.2.1 i e).1; have := jc i e
          dsimp only [missW] at a b c
          simp only [e,Kind.b,Kind.n,Kind.Q,takeKind,Mark.total,missW,m] at *; grind only
      | wing => simp only [Kind.b,Kind.n,Kind.Q,takeKind,Mark.total,missW]; grind only
      | ordinary | flat =>
        have part := un i
        cases once <;> simp only [e,Kind.b,Kind.n,Kind.Q,takeKind,Mark.total,Bool.false_eq_true,
          ite_true,ite_false,true_implies] at * <;> grind only)
  have := bridgeWings g sec; grind only

theorem row088 (g : GraphonTests p o mark μ ν n φ pq pn paid) (marg : PaidMarginal o mark μ ν)
    (pairs : PairPrices o mark) (W : X → F) (once : Bool) (roles : BridgeRoles p o mark W once)
    (noCenters : once=true → n=0) {cost lost : F}
    (qsec : WingProbe mark ν W (o.r p) (2*p.T) (2*p.T) cost lost)
    (ord : μ.has W p.t) (paidRow : μ.has (fun x => o.price x*W x) (p.t-p.c))
    (integr : Measured μ (fun x => o.price x*missW W (o.r p) x)) :
    0 ≤ Formula.r088 p.N (p.c-p.A*p.t) (p.T*(p.b+n)/p.A) p.T p.Q (if once then 2*p.T*p.w else 0) := by
  obtain ⟨total,meas⟩ := integr
  have bud := μ.mono meas (μ.minus (μ.minus (μ.times p.q g.one) g.price)
    (μ.minus (μ.times p.q ord) paidRow)) (fun x => by
      have := mulL (prices g.vertex x).2.2.2.1 (show 0≤1-W x by have := (roles.1 x).2; grind only)
      dsimp [missW]; grind only)
  have h := bridgePacking g roles qsec (marg _ _ meas) (fun x => (prices g.vertex x).1)
    (anchor := p.T/p.A) (fun i e => Std.le_of_eq (cheapRate g.vertex (roles.2.1 i e).2).symm)
    (fun i e => Std.le_of_eq (cheapRate g.vertex (roles.2.2.1 i e).2).symm)
    (per := if once then 2*p.T else 0) (fun i hi => by
      cases e : once with
      | true =>
        have un : (mark i).kind=.ordinary ∨ (mark i).kind=.flat := by
          cases k : (mark i).kind <;> simp only [e,k,takeKind] at hi ⊢ <;> grind only
        exact pairMiss (roles.2.2.2.2 e i un) ⟨(roles.1 _).1,(roles.1 _).1,(roles.1 _).1⟩
          (prices g.vertex _).1 (pairFloor g.vertex (pairs i).1).2.1
          (pairFloor g.vertex (pairs i).2.1).2.1 (pairFloor g.vertex (pairs i).2.2).2.1
      | false =>
        have nnv (x : X) : 0≤missW W (o.r p) x :=
          nn (by have := (roles.1 x).2; grind only) (prices g.vertex x).1
        have := nnv (mark i).i; have := nnv (mark i).j; have := nnv (mark i).l
        dsimp only [Mark.total,Bool.false_eq_true,ite_false]; grind only)
  cases once with
  | false =>
    simp only [keptMass,Bool.false_eq_true,ite_false,Formula.r088,Field.div_eq_mul_inv,State.N,State.A] at *
    grind only
  | true =>
    have en := noCenters rfl
    simp only [en,keptMass,ite_true,Formula.r088,Field.div_eq_mul_inv,State.N,State.A] at *
    grind only

private theorem vanishes {a b k : F} (kp : 0≤k) (near : ∀ ε : F, 0<ε → a≤b+k*ε) : a≤b :=
  Std.not_lt.mp fun neg => by
    have pos : 0<k+1 := by grind only
    let ε := (a-b)/(k+1)
    have id : ε*(k+1)=a-b := cancel _ pos
    have ep : 0<ε := Std.not_le.mp fun le => by have := mulL le (Std.le_of_lt pos); grind only
    have := near ε ep; grind only

/-- The four ordinary roles are sampled at each accuracy; the limiting
bottom spoke need not be attained by an occupied pair. -/
private theorem oneSlot {W f : X → F} {z : Mark X} {d : F}
    (range : ∀ x, W x≤1) (pos : ∀ x, 0≤f x) (floor : ∀ x, x=z.i ∨ x=z.j ∨ x=z.l → d≤f x)
    (slot : ∃ x, (x=z.i ∨ x=z.j ∨ x=z.l) ∧ W x=0) : d≤z.total (missW W f) := by
  have nnv (x : X) := nn (show 0≤1-W x by have := range x; grind only) (pos x)
  have := nnv z.i; have := nnv z.j; have := nnv z.l
  obtain ⟨x,side,miss⟩ := slot; have := floor x side
  rcases side with rfl|rfl|rfl <;> dsimp [Mark.total,missW] <;> rw [miss] <;> grind only

theorem row089 (g : GraphonTests p o mark μ ν n φ pq pn paid) (marg : PaidMarginal o mark μ ν)
    (L : X → Bool) (bot : bottomRoles mark L) (once : Bool) {aj η : F}
    (bn : 0≤p.b/p.q)
    (near : ∀ ε : F, 0<ε → ∃ (W : X → F) (v lost cost : F),
      WingProbe mark ν W (outside L (invPrice p o)) 2 4 cost lost ∧ BridgeRoles p o mark W once ∧
      v≤aj+ε ∧ lost≤η ∧ μ.has W p.t ∧
      μ.has (onBottom L (fun x => 1-W x)) ((p.b/p.q)*(1-v)) ∧
      Measured μ (fun x => o.price x*missW W (outside L (invPrice p o)) x)) :
    0 ≤ Formula.r089 p.t (p.b+n) p.A (p.b/p.q) aj p.Q η (keptMass p n φ once) p.q := by
  let l := keptMass p n φ once
  have sg := g.vertex.interior.signs
  have cp (x : X) : 0<clippedPrice p o x ∧ o.price x≤clippedPrice p o x ∧ clippedPrice p o x≤p.q := by
    have := g.vertex.price x; have := g.vertex.interior.half; have := sg.1
    unfold clippedPrice; split <;> dsimp [State.A] at * <;> grind only
  have inv (x : X) : 0≤invPrice p o x := Std.not_lt.mp fun nlt => by
    have := OrderedRing.mul_lt_mul_of_pos_right nlt (cp x).1; have := cancel 1 (cp x).1
    dsimp [invPrice] at *; grind only
  have ge (x : X) : 1/p.q≤invPrice p o x := Std.not_lt.mp fun neg => by
    have := mulL (cp x).2.2 (inv x); have := cancel 1 (cp x).1; have := cancel 1 sg.2.1
    have := OrderedRing.mul_lt_mul_of_pos_right neg sg.2.1; dsimp [invPrice] at *; grind only
  have positive (x : X) : 0≤outside L (invPrice p o) x := by unfold outside; split <;> first | exact inv _ | grind only
  have h := vanishes (a := (p.b+n)/p.A+(p.b/p.q)*(1-aj)+4*p.Q-2*η+l/p.q)
    (b := 1-p.t) bn (fun ε ep => by
      obtain ⟨W,v,d,c,wing,roles,close,cap,ord,lb,tot,meas⟩ := near ε ep
      have budget := μ.mono (μ.plus meas lb) (μ.minus g.one ord) (fun x => by
        have := mulL (cp x).2.1 (inv x); have := cancel 1 (cp x).1
        have := mulL (show o.price x*invPrice p o x≤1 by dsimp [invPrice] at *; grind only)
          (show 0≤1-W x by have := (roles.1 x).2; grind only)
        dsimp only [missW,outside,onBottom]; split <;> grind only)
      have cheap {x : X} (out : L x=false) (ch : o.price x≤p.A) :
          1/p.A≤outside L (invPrice p o) x := by simp [outside,out,invPrice,clippedPrice,ch]
      have pack := bridgePacking g roles wing (marg _ _ meas) positive
        (fun i e => cheap (bot i).2.1 (roles.2.1 i e).2) (fun i e => cheap (bot i).1 (roles.2.2.1 i e).2)
        (per := 1/p.q) (fun i hi => by
          have nm : (mark i).kind≠.mixed := by intro e; rw [e] at hi; dsimp [takeKind] at hi; grind only
          have ol : L (mark i).l=false := by have := (bot i).2.2; cases e : L (mark i).l <;> grind only
          apply oneSlot (fun x => (roles.1 x).2) positive _ (roles.2.2.2.1 i hi)
          intro x hx
          have out : L x=false := by rcases hx with rfl|rfl|rfl <;> first | exact (bot i).1 | exact (bot i).2.1 | exact ol
          simp only [outside,out,Bool.false_eq_true,ite_false]; exact ge x)
      have := mulL close bn; dsimp only [l]; simp only [Field.div_eq_mul_inv] at *; grind only)
  dsimp [Formula.r089]; grind only

theorem row090 (g : GraphonTests p o mark μ ν n φ pq pn paid) (marg : PaidMarginal o mark μ ν)
    (W : X → F) (once : Bool) (roles : BridgeRoles p o mark W once) {lost cost η : F}
    (wing : WingProbe mark ν W (fun _ => 1) 1 2 cost lost) (cap : lost≤η)
    (paidRow : μ.has (fun x => o.price x*W x) (p.t-p.c)) :
    0 ≤ Formula.r090 p.s p.t p.c (p.b+n) p.Q η (keptMass p n φ once) := by
  have total := marg (missW W (fun _ => 1)) _
    (renameT (μ.minus g.price paidRow) (fun i => by dsimp [missW]; grind only) rfl)
  have := bridgePacking g roles wing total (fun _ => by grind only) (anchor := 1)
    (fun _ _ => Std.le_refl _) (fun _ _ => Std.le_refl _) (per := 1) (fun i h =>
      oneSlot (fun x => (roles.1 x).2) (fun _ => by grind only) (fun _ _ => Std.le_refl _) (roles.2.2.2.1 i h))
  dsimp [Formula.r090]; grind only

/-- Uncovered and fully covered marks are alternative payments, never two
independently chosen minima. `h,j` are actual probe rows at the same accuracy. -/
def ForkProbes (p : State F) (o : Observables X F) (mark : I → Mark X) (μ : TestIntegral X F)
    (W : X → X → F) (L : X → Bool) (ah aj : F) : Prop :=
  ∀ ε : F, 0<ε → ∃ (H J : X) (u v : F), let h := W H; let j := W J
    0<W H J ∧ o.deg H=p.D ∧ o.deg J=p.t ∧
    0≤u ∧ u≤1 ∧ 0≤v ∧ v≤1 ∧ ah-ε≤u ∧ u≤ah+ε ∧ aj-ε≤v ∧ v≤aj+ε ∧
    μ.has (fun x => o.price x*h x) (p.D-p.c) ∧ μ.has (fun x => o.price x*j x) (p.t-p.c) ∧
    μ.has (onBottom L (fun x => o.price x*h x)) (p.b*u) ∧
    μ.has (onBottom L (fun x => o.price x*j x)) (p.b*v) ∧
    (∀ x, 0≤offGap L h j x) ∧
    ∀ i, let z := mark i; let f := o.bottom; let gap := offGap L h j
         (z.kind=.mixed → u+v-ε≤f z.i+f z.j) ∧
         (z.kind=.wing → u-ε≤f z.i ∨ gap z.i=1) ∧
         (z.kind=.center ∨ z.kind=.ordinary →
           ∃ x, (x=z.i ∨ x=z.j ∨ x=z.l) ∧ (v-ε≤f x ∨ gap x=1))

theorem row109 (g : GraphonTests p o mark μ ν n φ pq pn paid) (marg : PaidMarginal o mark μ ν)
    (W : X → X → F) (L : X → Bool) (bp : μ.has (onBottom L o.price) p.b) {ah aj : F}
    (probes : ForkProbes p o mark μ W L ah aj) :
    0 ≤ Formula.r109 (p.m-p.c) p.b p.e p.Q ah p.w φ aj := by
  have qn := (wingRows g).1; have aux := markedAuxiliaryBounds g
  have wn : 0≤p.w-φ := by grind only
  have bn := ν.mono g.zero g.mixed (fun i => by cases (mark i).kind <;> dsimp [Kind.b] <;> grind only)
  have lim := vanishes (a := p.b+p.e+p.Q*ah+(p.w-φ)*aj) (b := p.m-p.c)
    (k := p.b+2*p.Q+2*(p.w-φ)) (by grind only) (fun ε ep => by
      obtain ⟨H,J,u,v,_occ,_hd,_jd,un,uu,vn,vu,hu,_hu',hv,_hv',ht,jt,bh,bj,off,slots⟩ := probes ε ep
      let h := W H; let j := W J
      have gap : μ.has (fun x => o.price x*offGap L h j x) (p.b*(u+v-1)-p.e) :=
        renameT (μ.minus (μ.minus (μ.minus g.price ht) jt) (μ.minus (μ.minus bp bh) bj))
          (fun x => by cases e : L x <;> simp only [onBottom,offGap,e,Bool.false_eq_true,ite_true,ite_false]
                          <;> grind only) (by dsimp [State.e,State.D,State.t,State.c,State.β]; grind only)
      have pay := marg (fun x => o.bottom x+offGap L h j x) _
        (renameT (μ.plus g.paidBottom gap) (fun _ => by grind only) rfl)
      have bill := ν.mono (billTest g (u+v-ε) (u-ε) (v-ε) 0 (-(v-ε)) 0 0) pay (fun i => by
        let z := mark i
        have nnf (x : X) := (g.vertex.bottom x).1
        have a := nnf z.i; have b := nnf z.j; have c := nnf z.l
        have aa := off z.i; have bb := off z.j; have cc := off z.l
        have col := slots i
        cases e : (mark i).kind with
        | mixed | wing | flat =>
          dsimp only [z] at *
          simp only [atMark,Remaining.bill,Mark.total,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]
          first | (have := col.1 e; grind only) | (have := col.2.1 e; grind only) | grind only
        | center | ordinary =>
          obtain ⟨x,slot,cost⟩ := col.2.2 (by first | exact Or.inl e | exact Or.inr e)
          dsimp only [z] at *
          simp only [atMark,Remaining.bill,Mark.total,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ]
          rcases slot with rfl|rfl|rfl <;> grind only)
      have := mulL hu qn; have := mulL hv wn
      dsimp only [Remaining.bill] at bill; grind only)
  dsimp [Formula.r109]; grind only

/- Write the signed demand as P−N with P=H+J_b+U₊, N=L_b+U₋.
These are incidences, not masses of a putative positive signed measure. -/
def upperW (a b Q w φ de η : F) := a*(w-φ)+b*(2*w+φ)+Q*(2*w+de+η)
def basePQ (p : State F) := p.a*(2*p.a-p.D+p.c)-p.b*p.F

private def omega (z : Mark X) (f : X → F) := z.kind.w*z.total f
private def offCenter (z : Mark X) (f : X → F) := omega z f-z.kind.n*f z.i
private def plusHits (z : Mark X) (h : X → F) :=
  (z.kind.b+z.kind.Q)*h z.i+z.kind.b*h z.j+z.kind.Q*h z.j

def SignedSection (p : State F) (mark : I → Mark X) (ν : TestIntegral I F)
    (W : X → X → F) (hit : X → F) (φ de η pq posInc L V core : F) : Prop :=
  (∀ x y, 0≤W x y ∧ W x y≤1) ∧
  (∀ x, ν.has (fun i => omega (mark i) (W x)) (hit x)) ∧
  ν.has (fun i => plusHits (mark i) hit) posInc ∧
  ν.has (fun i => (mark i).kind.b*hit (mark i).l) L ∧
  ν.has (fun i => (mark i).kind.Q*hit (mark i).l) V ∧
  (∀ i, (mark i).kind=.mixed ∨ (mark i).kind=.wing → hit (mark i).i≤p.w-φ) ∧
  (∀ i, (mark i).kind=.mixed → hit (mark i).j≤2*p.w+φ) ∧
  (∀ i, (mark i).kind=.wing → hit (mark i).j≤2*p.w+de+η) ∧
  p.a*(p.D-p.c)+p.b*p.F+pq=core+posInc-L-V ∧ core≤2*p.a*p.a

private theorem signedBounds (g : GraphonTests p o mark μ ν n φ pq pn paid)
    {W : X → X → F} {hit : X → F} {η posInc L V core : F}
    (s : SignedSection p mark ν W hit φ (p.w-n) η pq posInc L V core) :
    posInc≤upperW p.a p.b p.Q p.w φ (p.w-n) η ∧ 0≤V := by
  obtain ⟨unit,row,ht,_lt,vt,top,bridge,wing,_decomp,_square⟩ := s
  have hitn (x : X) := ν.mono g.zero (row x) (fun i => by
    have a := (unit x (mark i).i).1; have b := (unit x (mark i).j).1; have c := (unit x (mark i).l).1
    dsimp only [omega,Mark.total]; cases (mark i).kind <;> dsimp [Kind.w] <;> grind only)
  have h := ν.mono ht (billTest g ((p.w-φ)+(2*p.w+φ)) ((p.w-φ)+(2*p.w+(p.w-n)+η)) 0 0 0 0 0)
    (fun i => by
      cases e : (mark i).kind with
      | mixed | wing =>
        have a := top i (by first | exact Or.inl e | exact Or.inr e)
        first | have b := bridge i e; simp only [plusHits,atMark,bill,e,Kind.b,Kind.Q]; grind only
              | have b := wing i e; simp only [plusHits,atMark,bill,e,Kind.b,Kind.Q]; grind only
      | _ => simp only [plusHits,atMark,bill,e,Kind.b,Kind.Q]; grind only)
  exact ⟨by dsimp [bill,upperW,State.Q,State.a] at *; grind only,
    ν.mono g.zero vt (fun i => by have := hitn (mark i).l; cases (mark i).kind <;> dsimp [Kind.Q] <;> grind only)⟩

theorem row122 (g : GraphonTests p o mark μ ν n φ pq pn paid)
    {W : X → X → F} {hit : X → F} {P L V core η lj centerPaid : F}
    (s : SignedSection p mark ν W hit φ (p.w-n) η pq P L V core)
    (spoke : ν.has (fun i => (mark i).kind.n*o.bottom (mark i).i) centerPaid)
    (floor : ∀ i, (mark i).kind=.center → lj≤o.bottom (mark i).i) (subrole : p.b*centerPaid≤L) :
    0 ≤ Formula.r122 (basePQ p) (upperW p.a p.b p.Q p.w φ (p.w-n) η) p.b n lj pq := by
  have bounds := signedBounds g s
  have bn := ν.mono g.zero g.mixed (fun i => by cases (mark i).kind <;> dsimp [Kind.b] <;> grind only)
  have h := ν.mono (ν.times lj g.center) spoke (fun i => by
    cases e : (mark i).kind <;> dsimp [Kind.n] <;> first | (have := floor i e; grind only) | grind only)
  have := mulL h bn; obtain ⟨_,_,_,_,_,_,_,_,decomp,base⟩ := s
  dsimp [Formula.r122,basePQ]; grind only

theorem row123 (g : GraphonTests p o mark μ ν n φ pq pn paid)
    {W : X → X → F} {hit restHit : X → F} {P L V core η cross rest self paidΩ : F}
    (s : SignedSection p mark ν W hit φ (p.w-n) η pq P L V core)
    (partition : paidΩ=P+L+V+self)
    (stationary : paidΩ=p.w*(p.β-3*p.c))
    (independent : self=cross+cross+rest)
    (crossTest : ν.has (fun i => (mark i).kind.n*hit (mark i).i) cross)
    (centerRow : ∀ i, (mark i).kind=.center → hit (mark i).i≤2*p.w+φ)
    (restRows : ∀ x, ν.has (fun i => offCenter (mark i) (W x)) (restHit x))
    (restTest : ν.has (fun i => offCenter (mark i) restHit) rest) :
    0 ≤ Formula.r123 (basePQ p) (upperW p.a p.b p.Q p.w φ (p.w-n) η) p.w p.β p.c n φ pq := by
  have bounds := signedBounds g s
  obtain ⟨unit,_,_,_,_,_,_,_,decomp,base⟩ := s
  have crossCap := ν.mono crossTest (ν.times (2*p.w+φ) g.center) (fun i => by
    cases e : (mark i).kind <;> dsimp [Kind.n] <;> first | (have := centerRow i e; grind only) | grind only)
  have restBound (f : X → F) (val k : F) (t : ν.has (fun i => offCenter (mark i) f) val)
      (cap : ∀ x, f x≤k) : val≤(3*p.w-n)*k := by
    have h := ν.mono t (ν.times k (ν.minus (ν.times 3 g.neither) g.center)) (fun i => by
      have a := cap (mark i).i; have b := cap (mark i).j; have c := cap (mark i).l
      dsimp only [offCenter,omega,Mark.total]
      cases (mark i).kind <;> dsimp [Kind.w,Kind.n] <;> grind only)
    grind only
  have rowCap (x : X) := restBound _ _ 1 (restRows x) (fun y => (unit x y).2)
  have := restBound _ _ (3*p.w-n) restTest (fun x => by have := rowCap x; grind only)
  dsimp [Formula.r123,basePQ]; grind only

abbrev CenterIx (mark : I → Mark X) := {i : I // (mark i).kind=.center}

open Classical in
private def midpoint (o : Observables X F) (z : Mark X) : Bool := decide (o.deg z.j=o.deg z.l)

/-- Fubini for the unnormalized bridge miss, a common tied square, and
disjoint bridge neighborhoods on occupied pairs with a strict upper end. -/
def CenterSquareTests (p : State F) (o : Observables X F) (mark : I → Mark X)
    (τ : TestIntegral (CenterIx mark × CenterIx mark) F) (W : X → X → F) (d : X → F)
    (n plus sq mid : F) : Prop :=
  (∀ x y, 0≤W x y ∧ W x y≤1) ∧ (∀ x, 0≤d x) ∧
  τ.has (fun ij => let z := mark ij.1.val; let y := mark ij.2.val; W z.j y.j-W z.l y.l) sq ∧
  τ.has (fun ij => let z := mark ij.1.val; let y := mark ij.2.val; d z.j+d y.j) (2*n*plus) ∧
  τ.has (fun ij => let z := mark ij.1.val; let y := mark ij.2.val;
    if midpoint o z && midpoint o y then W z.j y.j else 0) mid ∧
  τ.has (fun ij => let z := mark ij.1.val; let y := mark ij.2.val;
    if midpoint o z && midpoint o y then W z.l y.l else 0) mid ∧
  ∀ i j : CenterIx mark, let z := mark i.val; let y := mark j.val
    (midpoint o z && midpoint o y)=false → 0<W z.j y.j → p.b+n≤d z.j+d y.j

private theorem centerSquare {τ : TestIntegral (CenterIx mark × CenterIx mark) F}
    {W : X → X → F} {d : X → F} {plus sq mid : F} (bp : 0<p.b+n)
    (s : CenterSquareTests p o mark τ W d n plus sq mid) :
    sq≤(2*n/(p.b+n))*plus := by
  obtain ⟨unit,dn,sc,dc,uc,lc,sep⟩ := s
  have h := τ.mono (τ.times (p.b+n) sc) (τ.plus dc (τ.times (p.b+n) (τ.minus uc lc))) (fun ij => by
    let z := mark ij.1.val; let y := mark ij.2.val
    change (p.b+n)*(W z.j y.j-W z.l y.l)≤d z.j+d y.j+(p.b+n)*
      ((if midpoint o z && midpoint o y then W z.j y.j else 0)-
      (if midpoint o z && midpoint o y then W z.l y.l else 0))
    have a := dn z.j; have b := dn y.j
    cases e : midpoint o z && midpoint o y with
    | true => simp only [ite_true]; grind only
    | false =>
      have lower := nn (Std.le_of_lt bp) (unit z.l y.l).1
      have upper := mulL (unit z.j y.j).2 (Std.le_of_lt bp)
      simp only [Bool.false_eq_true,ite_false]
      by_cases occ : 0<W z.j y.j
      · have := sep ij.1 ij.2 e occ; grind only
      · have eq : W z.j y.j=0 := by have := (unit z.j y.j).1; grind only
        rw [eq]; grind only)
  have id := congrArg (· * plus) (cancel (2*n) bp)
  exact Std.not_lt.mp (fun neg => by have := OrderedRing.mul_lt_mul_of_pos_left neg bp; grind only)

private def topR (z : Mark X) (f : X → F) := (z.kind.b+z.kind.Q)*f z.i
private def topU (z : Mark X) (f : X → F) := (z.kind.b+z.kind.Q)*f z.j
private def topL (z : Mark X) (f : X → F) := (z.kind.b+z.kind.Q)*f z.l
private def cenR (z : Mark X) (f : X → F) := z.kind.n*f z.i
private def cenU (z : Mark X) (f : X → F) := z.kind.n*f z.j
private def cenL (z : Mark X) (f : X → F) := z.kind.n*f z.l
private def uncR (z : Mark X) (f : X → F) := (z.kind.w-z.kind.n)*z.total f
private def bracket (W : X → X → F) (r s : Mark X → (X → F) → F) (z y : Mark X) :=
  r z (fun x => s y (W x))

def JointBlocks (mark : I → Mark X) (τ : TestIntegral (I × I) F) (W : X → X → F)
    (t₁ t₂ t₃ t₄ : F) : Prop :=
  τ.has (fun ij => let h := fun r s => bracket W r s (mark ij.1) (mark ij.2)
    h topR cenR+2*h topR cenU) t₁ ∧
  τ.has (fun ij => let h := fun r s => bracket W r s (mark ij.1) (mark ij.2)
    2*h topU cenU-2*h topL cenL) t₂ ∧
  τ.has (fun ij => let h := fun r s => bracket W r s (mark ij.1) (mark ij.2)
    h topU cenR-h topL cenR) t₃ ∧
  τ.has (fun ij => let h := fun r s => bracket W r s (mark ij.1) (mark ij.2)
    h topR uncR+h topU uncR-h topL uncR+h cenU uncR-h cenL uncR) t₄

theorem row126 {η lj hp jp jrow plusB plusC minusC minusB t₁ t₂ t₃ t₄ sq mid core : F}
    {τ : TestIntegral (CenterIx mark × CenterIx mark) F} {full : TestIntegral (I × I) F}
    {W : X → X → F} {d : X → F}
    (_blocks : JointBlocks mark full W t₁ t₂ t₃ t₄)
    (squareTests : CenterSquareTests p o mark τ W d n (plusB+plusC) sq mid)
    (_missRows : ∀ x, ν.has (fun i => (mark i).kind.b*(1-W x (mark i).j)+
      (mark i).kind.n*(1-W x (mark i).i)) (d x))
    (mass : 0≤n ∧ 0<p.b+n ∧ n≤p.b+n) (bn : 0≤p.b)
    (miss : 0≤plusB ∧ 0≤plusC ∧ 0≤minusB)
    (paid : hp+jp≤p.m-p.c)
    (bridge : plusB+plusC+minusB+minusC≤p.b*jp-(p.b+n)*(jrow-η))
    (expansion : pq+pn+p.b*p.F=core+t₁+t₂+t₃+t₄+(minusC-plusC)+sq)
    (base : core≤p.a*(2*p.a-p.D+p.c)) (top : t₁≤p.a*n+2*η*n)
    (cross : t₂≤2*p.a*n-2*plusB) (center : t₃≤n*(η-p.b*lj))
    (unc : t₄≤3*(p.a+n)*(p.w-n)) :
    0 ≤ Formula.r126 p.a p.s p.α p.w p.b p.F n η lj (p.w-n)
      (p.b*(p.m-p.c-hp)-(p.b+n)*(jrow-η)) (pq+pn) := by
  have den := cancel (2*n) mass.2.1
  have := centerSquare mass.2.1 squareTests
  have le : 2*n/(p.b+n)≤2 := Std.not_lt.mp fun neg => by
    have := OrderedRing.mul_lt_mul_of_pos_right neg mass.2.1; grind only
  have := mulL le (show 0≤plusB+plusC by grind only); have := mulL paid bn
  dsimp [Formula.r126,State.a,State.α] at *; grind only

/-- `τ` is the product of strict upper ends with all upper ends, not a
product of two strict marginals. The two midpoint marginals need not be
pointwise ordered. `d` is the unnormalized missing bridge mass. -/
private theorem strictProduct {Y Z : Type} (σ : TestIntegral Y F) (τ : TestIntegral (Y × Z) F)
    (degree f row d₁ : Y → F) (d₂ : Z → F) (W : Y × Z → F)
    {n B pMid pm b rb rj pn strict fStrict uv dStrict nplus : F}
    (mass : 0≤strict ∧ strict≤n) (sign : 0≤pm ∧ 0≤b ∧ 0≤B ∧ 0≤nplus)
    (one : σ.has (fun _ => 1) strict) (width : σ.has (fun x => 2*(degree x-pMid)) pn)
    (spoke : σ.has f fStrict) (offAnchor : fStrict≤rb) (selfRow : σ.has row uv)
    (localRow : ∀ x, degree x-pMid≤pm+b*f x+row x)
    (productRow : τ.has W uv) (first : τ.has (fun xy => d₁ xy.1) (n*dStrict))
    (second : τ.has (fun xy => d₂ xy.2) (strict*nplus))
    (disjoint : ∀ x y, B*W (x,y)≤d₁ x+d₂ y) (subrole : dStrict≤nplus) (cap : nplus≤rj) :
    0 ≤ Formula.r142 n rj B pn pm b rb := by
  have h := σ.mono width (σ.times 2 (σ.plus (σ.plus (σ.times pm one) (σ.times b spoke)) selfRow))
    (fun x => by have := localRow x; grind only)
  have cross := τ.mono (τ.times B productRow) (τ.plus first second) (fun xy => disjoint xy.1 xy.2)
  have nz : 0≤n := by grind only
  have := mulL subrole nz; have := mulL mass.2 sign.2.2.2; have := mulL cap nz
  have := mulL mass.2 sign.1; have := mulL offAnchor sign.2.1
  have := mulL (show pn≤2*(n*pm+b*rb+uv) by grind only) sign.2.2.1
  dsimp [Formula.r142]; grind only

open Classical in
def strictUpper (o : Observables X F) (z : Mark X) (f : X → F) : F :=
  if z.kind=.center ∧ o.deg z.l<o.deg z.j then f z.j else 0

def centerPM (p : State F) (n η : F) :=
  pos (p.c+η+(p.b+n)+2*p.Q+3*(p.w-n)+n-(p.D+p.m)/2)

theorem row142 (g : GraphonTests p o mark μ ν n φ pq pn paid) {Y Z : Type}
    (σ : TestIntegral Y F) (τ : TestIntegral (Y × Z) F) (site : Y → X) (upper : Z → X)
    (W : X → X → F) (jHit : X → F) (topHit qHit uncHit lowerHit upperHit : Y → F)
    {η hp jp jrow miss strict fStrict uv dStrict nplus nminus : F}
    (push : ∀ f : X → F, ∀ v, ν.has (fun i => strictUpper o (mark i) f) v →
      σ.has (fun y => f (site y)) v)
    (mass : ν.has (fun i => strictUpper o (mark i) (fun _ => 1)) strict)
    (spoke : σ.has (fun y => o.bottom (site y)) fStrict) (offAnchor : hp+jp+fStrict≤p.m-p.c)
    (selfRow : σ.has upperHit uv)
    (row : ∀ i, o.deg (site i)=p.c+topHit i+jHit (site i)+p.b*o.bottom (site i)+qHit i+
        uncHit i+lowerHit i+upperHit i ∧ topHit i≤η ∧ qHit i≤2*p.Q ∧
        uncHit i≤3*(p.w-n) ∧ lowerHit i≤n)
    (jCap : ∀ x, jHit x≤p.b+n)
    (productRow : τ.has (fun xy => W (site xy.1) (upper xy.2)) uv)
    (first : τ.has (fun xy => p.b+n-jHit (site xy.1)) (n*dStrict))
    (second : τ.has (fun xy => p.b+n-jHit (upper xy.2)) (strict*nplus))
    (unit : ∀ x y, 0≤W (site x) (upper y) ∧ W (site x) (upper y)≤1)
    (occupied : ∀ x y, 0<W (site x) (upper y) → jHit (site x)+jHit (upper y)≤p.b+n)
    (subrole : 0≤nplus ∧ dStrict≤nplus ∧ 0≤nminus)
    (joint : nplus+nminus≤p.b*jp-(p.b+n)*(jrow-miss)) :
    0 ≤ Formula.r142 n (p.b*jp-(p.b+n)*(jrow-miss)) (p.b+n) pn (centerPM p n η)
      p.b (p.m-p.c-hp-jp) := by
  have bn := ν.mono g.zero g.mixed (fun i => by cases (mark i).kind <;> dsimp [Kind.b] <;> grind only)
  have np := (markedAuxiliaryBounds g).1
  have strictPos := ν.mono g.zero mass (fun i => by unfold strictUpper; split <;> grind only)
  have strictLe := ν.mono mass g.center (fun i => by
    unfold strictUpper; split
    · next h => rw [h.1]; exact Std.le_refl _
    · cases (mark i).kind <;> dsimp [Kind.n] <;> grind only)
  have width := push (fun x => 2*(o.deg x-(p.D+p.m)/2)) pn (renameT g.centerSpread (fun i => by
    have sup := (g.marks i).support
    cases e : (mark i).kind <;> simp only [strictUpper,e,Kind.n,reduceCtorEq,true_and,false_and,ite_false,
      Semiring.zero_mul] <;> first | rfl |
      (rw [e] at sup; dsimp only [Mark.Δ]; split <;> grind only)) rfl)
  have pm : 0≤centerPM p n η := by unfold centerPM pos; split <;> grind only
  refine strictProduct σ τ (fun y => o.deg (site y)) (fun y => o.bottom (site y)) upperHit
    (fun x => p.b+n-jHit (site x)) (fun y => p.b+n-jHit (upper y))
    (fun xy => W (site xy.1) (upper xy.2)) ⟨strictPos,strictLe⟩ ⟨pm,bn,by grind only,subrole.1⟩
    (push _ _ mass) width spoke (by grind only) selfRow ?_ productRow first second ?_
    subrole.2.1 (by grind only)
  · intro x; have := row x; have := jCap (site x); unfold centerPM pos; split <;> grind only
  · intro x y; have h := unit x y; have a := jCap (site x); have b := jCap (upper y)
    by_cases occ : 0<W (site x) (upper y)
    · have := occupied x y occ; have := mulL h.2 (show 0≤p.b+n by grind only); grind only
    · rw [show W (site x) (upper y)=0 by grind only]; grind only

/- The perspective is derived by integrating supporting lines; no Jensen or
integrated reciprocal-surplus inequality is a premise. -/
def J2 (p : State F) (l : F) :=
  pos (p.T*l-K p)*pos (p.T*l-K p)/(p.q*(p.A*l+K p))
def J3 (p : State F) (l : F) := pos (p.q*l*l/(p.A*l+K p)-l)
private def perm3 (a b c : F) (x y z : F) : Prop :=
  (x=a ∧ y=b ∧ z=c) ∨ (x=a ∧ y=c ∧ z=b) ∨ (x=b ∧ y=a ∧ z=c) ∨
  (x=b ∧ y=c ∧ z=a) ∨ (x=c ∧ y=a ∧ z=b) ∨ (x=c ∧ y=b ∧ z=a)

/-- Increasing rates of the three actual slots; order is by price, not
degree. Values are measured on the designated subfamily, including flats
only in `once`. The only anchor estimate is the missed least-rate budget. -/
def ReciprocalSection (p : State F) (o : Observables X F) (mark : I → Mark X)
    (ν : TestIntegral I F) (once : Bool) (r s t : I → F) (mean u v : F) : Prop :=
  (∀ i, let z := mark i; r i≤s i ∧ s i≤t i ∧
    perm3 (o.r p z.i) (o.r p z.j) (o.r p z.l) (r i) (s i) (t i)) ∧
  ν.has (fun i => takeKind once (mark i).kind*r i) mean ∧
  ν.has (fun i => takeKind once (mark i).kind*(r i+s i-2*p.T)) u ∧
  ν.has (fun i => takeKind once (mark i).kind*(t i-p.T)) v ∧ mean≤K p

private theorem pairProduct (v : VertexLaws p o) {i j : X} (h : o.price i+o.price j≤1) :
    p.q*p.q≤(p.A+o.r p i)*(p.A+o.r p j) := by
  let a := clippedPrice p o i; let b := clippedPrice p o j
  have sg := v.interior.signs
  have hi := v.price i; have hj := v.price j; have hh := v.interior.half
  have ab : a+b≤1 := by unfold a b clippedPrice; split <;> split <;> dsimp [State.A] at * <;> grind only
  have cp (x : X) : 0<clippedPrice p o x := by unfold clippedPrice; split <;> grind only
  have eq (x : X) : (p.A+o.r p x)*clippedPrice p o x=p.q*(1-clippedPrice p o x) := by
    have r : o.r p x=p.q/clippedPrice p o x-1 := by unfold Observables.r rate clippedPrice; split <;> rfl
    have := cancel p.q (cp x); rw [r]; dsimp [State.A]; grind only
  have e : ((p.A+o.r p i)*clippedPrice p o i)*((p.A+o.r p j)*clippedPrice p o j) =
      (p.q*(1-clippedPrice p o i))*(p.q*(1-clippedPrice p o j)) := by rw [eq i,eq j]
  have := mulL ab (nn (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.2.1))
  apply Std.not_lt.mp; intro neg
  have := OrderedRing.mul_lt_mul_of_pos_right neg (OrderedRing.mul_pos (cp i) (cp j))
  dsimp only [a,b] at *; grind only

private theorem permFacts {a b c r s t T A q : F} (order : r≤s ∧ s≤t)
    (pm : perm3 a b c r s t) (positive : 0≤a ∧ 0≤b ∧ 0≤c)
    (floors : 2*T≤a+b ∧ 2*T≤a+c ∧ 2*T≤b+c)
    (prod : q*q≤(A+a)*(A+b) ∧ q*q≤(A+a)*(A+c) ∧ q*q≤(A+b)*(A+c)) :
    0≤r ∧ 2*T≤r+s ∧ T≤t ∧ q*q≤(A+r)*(A+s) ∧ q*q≤(A+r)*(A+t) ∧
    r+s≤a+b ∧ r+s≤a+c ∧ r+s≤b+c ∧ r+s+t=a+b+c := by
  unfold perm3 at pm
  rcases pm with h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> grind only

private theorem tangentPoint {A q T r s t z : F} (ap : 0<A) (aq : A+T=q)
    (rn : 0≤r) (pr : q*q≤(A+r)*(A+s)) (pr' : q*q≤(A+r)*(A+t)) :
    2*z*(T-r)-z*z*(A+r) ≤ r+s-2*T ∧ q*q*(2*z-z*z*(A+r))-q ≤ t-T := by
  have d : 0<A+r := by grind only
  have := square ((T-r)-z*(A+r))
  have := nn (square q) (square (1-z*(A+r)))
  have eq := congrArg (fun x => x*x) aq
  have scaled := congrArg ((A+r) * ·) aq
  constructor <;> apply Std.not_lt.mp <;> intro neg <;>
    have := OrderedRing.mul_lt_mul_of_pos_right neg d <;> grind only

private theorem sortedFacts (g : GraphonTests p o mark μ ν n φ pq pn paid) (pairs : PairPrices o mark)
    {once : Bool} {r s t : I → F} {mean u v : F} (sec : ReciprocalSection p o mark ν once r s t mean u v)
    (i : I) :
    let z := mark i
    0≤r i ∧ 2*p.T≤r i+s i ∧ p.T≤t i ∧
    p.q*p.q≤(p.A+r i)*(p.A+s i) ∧ p.q*p.q≤(p.A+r i)*(p.A+t i) ∧
    r i+s i≤o.r p z.i+o.r p z.j ∧ r i+s i≤o.r p z.i+o.r p z.l ∧
    r i+s i≤o.r p z.j+o.r p z.l ∧ r i+s i+t i=z.total (o.r p) := by
  have h := pairs i; have o := sec.1 i
  exact permFacts ⟨o.1,o.2.1⟩ o.2.2 ⟨(prices g.vertex _).1,(prices g.vertex _).1,(prices g.vertex _).1⟩
    ⟨(pairFloor g.vertex h.1).2.1,(pairFloor g.vertex h.2.1).2.1,(pairFloor g.vertex h.2.2).2.1⟩
    ⟨pairProduct g.vertex h.1,pairProduct g.vertex h.2.1,pairProduct g.vertex h.2.2⟩

private theorem perspective (g : GraphonTests p o mark μ ν n φ pq pn paid) (pairs : PairPrices o mark)
    {once : Bool} {r s t : I → F} {mean u v : F} (sec : ReciprocalSection p o mark ν once r s t mean u v) :
    p.q*J2 p (keptMass p n φ once)≤u ∧ p.q*J3 p (keptMass p n φ once)≤v := by
  let l := keptMass p n φ once; let d := p.A*l+K p; let a := p.T*l-K p
  have sg := g.vertex.interior.signs
  have qt : p.A+p.T=p.q := by dsimp [State.A,State.T]; grind only
  have hMass := keptTest g once
  have nz (i : I) : 0≤(takeKind once (mark i).kind : F) := by
    cases once <;> cases (mark i).kind <;> dsimp [takeKind] <;> grind only
  have ln : 0≤l := ν.mono g.zero hMass nz
  have sn (i : I) := sortedFacts g pairs sec i
  obtain ⟨_,mr,mu,mv,cap⟩ := sec
  have mn := ν.mono g.zero mr (fun i => nn (nz i) (sn i).1)
  have un := ν.mono g.zero mu (fun i => nn (nz i) (by have := (sn i).2.1; grind only))
  have vn := ν.mono g.zero mv (fun i => nn (nz i) (by have := (sn i).2.2.1; grind only))
  have per (i : I) (z : F) := tangentPoint (z := z) sg.1 qt (sn i).1 (sn i).2.2.2.1 (sn i).2.2.2.2.1
  have bound (z : F) (zn : 0≤z) :
      2*z*a-z*z*d≤u ∧ p.q*p.q*(2*z*l-z*z*d)-p.q*l≤v := by
    have ua := ν.mono (ν.minus (ν.times (2*z) (ν.minus (ν.times p.T hMass) mr))
      (ν.times (z*z) (ν.plus (ν.times p.A hMass) mr))) mu (fun i => by
        have := mulL (per i z).1 (nz i); grind only)
    have va := ν.mono (ν.minus (ν.times (p.q*p.q) (ν.minus (ν.times (2*z) hMass)
      (ν.times (z*z) (ν.plus (ν.times p.A hMass) mr)))) (ν.times p.q hMass)) mv (fun i => by
        have := mulL (per i z).2 (nz i); grind only)
    have := mulL cap zn; have := mulL cap (square z); have := mulL cap (nn (square p.q) (square z))
    dsimp only [a,d,l] at *; grind only
  change p.q*(pos a*pos a/(p.q*d))≤u ∧ p.q*pos (p.q*l*l/d-l)≤v
  have dn : 0≤d := by have := nn (Std.le_of_lt sg.1) ln; dsimp [d]; grind only
  by_cases dp : 0<d
  · have divNN {x : F} (h : 0≤x) : 0≤x/d := Std.not_lt.mp fun nlt => by
      have := OrderedRing.mul_lt_mul_of_pos_right nlt dp; have := cancel x dp; grind only
    constructor
    · by_cases an : 0≤a
      · simp only [pos,an,ite_true]
        let z := a/d
        have zt : z*d=a := cancel a dp
        have hu := (bound z (divNN an)).1
        have eq := congrArg (z * ·) zt
        have := cancel (a*a) (OrderedRing.mul_pos sg.2.1 dp)
        have := mulL (show z*a≤u by grind only) (Std.le_of_lt dp)
        have := congrArg (a * ·) zt
        apply Std.not_lt.mp; intro neg; have := OrderedRing.mul_lt_mul_of_pos_right neg dp; grind only
      · simp only [pos,an,ite_false,Field.div_eq_mul_inv,Semiring.zero_mul,Semiring.mul_zero]; exact un
    · by_cases an : 0≤p.q*l*l/d-l
      · simp only [pos,an,ite_true]
        let z := l/d
        have zt : z*d=l := cancel l dp
        have hv := (bound z (divNN ln)).2
        have eq := congrArg (fun x => p.q*p.q*z*x) zt
        have := mulL (show p.q*p.q*z*l-p.q*l≤v by grind only) (Std.le_of_lt dp)
        have := congrArg (fun x => p.q*p.q*l*x) zt
        have := congrArg (p.q * ·) (cancel (p.q*l*l) dp)
        apply Std.not_lt.mp; intro neg; have := OrderedRing.mul_lt_mul_of_pos_right neg dp; grind only
      · simp only [pos,an,ite_false,Semiring.mul_zero]; exact vn
  · have dz : d=0 := by grind only
    have lz : l=0 := by
      apply Std.le_antisymm _ ln; apply Std.not_lt.mp; intro lp
      have := OrderedRing.mul_pos sg.1 lp; dsimp [d] at dz; grind only
    have az : a=0 := by dsimp [d] at dz; dsimp [a]; rw [lz] at dz ⊢; grind only
    rw [dz,lz,az]; simp only [pos,Std.le_refl,ite_true,Field.div_eq_mul_inv,Semiring.mul_zero,
      Semiring.zero_mul]; grind only

theorem row164 (g : GraphonTests p o mark μ ν n φ pq pn paid) (pairs : PairPrices o mark)
    (tops : TopCheap p o mark true) (cc : ∀ i, (mark i).kind=.center → o.price (mark i).i≤p.A)
    {once : Bool} {r s t : I → F} {mean u v : F} (sec : ReciprocalSection p o mark ν once r s t mean u v) :
    0 ≤ Formula.r164 p.T p.Q p.w (p.w-n) p.E p.A (J2 p (keptMass p n φ once)) (J3 p (keptMass p n φ once)) := by
  have sg := g.vertex.interior.signs
  have j := perspective g pairs sec
  have gain := mulL (OrderedAdd.add_le_add j.1 j.2) (Std.le_of_lt sg.1)
  have h := ν.mono (ν.plus (ν.times p.q (exteriorTest g)) (ν.times p.A (ν.plus sec.2.2.1 sec.2.2.2.1)))
    (billTest g 0 (2*p.q*p.T) (3*p.q*p.T) (-p.q*p.T) 0 0 0) (fun i => by
      have sup := (g.marks i).support
      have z₁ := (prices g.vertex (mark i).i).2.2.1; have z₂ := (prices g.vertex (mark i).j).2.2.1
      have z₃ := (prices g.vertex (mark i).l).2.2.1
      have ij := (pairFloor g.vertex (pairs i).1).2.2; have il := (pairFloor g.vertex (pairs i).2.1).2.2
      have jl := (pairFloor g.vertex (pairs i).2.2).2.2
      have double := mulL jl (Std.le_of_lt sg.2.1)
      have all3 := mulL (show (mark i).total (o.G p)≤3*p.T by dsimp [Mark.total]; grind only)
        (Std.le_of_lt sg.2.1)
      have sorted := (sortedFacts g pairs sec i).2.2.2.2.2.2.2.2
      have sum := congrArg (p.A * ·) sorted
      have total := congrArg (fun x => 3*p.T*x) (show p.A+p.q=1 by dsimp [State.A]; grind only)
      have zero {x : X} (hc : o.price x≤p.A) : o.G p x=0 := by simp [Observables.G,excess,hc]
      cases e : (mark i).kind with
      | mixed =>
        rw [e] at sup
        have cap := (pairs i).2.2; rw [sup.2.2] at cap
        have hbot : o.G p (mark i).l=p.T/p.q := by
          rw [Observables.G,sup.2.2]; exact priceAtBottom sg.1 (by dsimp [State.A]; grind only)
            (by have := g.vertex.interior.half; dsimp [State.A]; grind only)
        simp only [atMark,bill,exterior,Mark.total,takeKind,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ,
          zero (tops i (Or.inl e)),zero (show o.price (mark i).j≤p.A by dsimp [State.A]; grind only),hbot]; grind only
      | wing =>
        simp only [atMark,bill,exterior,Mark.total,takeKind,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ,
          zero (tops i (Or.inr ⟨rfl,e⟩))]; grind only
      | center =>
        simp only [atMark,bill,exterior,Mark.total,takeKind,e,Kind.b,Kind.Q,Kind.w,Kind.n,Kind.φ,
          zero (cc i e)]; grind only
      | ordinary | flat =>
        cases once <;> simp only [atMark,bill,exterior,Mark.total,takeKind,e,Kind.b,Kind.Q,Kind.w,
          Kind.n,Kind.φ,Bool.false_eq_true,ite_true,ite_false] at * <;> grind only)
  dsimp only [bill] at h; dsimp only [Formula.r164]
  apply Std.not_lt.mp; intro neg; have := OrderedRing.mul_lt_mul_of_pos_left neg sg.2.1; grind only

theorem row165 (g : GraphonTests p o mark μ ν n φ pq pn paid) (marg : PaidMarginal o mark μ ν)
    (ms : MissSection p o μ low) (pairs : PairPrices o mark) (tops : TopCheap p o mark true)
    {once : Bool} {r s t : I → F} {mean u v : F} (sec : ReciprocalSection p o mark ν once r s t mean u v) :
    0 ≤ Formula.r165 p.q low p.Γ p.A (J2 p (keptMass p n φ once)) (H₀ p) p.T p.w φ p.N p.Z := by
  obtain ⟨cost,meas,bud⟩ := missFund g marg ms
  have sg := g.vertex.interior.signs
  have bound := mulL (perspective g pairs sec).1 (Std.le_of_lt sg.1)
  have h := missCount g (k := 2*p.T) (bonus := p.T) (j := 0) (u := p.T/p.A) meas sec.2.2.1
    (fun x => (prices g.vertex x).1) (fun i e => by
      rw [cheapRate g.vertex (tops i (by rcases e with e|e; exact Or.inl e; exact Or.inr ⟨rfl,e⟩))]
      exact Std.le_refl _)
    (fun i _ => nn (by have := (g.vertex.top (mark i).j).2; grind only) (prices g.vertex _).1)
    (fun i e => by rcases e with e|e <;> simp only [e,takeKind,Semiring.zero_mul])
    (fun i _ => by
      have hh := sortedFacts g pairs sec i
      cases once <;> cases (mark i).kind <;> dsimp [takeKind] <;> grind only)
    (fun i e => by
      have hh := sortedFacts g pairs sec i
      cases once <;> simp only [e,takeKind,Bool.false_eq_true,ite_false,ite_true] <;> grind only)
  have := mulL h (Std.le_of_lt sg.1); dsimp [Formula.r165,H₀]
  simp only [Field.div_eq_mul_inv] at *; grind only

/- The same five-site rational kernel and the same two positive marked atoms
supply all the tests here. No claim is made that its score is in an excluded box. -/
open Example in
private theorem rationalTest (f : Ω → Rat) : Tμ.has f (value f) :=
  ⟨fun i => f (atSite i),trivial,rfl,fun _ => rfl⟩

open Example in
example :
    GraphonTests Example.P O marks Tμ Tν 0 0 0 0 pay ∧ PaidMarginal O marks Tμ Tν ∧
    0<Example.P.b ∧ 0<Example.P.Q ∧ PairPrices O marks ∧ TopCheap Example.P O marks true ∧
    ∃ low eq ec xc xu : Rat, RawSection Example.P O marks Tμ low ∧ MomentSection Example.P O Tμ low ∧
      MissSection Example.P O Tμ low ∧ PairExcessTests Example.P O marks Tν eq ec ∧
      LeastTests Example.P O marks Tν xc xu := by
  have mixed : ∀ i, (marks i).kind=.mixed → O.deg (marks i).j=Example.P.t ∧ O.price (marks i).j≤Example.P.A := by
    intro i hi; cases i with
    | false => exact ⟨by decide +kernel,by decide +kernel⟩
    | true => contradiction
  refine ⟨graphonTests,paidMarginal,by decide +kernel,by decide +kernel,?_,?_,
    value (lowDensity Example.P O),_,_,_,_,⟨rationalTest _,⟨_,rationalTest _⟩,mixed⟩,
    ⟨rationalTest _,⟨_,rationalTest _⟩⟩,⟨rationalTest _,⟨_,rationalTest _⟩⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  · intro i; cases i <;> decide +kernel
  · intro i _; cases i <;> decide +kernel

private def rationalBottom (x : Example.Ω) : Bool :=
  match x.val with | .L => true | _ => false

open Example in
example : ForkProbes Example.P O marks Tμ W rationalBottom (edge .H .L) 1 := by
  intro ε ep
  refine ⟨atSite .H,atSite .J,edge .H .L,1,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by grind only,by grind only,by grind only,by grind only,?_,?_,?_,?_,?_,?_⟩
  · exact renameT (rationalTest _) (fun _ => rfl) (by decide +kernel)
  · exact renameT (rationalTest _) (fun _ => rfl) (by decide +kernel)
  · exact renameT (rationalTest _) (fun _ => rfl) (by decide +kernel)
  · exact renameT (rationalTest _) (fun _ => rfl) (by decide +kernel)
  · rintro ⟨i,⟨⟩⟩; cases i <;> decide +kernel
  · intro i; cases i with
    | false =>
      refine ⟨fun _ => ?_,(fun h => nomatch h),fun h => by rcases h with h|h <;> contradiction⟩
      have h : O.bottom (marks false).i+O.bottom (marks false).j=edge .H .L+1 := by decide +kernel
      grind only
    | true =>
      refine ⟨(fun h => nomatch h),fun _ => Or.inl ?_,fun h => by rcases h with h|h <;> contradiction⟩
      have h : O.bottom (marks true).i=edge .H .L := by decide +kernel
      grind only

/- A separate rational control exercises the positive perspective, not the
empty-neither face of the five-site graphon. It is a section, not a graphon. -/
private def sampleP : State Rat := ⟨0,1/10,3/4,1/20,3/100,0,1/10⟩
private def sampleO : Observables Bool Rat :=
  ⟨fun _ => 1/2,fun b => if b then 2/3 else 1/3,fun _ => 0,fun _ => 0,fun _ => False⟩
private def sampleMark (_ : Unit) : Mark Bool := ⟨.ordinary,true,false,false⟩
private def sampleν := (Moment.atoms [((),(⟨1/10,by decide +kernel⟩ : {x : Rat // 0≤x}))]).asTests

example : PairPrices sampleO sampleMark ∧
    ReciprocalSection sampleP sampleO sampleMark sampleν false (fun _ => 1/8)
      (fun _ => 5/4) (fun _ => 5/4) (1/80) (3/80) (3/40) ∧
    J2 sampleP (keptMass sampleP 0 0 false)=1/20 ∧
    J3 sampleP (keptMass sampleP 0 0 false)=1/10 := by
  have hr : sampleO.r sampleP true=1/8 := by
    unfold Observables.r rate; rw [ite_eq_right (by decide +kernel)]; decide +kernel
  have hs : sampleO.r sampleP false=5/4 := by
    unfold Observables.r rate; rw [ite_eq_right (by decide +kernel)]; decide +kernel
  refine ⟨?_,⟨?_,?_,?_,?_,by decide +kernel⟩,?_,?_⟩
  · intro ⟨⟩; decide +kernel
  · intro ⟨⟩; exact ⟨by decide +kernel,by decide +kernel,Or.inl ⟨hr.symm,hs.symm,hs.symm⟩⟩
  · change (_ : Rat)=_; decide +kernel
  · change (_ : Rat)=_; decide +kernel
  · change (_ : Rat)=_; decide +kernel
  · unfold J2 pos; rw [ite_eq_left (by decide +kernel)]; decide +kernel
  · unfold J3 pos; rw [ite_eq_left (by decide +kernel)]; decide +kernel


end Erdos1033.MarkedBranch.Remaining
end
