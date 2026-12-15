import Erdos1033.Sharpness

/-! The exact-root upper construction. `y0Name` is the nested rational
interval representation of the isolated zero of `P`; there is no Mathlib
dependency and no fixed-precision replacement of its leading coefficient. -/

namespace Erdos1033.SharpnessConstruction
open Lean.Grind Butterfly
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/- Polynomial arithmetic in `z = 384 t`. The transformed septic is monic
over the integers, so reducing a coefficient vector requires no division. -/
private inductive Pol where
  | lit (c : Int) | z | add (a b : Pol) | neg (a : Pol) | mul (a b : Pol)

private def Pol.atQ (t : Rat) : Pol → Rat
  | .lit c => c | .z => 384*t
  | .add a b => a.atQ t + b.atQ t | .neg a => -a.atQ t
  | .mul a b => a.atQ t * b.atQ t

private structure V where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  deriving DecidableEq

private def V.const (a : Int) : V := ⟨a,0,0,0,0,0,0⟩
private def V.z : V := ⟨0,1,0,0,0,0,0⟩
private def V.plus (u v : V) : V :=
  ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d,u.e+v.e,u.f+v.f,u.g+v.g⟩
private def V.smul (k : Int) (u : V) : V := ⟨k*u.a,k*u.b,k*u.c,k*u.d,k*u.e,k*u.f,k*u.g⟩
private def V.shift (u : V) : V :=
  ⟨215708*384^6*u.g, u.a-617212*384^5*u.g, u.b+697963*384^4*u.g,
    u.c-379016*384^3*u.g, u.d+86712*384^2*u.g, u.e+832*384*u.g, u.f-1744*u.g⟩
private def V.cs (u : V) := [u.a,u.b,u.c,u.d,u.e,u.f,u.g]
private def horner : List Int → Pol
  | [] => .lit 0 | c::cs => .add (.lit c) (.mul .z (horner cs))
private def V.val (u : V) (t : Rat) := (horner u.cs).atQ t
private def V.timesAux (v : V) : List Int → V
  | [] => .const 0 | c::cs => (v.smul c).plus ((v.timesAux cs).shift)
private def V.times (u v : V) := v.timesAux u.cs

private theorem plus_val (u v : V) (t : Rat) :
    (u.plus v).val t = u.val t + v.val t := by
  simp only [V.plus,V.val,V.cs,horner,Pol.atQ,Rat.intCast_add]; grind only
private theorem smul_val (k : Int) (u : V) (t : Rat) :
    (u.smul k).val t = (k : Rat)*u.val t := by
  simp only [V.smul,V.val,V.cs,horner,Pol.atQ,Rat.intCast_mul]; grind only
private theorem const_val (a : Int) (t : Rat) : (V.const a).val t = a := by
  simp [V.const,V.val,V.cs,horner,Pol.atQ]; grind only
private theorem z_val (t : Rat) : V.z.val t = 384*t := by
  simp [V.z,V.val,V.cs,horner,Pol.atQ]; grind only
private theorem shift_val (u : V) (t : Rat) :
    384*t*u.val t = u.shift.val t + P t*((384^6*u.g : Int) : Rat) := by
  simp only [V.shift,V.val,V.cs,horner,Pol.atQ,P,Rat.intCast_add,Rat.intCast_sub,
    Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat]; grind only

private theorem times_spec (v : V) (cs : List Int) :
    ∃ h : Pol, ∀ t, (horner cs).atQ t*v.val t = (v.timesAux cs).val t+P t*h.atQ t := by
  induction cs with
  | nil => exact ⟨.lit 0, fun t => by simp [V.timesAux,const_val,horner,Pol.atQ]; grind only⟩
  | cons c cs ih =>
    obtain ⟨h,hh⟩ := ih
    refine ⟨.add (.lit (384^6*(v.timesAux cs).g)) (.mul .z h), fun t => ?_⟩
    simp only [horner,Pol.atQ,V.timesAux,plus_val,smul_val]
    have a := hh t
    have b := shift_val (v.timesAux cs) t
    grind only

private def Pol.reduce : Pol → V
  | .lit a => .const a | .z => .z
  | .neg a => a.reduce.smul (-1)
  | .add a b => a.reduce.plus b.reduce
  | .mul a b => a.reduce.times b.reduce

private theorem Pol.reduction (p : Pol) :
    ∃ h : Pol, ∀ t, p.atQ t = p.reduce.val t+P t*h.atQ t := by
  induction p with
  | lit a => exact ⟨.lit 0, fun t => by simp [Pol.atQ,Pol.reduce,const_val]; grind only⟩
  | z => exact ⟨.lit 0, fun t => by simp [Pol.atQ,Pol.reduce,z_val]; grind only⟩
  | neg a ih =>
    obtain ⟨h,hh⟩ := ih
    exact ⟨.neg h, fun t => by simp only [Pol.atQ,Pol.reduce,smul_val,hh t]; grind only⟩
  | add a b ia ib =>
    obtain ⟨h,hh⟩ := ia; obtain ⟨k,hk⟩ := ib
    exact ⟨.add h k, fun t => by simp only [Pol.atQ,Pol.reduce,plus_val,hh t,hk t]; grind only⟩
  | mul a b ia ib =>
    obtain ⟨h,hh⟩ := ia; obtain ⟨k,hk⟩ := ib
    obtain ⟨l,hl⟩ := times_spec b.reduce a.reduce.cs
    refine ⟨.add (.add (.mul h b) (.mul (horner a.reduce.cs) k)) l, fun t => ?_⟩
    change a.atQ t*b.atQ t = (a.reduce.times b.reduce).val t +
      P t * ((h.atQ t*b.atQ t+a.reduce.val t*k.atQ t)+l.atQ t)
    have hl' : a.reduce.val t*b.reduce.val t =
        (a.reduce.times b.reduce).val t+P t*l.atQ t := hl t
    rw [hh t,hk t]; grind only

/- Clearing the denominators of an expression keeps track of their inverse.
Its bound below is existential, not a fixed numerical precision. -/
private def frac : E → Pol × Pol
  | .lit c => (.lit c.num,.lit c.den)
  | .var _ => (.z,.lit 384)
  | .neg a => (.neg (frac a).1,(frac a).2)
  | .add a b =>
    let (aN,aD) := frac a; let (bN,bD) := frac b
    (.add (.mul aN bD) (.mul bN aD),.mul aD bD)
  | .mul a b =>
    let (aN,aD) := frac a; let (bN,bD) := frac b
    (.mul aN bN,.mul aD bD)
  | .inv a => ((frac a).2,(frac a).1)

private abbrev value (e : E) (t : Rat) := e.val (fun _ => t)
private def Bdd (f : Rat → Rat) := ∃ b : I, ∀ t, initial.Has t → b.Has (f t)
private theorem bdd_const (c : Rat) : Bdd (fun _ => c) :=
  ⟨I.point c,fun _ _ => ⟨Rat.le_refl,Rat.le_refl⟩⟩
private theorem bdd_mul {f g : Rat → Rat} (hf : Bdd f) (hg : Bdd g) :
    Bdd (fun t => f t*g t) := by
  obtain ⟨b,hb⟩ := hf; obtain ⟨c,hc⟩ := hg
  exact ⟨b.times c,fun t ht => I.timesHas (hb t ht) (hc t ht)⟩
private theorem pol_bdd (p : Pol) : Bdd (fun t => p.atQ t) := by
  induction p with
  | lit c => exact bdd_const _
  | z => exact bdd_mul (bdd_const 384) ⟨initial,fun _ ht => ht⟩
  | mul a b ia ib => exact bdd_mul ia ib
  | neg a ia =>
    obtain ⟨b,hb⟩ := ia
    refine ⟨b.minus,fun t ht => ?_⟩
    obtain ⟨l,u⟩ := hb t ht; unfold I.Has I.minus Pol.atQ; dsimp; grind only
  | add a b ia ib =>
    obtain ⟨u,hu⟩ := ia; obtain ⟨v,hv⟩ := ib
    exact ⟨u.plus v,fun t ht => ⟨OrderedAdd.add_le_add (hu t ht).1 (hv t ht).1,
      OrderedAdd.add_le_add (hu t ht).2 (hv t ht).2⟩⟩

private theorem frac_spec (e : E) {r : I} (ok : e.range (fun _ => initial) = some r) :
    ∃ s : Rat → Rat, Bdd s ∧ ∀ t, initial.Has t →
      (frac e).1.atQ t*s t = value e t ∧ (frac e).2.atQ t*s t = 1 := by
  induction e generalizing r with
  | lit c =>
    refine ⟨fun _ => (c.den : Rat)⁻¹,bdd_const _,fun t _ => ?_⟩
    have den := Rat.natCast_pos.mpr c.den_pos
    change ((c.num : Rat)*_ = c) ∧ (((c.den : Int) : Rat)*_ = 1)
    rw [Rat.intCast_natCast]
    exact ⟨by simpa only [Rat.divInt_eq_div,Rat.intCast_natCast,Rat.div_def] using
      Rat.num_divInt_den c, Field.mul_inv_cancel (by grind only)⟩
  | var i =>
    exact ⟨fun _ => 1/384,bdd_const _,fun t _ => by
      change 384*t*(1/384) = t ∧ ((384 : Int) : Rat)*(1/384) = 1; grind only⟩
  | neg a ia =>
    cases ha : a.range (fun _ => initial) with
    | none => simp [E.range,ha] at ok
    | some ra =>
      obtain ⟨s,bs,hs⟩ := ia ha
      refine ⟨s,bs,fun t ht => ?_⟩
      obtain ⟨n,d⟩ := hs t ht
      exact ⟨by change -(frac a).1.atQ t*s t = -value a t; grind only,d⟩
  | add a b ia ib | mul a b ia ib =>
    cases ha : a.range (fun _ => initial) <;> cases hb : b.range (fun _ => initial) <;>
      try (simp [E.range,ha,hb] at ok)
    all_goals
      obtain ⟨s,bs,hs⟩ := ia ha; obtain ⟨u,bu,hu⟩ := ib hb
      refine ⟨fun t => s t*u t,bdd_mul bs bu,fun t ht => ?_⟩
      obtain ⟨na,da⟩ := hs t ht; obtain ⟨nb,db⟩ := hu t ht
      dsimp only [frac,Pol.atQ,value,E.val]
      dsimp only [value] at na nb
      constructor <;> grind only
  | inv a ia =>
    cases ha : a.range (fun _ => initial) with
    | none => simp [E.range,ha] at ok
    | some ra =>
      obtain ⟨s,bs,hs⟩ := ia ha
      have invB : Bdd (fun t => (value a t)⁻¹) :=
        ⟨r, fun t ht => E.sound (.inv a) (fun _ => ht) ok⟩
      refine ⟨fun t => s t*(value a t)⁻¹,bdd_mul bs invB,fun t ht => ?_⟩
      have ha' := E.sound a (fun _ => ht) ha
      have hr : ra.recip = some r := by simpa [E.range,ha] using ok
      have nz : value a t ≠ 0 := by
        unfold I.recip at hr
        split at hr
        · obtain ⟨l,u⟩ := ha'; change ra.l ≤ value a t at l; change value a t ≤ ra.h at u
          grind only
        · contradiction
      obtain ⟨na,da⟩ := hs t ht
      have inv := Field.mul_inv_cancel nz
      change (frac a).2.atQ t*(s t*(value a t)⁻¹) = _ ∧ (frac a).1.atQ t*_ = _
      simp only [← Rat.mul_assoc,na,da,Rat.one_mul,inv]; exact ⟨rfl,trivial⟩

private abbrev sample (j : Nat) := (bracket j).l
private theorem sample_in {j k : Nat} (jk : j ≤ k) : (bracket j).Has (sample k) := by
  obtain ⟨l,r⟩ := y0Name.contained jk
  exact ⟨l,Rat.le_trans (Rat.le_of_lt (y0Name.nonempty k)) r⟩

private def Small (f : Rat → Rat) := ∀ ε : Rat, 0 < ε → ∃ j, ∀ k ≥ j, Within ε (f (sample k))

private theorem small_of_reduction (e : E) (ok : (e.range (fun _ => initial)).isSome)
    (zero : (frac e).1.reduce = V.const 0) : Small (value e) := by
  cases he : e.range (fun _ => initial) with
  | none => simp [he] at ok
  | some r =>
    obtain ⟨s,bs,hs⟩ := frac_spec e he
    obtain ⟨h,hh⟩ := (frac e).1.reduction
    obtain ⟨B,hB⟩ := bdd_mul (pol_bdd h) bs
    let C := max 1 (max (-B.l) B.h)
    have Cpos : 0 < C := by dsimp [C]; grind
    intro ε ep
    let δ := ε/C
    have dp : 0 < δ := (Rat.lt_div_iff Cpos).mpr (by grind only)
    have dc : δ*C = ε := Rat.div_mul_cancel (by grind only)
    obtain ⟨j,hj⟩ := y0Name.zero δ dp
    refine ⟨j,fun k jk => ?_⟩
    let t := sample k
    have ht : initial.Has t := sample_in (Nat.zero_le k)
    have p := hj t (sample_in jk)
    have repr := hh t
    rw [zero,const_val] at repr
    have ev := (hs t ht).1
    obtain ⟨lo,hi⟩ := hB t ht
    have bw : (⟨-C,C⟩ : I).Has (h.atQ t*s t) := by
      change -C ≤ _ ∧ _ ≤ C; dsimp [C]; grind
    have pm : (⟨-δ,δ⟩ : I).Has (P t) := p
    obtain ⟨ll,uu⟩ := I.timesHas pm bw
    dsimp [I.times] at ll uu
    change -ε ≤ value e t ∧ value e t ≤ ε
    rw [← ev,repr]; constructor <;> grind

private def crossWeight : E := 1-2*lam*nu*(nu-1)/massA
private def energyError : E :=
  massA*(massB+2*wing)+massB*massC+crossWeight*massA*massC+weight*wing*wing-1/4
private def abcError : E := 1+massB+crossWeight*(massA+massC)-(.var 0)
private def adeError : E := 1+massA-(1-crossWeight)*massC+2*weight*wing-(.var 0)

private theorem energy_small : Small (value energyError) :=
  small_of_reduction _ (by decide +kernel) (by decide +kernel)
private theorem abc_small : Small (value abcError) :=
  small_of_reduction _ (by decide +kernel) (by decide +kernel)
private theorem ade_small : Small (value adeError) :=
  small_of_reduction _ (by decide +kernel) (by decide +kernel)

private structure Model where
  a : Rat
  b : Rat
  c : Rat
  w : Rat
  p : Rat
  q : Rat

private def model (t : Rat) : Model :=
  ⟨value massA t,value massB t,value massC t,value wing t,value crossWeight t,value weight t⟩

private def Model.energy (z : Model) := z.a*(z.b+2*z.w)+z.b*z.c+z.p*z.a*z.c+z.q*z.w*z.w
private def Model.abc (z : Model) := 1+z.b+z.p*(z.a+z.c)
private def Model.ade (z : Model) := 1+z.a-(1-z.p)*z.c+2*z.q*z.w
private def Model.hA (z : Model) := z.b+z.p*z.c+2*z.w
private def Model.hB (z : Model) := z.a+z.c
private def Model.hC (z : Model) := z.b+z.p*z.a
private def Model.hI (z : Model) := z.a+z.q*z.w

private theorem eadd (a b : E) (t : Rat) : value (a+b) t = value a t+value b t := rfl
private theorem emul (a b : E) (t : Rat) : value (a*b) t = value a t*value b t := rfl
private theorem esub (a b : E) (t : Rat) : value (a-b) t = value a t-value b t := by
  change _ + -_ = _; grind only
private theorem ediv (a b : E) (t : Rat) : value (a/b) t = value a t/value b t := by
  rw [Rat.div_def]; rfl
private theorem eone (t : Rat) : value 1 t = 1 := rfl
private theorem etwo (t : Rat) : value 2 t = 2 := rfl

private theorem model_data (t : Rat) :
    (model t).a+(model t).b+(model t).c+2*(model t).w = 1 ∧
    value energyError t = (model t).energy-1/4 ∧
    value abcError t = (model t).abc-t ∧ value adeError t = (model t).ade-t := by
  constructor
  · change value massA t+value massB t+value massC t+2*value wing t = 1
    simp only [wing,ediv,esub,eone,etwo]; grind only
  · simp only [energyError,abcError,adeError,eadd,esub,emul,ediv,
      Model.energy,Model.abc,Model.ade,model]
    exact ⟨rfl,rfl,rfl⟩

private structure Profile (z : Model) : Prop where
  a : 427/1000 ≤ z.a
  c : 70/1000 ≤ z.c
  p : (⟨435/1000,436/1000⟩ : I).Has z.p
  q : (⟨301/1000,302/1000⟩ : I).Has z.q
  ab : (⟨0,3443/100000⟩ : I).Has (z.hA-z.hB)
  bi : (⟨0,3262/100000⟩ : I).Has (z.hB-z.hI)
  ic : (⟨0,3262/100000⟩ : I).Has (z.hI-z.hC)

private theorem profile (t : Rat) (ht : initial.Has t) : Profile (model t) := by
  let a := massB+crossWeight*massC+2*wing
  let b := massA+massC
  let c := massB+crossWeight*massA
  let i := massA+weight*wing
  have bound (e : E) (lo hi : Rat) (ok : e.within (fun _ => initial) lo hi) :
      lo ≤ value e t ∧ value e t ≤ hi := E.bounds _ (fun _ => ht) ok
  refine ⟨(bound massA _ (428/1000) (by decide +kernel)).1,
    (bound massC _ (71/1000) (by decide +kernel)).1,
    bound crossWeight _ _ (by decide +kernel),bound weight _ _ (by decide +kernel),?_,?_,?_⟩
  · simpa only [a,b,esub,eadd,emul,etwo,Model.hA,Model.hB,model,I.Has] using
      bound (a-b) 0 (3443/100000) (by decide +kernel)
  · simpa only [b,i,esub,eadd,emul,Model.hB,Model.hI,model,I.Has] using
      bound (b-i) 0 (3262/100000) (by decide +kernel)
  · simpa only [i,c,esub,eadd,emul,Model.hI,Model.hC,model,I.Has] using
      bound (i-c) 0 (3262/100000) (by decide +kernel)

private def η : Rat := 1/1000000
private def errBox : I := ⟨-(1/2+η),1/2+η⟩
private def Tail (p : Nat → Prop) := ∃ j, ∀ k ≥ j, p k

private theorem round_tail (i : Fin 5) (m : Nat) (o : Rat) (o0 : 0 ≤ o) (o1 : o ≤ 1) :
    Tail (fun k => (rounded i m o : Rat) ≤ m*value (param i) (sample k)+o+η ∧
      m*value (param i) (sample k)+o ≤ (rounded i m o : Rat)+1) := by
  obtain ⟨lo,hi⟩ := floorAtRoot i m o o0 o1
  obtain ⟨j,hj⟩ := (belowIff i m _ o).mp lo η (by decide +kernel)
  unfold below at hi
  simp only [Classical.not_forall] at hi
  obtain ⟨l,e,ep,bad⟩ := hi
  refine ⟨j+l,fun k hk => ⟨hj k (by omega),?_⟩⟩
  have b := fun h => bad ⟨sample k,sample_in (show l ≤ k by omega),h⟩
  simp only [Rat.natCast_add,Rat.natCast_ofNat] at b
  change ¬((rounded i m o : Rat)+1 ≤ m*value (param i) (sample k)+o+e) at b
  grind only

private structure Fit (n : Nat) (g : Graph) (z : Model) : Prop where
  s0 : errBox.Has ((g.p.a : Rat)-n*z.a)
  s1 : errBox.Has ((g.p.a : Rat)+g.p.b-n*(z.a+z.b))
  s2 : errBox.Has ((g.p.a : Rat)+g.p.b+g.p.d-n*(z.a+z.b+z.w))
  s3 : errBox.Has ((g.p.a : Rat)+g.p.b+g.p.d+g.p.e-n*(z.a+z.b+2*z.w))
  rlo : (g.r : Rat) ≤ z.q*g.p.d*g.p.e+η
  rhi : z.q*g.p.d*g.p.e ≤ (g.r : Rat)+1

private theorem fits (n : Nat) (hn : 100 ≤ n) : Tail (fun k => Fit n (G n) (model (sample k))) := by
  let g := G n
  let c := cutSize n
  have bal : Balance n g.p g.m g.r := balance n hn
  obtain ⟨_,bp,_,dp,ep⟩ := bal.sizes
  change 0 < c 1-c 0 at bp; change 0 < c 2-c 1 at dp; change 0 < c 3-c 2 at ep
  have v0 : g.p.a = c 0 := rfl
  have v1 : g.p.a+g.p.b = c 1 := by change c 0+(c 1-c 0) = c 1; omega
  have v2 : g.p.a+g.p.b+g.p.d = c 2 := by rw [v1]; change c 1+(c 2-c 1) = c 2; omega
  have v3 : g.p.a+g.p.b+g.p.d+g.p.e = c 3 := by rw [v2]; change c 2+(c 3-c 2) = c 3; omega
  have cutBound (i : Fin 5) : Tail (fun k => errBox.Has ((c i : Rat)-n*value (param i) (sample k))) := by
    obtain ⟨j,hj⟩ := round_tail i n (1/2) (by decide +kernel) (by decide +kernel)
    refine ⟨j,fun k hk => ?_⟩
    obtain ⟨l,u⟩ := hj k hk
    change (c i : Rat) ≤ _ at l; change _ ≤ (c i : Rat)+1 at u
    unfold errBox I.Has η at *; dsimp; constructor <;> grind only
  obtain ⟨j0,h0⟩ := cutBound 0; obtain ⟨j1,h1⟩ := cutBound 1
  obtain ⟨j2,h2⟩ := cutBound 2; obtain ⟨j3,h3⟩ := cutBound 3
  obtain ⟨j4,h4⟩ := round_tail 4 (g.p.d*g.p.e) 0 (by decide) (by decide)
  refine ⟨j0+j1+j2+j3+j4,fun k hk => ?_⟩
  have u0 := h0 k (by omega); have u1 := h1 k (by omega)
  have u2 := h2 k (by omega); have u3 := h3 k (by omega)
  obtain ⟨rl,rh⟩ := h4 k (by omega)
  rw [← v0] at u0; rw [← v1,Rat.natCast_add] at u1
  rw [← v2] at u2; rw [← v3] at u3
  simp only [Rat.natCast_add] at u2 u3
  change errBox.Has (_-n*value (massA+massB) _) at u1
  change errBox.Has (_-n*value (massA+massB+wing) _) at u2
  change errBox.Has (_-n*value (massA+massB+2*wing) _) at u3
  simp only [eadd,emul,etwo] at u1 u2 u3
  change (g.r : Rat) ≤ ((g.p.d*g.p.e : Nat) : Rat)*(model (sample k)).q+0+η at rl
  change ((g.p.d*g.p.e : Nat) : Rat)*(model (sample k)).q+0 ≤ (g.r : Rat)+1 at rh
  rw [Rat.natCast_mul] at rl rh
  exact ⟨u0,u1,u2,u3,by grind only,by grind only⟩

/- The summation-by-parts linear term uses *successive degree differences*.
An independent box for each raw degree would lose a factor of order ten. -/
private def errWindows : Nat → I
  | 0 => ⟨435/1000,436/1000⟩ | 1 => ⟨301/1000,302/1000⟩
  | 2 => ⟨0,3443/100000⟩ | 3 | 4 => ⟨0,3262/100000⟩ | _ => errBox
private def linE : E := (.var 2)*(.var 5)+(.var 3)*(.var 6)+(.var 4)*(.var 8)
private def quadE : E := -( (.var 5)*(.var 5))+(1-(.var 0))*(.var 5)*(.var 8)-
  ((.var 6)-(.var 5))*(.var 8)+(.var 1)*((.var 7)-(.var 6))*((.var 8)-(.var 7))
private def abcE : E := (.var 6)-(.var 5)+(.var 0)*((.var 5)-(.var 8))
private def adeE : E := (.var 5)+(1-(.var 0))*(.var 8)+(.var 1)*((.var 8)-(.var 6))

private structure Errors (z : Model) (s u v w : Rat) : Prop where
  linear : -(1/20) ≤ (z.hA-z.hB)*s+(z.hB-z.hI)*u+(z.hI-z.hC)*w
  quad : -(6/5) ≤ -s*s+(1-z.p)*s*w-(u-s)*w+z.q*(v-u)*(w-v)
  abc : u-s+z.p*(s-w) ≤ 144/100
  ade : s+(1-z.p)*w+z.q*(w-u) ≤ 6/5

private theorem error_bounds {z : Model} (prof : Profile z) {s u v w : Rat}
    (hs : errBox.Has s) (hu : errBox.Has u) (hv : errBox.Has v) (hw : errBox.Has w) :
    Errors z s u v w := by
  let f : Nat → Rat
    | 0 => z.p | 1 => z.q | 2 => z.hA-z.hB | 3 => z.hB-z.hI
    | 4 => z.hI-z.hC | 5 => s | 6 => u | 7 => v | 8 => w | _ => 0
  have win (i : Nat) : (errWindows i).Has (f i) := by
    cases i with | zero => exact prof.p | succ i =>
    cases i with | zero => exact prof.q | succ i =>
    cases i with | zero => exact prof.ab | succ i =>
    cases i with | zero => exact prof.bi | succ i =>
    cases i with | zero => exact prof.ic | succ i =>
    cases i with | zero => exact hs | succ i =>
    cases i with | zero => exact hu | succ i =>
    cases i with | zero => exact hv | succ i =>
    cases i with | zero => exact hw | succ i =>
      change -(1/2+η) ≤ (0 : Rat) ∧ (0 : Rat) ≤ 1/2+η; decide +kernel
  have b1 := (E.bounds linE win (l := -(1/20)) (h := 1) (by decide +kernel)).1
  have b2 := (E.bounds quadE win (l := -(6/5)) (h := 2) (by decide +kernel)).1
  have b3 := (E.bounds abcE win (l := -2) (h := 144/100) (by decide +kernel)).2
  have b4 := (E.bounds adeE win (l := -2) (h := 6/5) (by decide +kernel)).2
  change _ ≤ (z.hA-z.hB)*s+(z.hB-z.hI)*u+(z.hI-z.hC)*w at b1
  change _ ≤ -(s*s)+(1+ -z.p)*s*w+ -((u+ -s)*w)+z.q*(v+ -u)*(w+ -v) at b2
  change u+ -s+z.p*(s+ -w) ≤ _ at b3
  change s+(1+ -z.p)*w+z.q*(w+ -u) ≤ _ at b4
  exact ⟨b1,by grind only,by grind only,by grind only⟩

private structure AtSample (n : Nat) (k : Nat) : Prop where
  fit : Fit n (G n) (model (sample k))
  energy : -(1/1000) ≤ (n : Rat)*n*((model (sample k)).energy-1/4)
  abc : (n : Rat)*((model (sample k)).abc-sample k) ≤ 1/1000
  ade : (n : Rat)*((model (sample k)).ade-sample k) ≤ 1/1000

private theorem common_sample (n : Nat) (hn : 100 ≤ n) : ∃ k, AtSample n k := by
  let N := (n : Rat)
  have n0 : 0 < N := Rat.natCast_pos.mpr (by omega)
  have n2 := OrderedRing.mul_pos n0 n0
  have tol {d : Rat} (h : 0 < d) : 0 < (1/1000 : Rat)/d := (Rat.lt_div_iff h).mpr (by grind only)
  obtain ⟨j,hj⟩ := fits n hn
  obtain ⟨a,ha⟩ := energy_small _ (tol n2)
  obtain ⟨b,hb⟩ := abc_small _ (tol n0)
  obtain ⟨c,hc⟩ := ade_small _ (tol n0)
  let k := j+a+b+c
  obtain ⟨_,ei,ai,di⟩ := model_data (sample k)
  have ea := (ha k (by dsimp [k]; omega)).1
  have ab := (hb k (by dsimp [k]; omega)).2
  have ad := (hc k (by dsimp [k]; omega)).2
  rw [ei] at ea; rw [ai] at ab; rw [di] at ad
  have eq1 : (1/1000 : Rat)/N*N=1/1000 := Rat.div_mul_cancel (by grind only)
  have eq2 : (1/1000 : Rat)/(N*N)*(N*N)=1/1000 := Rat.div_mul_cancel (by grind only)
  have e := OrderedRing.mul_le_mul_of_nonneg_right ea (Rat.le_of_lt n2)
  have x := OrderedRing.mul_le_mul_of_nonneg_right ab (Rat.le_of_lt n0)
  have y := OrderedRing.mul_le_mul_of_nonneg_right ad (Rat.le_of_lt n0)
  refine ⟨k,hj k (by dsimp [k]; omega),?_,?_,?_⟩
  · change -(1/1000) ≤ N*N*_; grind only
  · change N*_ ≤ 1/1000; grind only
  · change N*_ ≤ 1/1000; grind only

private theorem expand_edges (z : Model) (N A B C D E s u v w : Rat)
    (ha : A = N*z.a+s) (hb : B = N*z.b+(u-s)) (hc : C = N*z.c-w)
    (hd : D = N*z.w+(v-u)) (he : E = N*z.w+(w-v)) :
    A*(B+D+E)+B*C+z.p*A*C+z.q*D*E =
    N*N*z.energy+N*((z.hA-z.hB)*s+(z.hB-z.hI)*u+(z.hI-z.hC)*w)+
    (-s*s+(1-z.p)*s*w-(u-s)*w+z.q*(v-u)*(w-v)) := by
  rw [ha,hb,hc,hd,he]
  unfold Model.energy Model.hA Model.hB Model.hI Model.hC
  grind only

private structure Budget (N A B C D E M : Rat) (z : Model) : Prop where
  a : (2/5)*N < A
  c : N/16 < C
  delta : M-z.p*A*C < N/12
  abc : B+z.p*(A+C) ≤ N*(z.abc-1)+144/100
  ade : A-(1-z.p)*C+z.q*(D+E) ≤ N*(z.ade-1)+6/5

private theorem budget {n k : Nat} (hn : 100 ≤ n) (atK : AtSample n k) :
    let g := G n; let z := model (sample k)
    Budget n g.p.a g.p.b g.p.c g.p.d g.p.e g.m z := by
  let g := G n; let z := model (sample k)
  let N := (n : Rat); let A := (g.p.a : Rat); let B := (g.p.b : Rat)
  let C := (g.p.c : Rat); let D := (g.p.d : Rat); let E := (g.p.e : Rat)
  let M := (g.m : Rat); let R := (g.r : Rat)
  let s := A-N*z.a; let u := A+B-N*(z.a+z.b)
  let v := A+B+D-N*(z.a+z.b+z.w); let w := A+B+D+E-N*(z.a+z.b+2*z.w)
  have bal : Balance n g.p g.m g.r := balance n hn
  have sum : A+B+C+D+E=N := by
    simpa only [Rat.natCast_add] using congrArg (fun m : Nat => (m : Rat)) bal.sum
  have ideal : z.a+z.b+z.c+2*z.w=1 := (model_data _).1
  have sa : A=N*z.a+s := by dsimp [s]; grind only
  have sb : B=N*z.b+(u-s) := by dsimp [u,s]; grind only
  have sc : C=N*z.c-w := by dsimp [w]; grind only
  have sd : D=N*z.w+(v-u) := by dsimp [v,u]; grind only
  have se : E=N*z.w+(w-v) := by dsimp [w,v]; grind only
  have pz : Profile z := profile _ (sample_in (Nat.zero_le k))
  obtain ⟨ss,su,sv,sw,_,rh⟩ := atK.fit
  change errBox.Has s at ss; change errBox.Has u at su
  change errBox.Has v at sv; change errBox.Has w at sw
  change z.q*D*E ≤ R+1 at rh
  obtain ⟨linear,quad,abc,ade⟩ := error_bounds pz ss su sv sw
  have n100 : (100 : Rat) ≤ N := Rat.natCast_le_natCast.mpr hn
  have nonneg : 0 ≤ N := Rat.natCast_nonneg
  have pa := OrderedRing.mul_le_mul_of_nonneg_left pz.a nonneg
  have pc := OrderedRing.mul_le_mul_of_nonneg_left pz.c nonneg
  have amin := ss.1; have cmax := sw.2
  change -(1/2+1/1000000) ≤ s at amin; change w ≤ 1/2+1/1000000 at cmax
  have major : n*n/4*4 ≤ n*n := Nat.div_mul_le_self .. 
  have targetBound : (target n : Rat) ≤ N*N/4+1 := by
    have h := Rat.natCast_le_natCast.mpr major
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at h
    unfold target
    rw [Rat.natCast_add]; dsimp [N]; grind only
  have count : A*(B+D+E)+B*C+M+R = (target n : Rat) := by
    simpa only [fixed,Rat.natCast_mul,Rat.natCast_add] using
      congrArg (fun m : Nat => (m : Rat)) bal.total
  have lin := OrderedRing.mul_le_mul_of_nonneg_left linear nonneg
  have eq := expand_edges z N A B C D E s u v w sa sb sc sd se
  have low : -(1/1000) ≤ N*N*(z.energy-1/4) := atK.energy
  change Budget N A B C D E M z
  constructor
  · grind only
  · grind only
  · grind +distrib only
  · change B+z.p*(A+C) ≤ N*((1+z.b+z.p*(z.a+z.c))-1)+144/100
    rw [sb,sa,sc]; grind only
  · change A-(1-z.p)*C+z.q*(D+E) ≤ N*((1+z.a-(1-z.p)*z.c+2*z.q*z.w)-1)+6/5
    rw [sa,sc,sd,se]; grind only

private theorem row_ceil {a : Nat} (ha : 0 < a) (m i : Nat) :
    (Wire.rowsize a m i : Rat)*a < m+a := by
  simpa only [Rat.natCast_mul,Rat.natCast_add] using
    Rat.natCast_lt_natCast.mpr (Wire.rowBound (k := m) ha i)
private theorem col_ceil {a : Nat} (ha : 0 < a) (m i : Nat) :
    (Wire.colsize a m i : Rat)*a < m+a := by
  simpa only [Rat.natCast_mul,Rat.natCast_add] using
    Rat.natCast_lt_natCast.mpr (Wire.colBound (k := m) (j := i) ha)

private theorem triangle_scores {n k : Nat} (hn : 100 ≤ n) (atK : AtSample n k) (i j l : Nat) :
    let g := G n; let cap := sample k*n+5
    (g.degree (0,i) : Rat)+g.degree (1,j)+g.degree (2,l) < cap ∧
    (g.degree (0,i) : Rat)+g.degree (3,j)+g.degree (4,l) < cap := by
  let g := G n; let z := model (sample k); let N := (n : Rat)
  have bal : Balance n g.p g.m g.r := balance n hn
  let A := (g.p.a : Rat); let B := (g.p.b : Rat); let C := (g.p.c : Rat)
  let D := (g.p.d : Rat); let E := (g.p.e : Rat); let M := (g.m : Rat); let R := (g.r : Rat)
  have sum : A+B+C+D+E=N := by
    simpa only [Rat.natCast_add] using congrArg (fun m : Nat => (m : Rat)) bal.sum
  have bu : Budget N A B C D E M z := budget hn atK
  obtain ⟨nas,_,ncs,nds,nes⟩ := bal.sizes
  have ar := row_ceil nas g.m i; have ac := col_ceil ncs g.m l
  have dr := row_ceil nds g.r j; have ec := col_ceil nes g.r l
  let ax := (Wire.rowsize g.p.a g.m i : Rat); let cx := (Wire.colsize g.p.c g.m l : Rat)
  let dx := (Wire.rowsize g.p.d g.r j : Rat); let ex := (Wire.colsize g.p.e g.r l : Rat)
  change ax*A < M+A at ar; change cx*C < M+C at ac
  change dx*D < R+D at dr; change ex*E < R+E at ec
  have aa : 0 < A := Rat.natCast_pos.mpr nas; have cc : 0 < C := Rat.natCast_pos.mpr ncs
  have dd : (1 : Rat) ≤ D := Rat.natCast_le_natCast.mpr nds
  have ee : (1 : Rat) ≤ E := Rat.natCast_le_natCast.mpr nes
  obtain ⟨ab,cb,delta,abc,ade⟩ := bu
  have axb : ax < z.p*C+1+5/24 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right aa).mp; grind +distrib only
  have cxb : cx < z.p*A+1+4/3 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right cc).mp; grind +distrib only
  have rh : R ≤ z.q*D*E+1/1000000 := atK.fit.rlo
  have dxb : dx < z.q*E+1+1/1000000 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show 0 < D by grind only)).mp
    grind +distrib only
  have exb : ex < z.q*D+1+1/1000000 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show 0 < E by grind only)).mp
    grind +distrib only
  have s1 : N*(z.abc-sample k) ≤ 1/1000 := atK.abc
  have s2 : N*(z.ade-sample k) ≤ 1/1000 := atK.ade
  have de := degrees bal
  change (g.degree (0,i) : Rat)+g.degree (1,j)+g.degree (2,l) < sample k*N+5 ∧
    (g.degree (0,i) : Rat)+g.degree (3,j)+g.degree (4,l) < sample k*N+5
  rw [de.a,de.b,de.c,de.d,de.e]
  simp only [Rat.natCast_add]
  change B+D+E+ax+(A+C)+(B+cx) < _ ∧ B+D+E+ax+(A+dx)+(A+ex) < _
  constructor <;> grind +distrib only

private theorem permuted (g : Graph) {p q r a b c : Tag} (h : Shape p q r a b c) (i j k : Nat)
    {cap : Rat} (bound : ∀ s t u, (g.degree (a,s) : Rat)+g.degree (b,t)+g.degree (c,u) < cap) :
    (g.degree (p,i) : Rat)+g.degree (q,j)+g.degree (r,k) < cap := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact bound i j k
  · have := bound i k j; grind only
  · have := bound j i k; grind only
  · have := bound k i j; grind only
  · have := bound j k i; grind only
  · have := bound k j i; grind only

private theorem key_bound (n : Nat) (hn : 100 ≤ n) : ∃ k, ∀ x y z : Key,
    (G n).Triangle x y z → ((G n).degree x : Rat)+(G n).degree y+(G n).degree z < sample k*n+5 := by
  obtain ⟨k,hk⟩ := common_sample n hn
  refine ⟨k,fun x y z tri => ?_⟩
  rcases triangleTypes tri with h|h
  · exact permuted (G n) h _ _ _ (fun i j l => (triangle_scores hn hk i j l).1)
  · exact permuted (G n) h _ _ _ (fun i j l => (triangle_scores hn hk i j l).2)

/- Intrinsic graph statistics: the edge count and degrees below enumerate
vertex pairs and neighbors from adjacency alone, not from prescribed counts. -/
structure SimpleGraph (n : Nat) where
  Adj : Fin n → Fin n → Prop
  symm : ∀ {u v}, Adj u v → Adj v u
  loopless : ∀ u, ¬Adj u u

private noncomputable def key (n : Nat) (u : Fin n) : Key := unlabel (G n).p u.val

noncomputable def graph (n : Nat) : SimpleGraph n where
  Adj u v := (G n).Adj (key n u) (key n v)
  symm := adjSymm
  loopless _ := noLoops _ _

private def tagged {α β : Type} (l : List α) (row : α → List β) : List (α × β) :=
  l.flatMap (fun x => (row x).map (fun y => (x,y)))

private theorem mem_tagged {α β : Type} {s : α × β} {l : List α} {row : α → List β} :
    s ∈ tagged l row ↔ s.1 ∈ l ∧ s.2 ∈ row s.1 := by
  obtain ⟨a,b⟩ := s
  constructor
  · intro h
    obtain ⟨i,hi,rest⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,e⟩ := List.mem_map.mp rest
    cases e; exact ⟨hi,hj⟩
  · rintro ⟨a0,b0⟩
    exact List.mem_flatMap.mpr ⟨a,a0,List.mem_map.mpr ⟨b,b0,rfl⟩⟩

private theorem nodup_map_on {α β : Type} {l : List α} {f : α → β} (nd : l.Nodup)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a=b) : (l.map f).Nodup :=
  List.pairwise_map.mpr (nd.imp_of_mem (fun ha hb ne eq => ne (inj _ ha _ hb eq)))

private theorem nodup_tagged {α β : Type} {l : List α} {row : α → List β}
    (hn : l.Nodup) (hr : ∀ x, (row x).Nodup) : (tagged l row).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    exact nodup_map_on (hr x) (fun _ _ _ _ eq => congrArg Prod.snd eq)
  · apply hn.imp; intro x y ne a ha b hb ab
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    exact ne (congrArg Prod.fst ab)

noncomputable def SimpleGraph.neighbors {n : Nat} (H : SimpleGraph n) (u : Fin n) : List (Fin n) := by
  classical exact (List.finRange n).filter (fun v => decide (H.Adj u v))
noncomputable def SimpleGraph.degree {n : Nat} (H : SimpleGraph n) (u : Fin n) :=
  (H.neighbors u).length
noncomputable def SimpleGraph.edges {n : Nat} (H : SimpleGraph n) : List (Fin n × Fin n) := by
  classical
  exact (tagged (List.finRange n) (fun _ => List.finRange n)).filter
    (fun p => decide (p.1 < p.2 ∧ H.Adj p.1 p.2))
noncomputable def SimpleGraph.edgeCount {n : Nat} (H : SimpleGraph n) := H.edges.length
def SimpleGraph.Triangle {n : Nat} (H : SimpleGraph n) (u v w : Fin n) :=
  H.Adj u v ∧ H.Adj v w ∧ H.Adj w u
noncomputable def SimpleGraph.score {n : Nat} (H : SimpleGraph n) (u v w : Fin n) :=
  H.degree u+H.degree v+H.degree w

private theorem mem_neighbors {n : Nat} {H : SimpleGraph n} {u v : Fin n} :
    v ∈ H.neighbors u ↔ H.Adj u v := by
  classical simp [SimpleGraph.neighbors,List.mem_finRange]

private theorem mem_edges {n : Nat} {H : SimpleGraph n} {p : Fin n × Fin n} :
    p ∈ H.edges ↔ p.1 < p.2 ∧ H.Adj p.1 p.2 := by
  classical simp [SimpleGraph.edges,mem_tagged,List.mem_finRange]

private def blocks : List Block := [0,1,2,3,4,5]
private theorem blocks_all : ∀ b : Block, b ∈ blocks := by decide
private theorem blocks_nodup : blocks.Nodup := by decide

private noncomputable def pack {n : Nat} (hn : 100 ≤ n) (x : Key) : Fin n :=
  ⟨label (G n).p x % n, Nat.mod_lt _ (by omega)⟩

private theorem unpack {n : Nat} (hn : 100 ≤ n) {x : Key} (hx : (G n).Valid x) :
    key n (pack hn x) = x := by
  obtain ⟨lo,inv⟩ := (vertexLabelling (g := G n) (balance n hn)).1 x hx
  change unlabel _ (label _ x % n) = x
  rw [Nat.mod_eq_of_lt lo,inv]

private theorem repack {n : Nat} (hn : 100 ≤ n) (u : Fin n) : pack hn (key n u) = u := by
  apply Fin.ext
  have inv := (vertexLabelling (g := G n) (balance n hn)).2 u.val u.isLt
  change label _ (unlabel _ u.val) % n = u.val
  rw [inv.2,Nat.mod_eq_of_lt u.isLt]

private theorem edge_forward {n : Nat} (hn : 100 ≤ n) {b : Block} {t : Nat} (ht : t < (G n).k b) :
    pack hn ((G n).edge b t).1 < pack hn ((G n).edge b t).2 := by
  let g := G n
  have h : Balance n g.p g.m g.r := balance n hn
  obtain ⟨hl,hr⟩ := edgeValid h b ht
  have lab := (vertexLabelling h).1
  change label g.p (g.edge b t).1 % n < label g.p (g.edge b t).2 % n
  rw [Nat.mod_eq_of_lt (lab _ hl).1,Nat.mod_eq_of_lt (lab _ hr).1]
  have all : ∀ b : Block, b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 := by decide
  rcases all b with e|e|e|e|e|e <;> subst b <;>
    simp only [Graph.edge,Graph.Valid,ends,size,label,Butterfly.offset] at hl ⊢ <;> omega

private def Tokens (g : Graph) := tagged blocks (fun b => List.range (g.k b))
private theorem token_mem {g : Graph} {a : Block × Nat} : a ∈ Tokens g ↔ a.2 < g.k a.1 := by
  rw [Tokens,mem_tagged]; simp [blocks_all]
private abbrev pair (g : Graph) (a : Block × Nat) := g.edge a.1 a.2
private noncomputable def packedPair {n : Nat} (hn : 100 ≤ n) (a : Block × Nat) :=
  (pack hn (pair (G n) a).1,pack hn (pair (G n) a).2)

private theorem edge_enumeration {n : Nat} (hn : 100 ≤ n) :
    ((Tokens (G n)).map (packedPair hn)).Perm (graph n).edges := by
  let g := G n
  have bal : Balance n g.p g.m g.r := balance n hn
  apply (List.perm_ext_iff_of_nodup _ _).mpr
  · intro p
    constructor
    · intro hp
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      obtain ⟨al,ar⟩ := edgeValid bal a.1 (token_mem.mp ha)
      refine mem_edges.mpr ⟨edge_forward hn (token_mem.mp ha),?_⟩
      change g.Adj (key n (pack hn (pair g a).1)) (key n (pack hn (pair g a).2))
      rw [unpack hn al,unpack hn ar]
      exact ⟨a.1,a.2,token_mem.mp ha,Or.inl rfl⟩
    · intro hp
      obtain ⟨lt,⟨b,t,ht,eq|eq⟩⟩ := mem_edges.mp hp
      · refine List.mem_map.mpr ⟨(b,t),token_mem.mpr ht,?_⟩
        change (pack hn ((G n).edge b t).1,pack hn ((G n).edge b t).2)=p
        rw [eq,repack,repack]
      · have rev := edge_forward hn ht
        rw [eq,repack,repack] at rev
        exact False.elim (Nat.lt_asymm lt rev)
  · apply nodup_map_on (nodup_tagged blocks_nodup (fun _ => List.nodup_range))
    intro a ha b hb eq
    obtain ⟨al,ar⟩ := edgeValid bal a.1 (token_mem.mp ha)
    obtain ⟨bl,br⟩ := edgeValid bal b.1 (token_mem.mp hb)
    have same := congrArg (fun p : Fin n × Fin n => (key n p.1,key n p.2)) eq
    change (key n (pack hn (pair g a).1),key n (pack hn (pair g a).2)) =
      (key n (pack hn (pair g b).1),key n (pack hn (pair g b).2)) at same
    rw [unpack hn al,unpack hn ar,unpack hn bl,unpack hn br] at same
    obtain ⟨bi,ti⟩ := edgeUnique bal (token_mem.mp ha) (token_mem.mp hb) same
    exact Prod.ext bi ti
  · exact List.Pairwise.filter _ (nodup_tagged (List.nodup_finRange _) (fun _ => List.nodup_finRange _))

theorem edge_count (n : Nat) (hn : 100 ≤ n) : (graph n).edgeCount = n^2/4+1 := by
  have count := (edge_enumeration hn).length_eq.symm
  rw [List.length_map] at count
  have eql : (Tokens (G n)).length = (G n).edgeCount := by
    simp [Tokens,tagged,blocks,Graph.edgeCount,Nat.add_assoc]
  change (graph n).edges.length = _
  rw [count,eql,exactEdges n hn,Nat.pow_two]

theorem above_turan (n : Nat) (hn : 100 ≤ n) : 4*(graph n).edgeCount > n^2 := by
  rw [edge_count n hn]; omega

theorem simple (n : Nat) : (∀ u, ¬(graph n).Adj u u) ∧
    ∀ u v, (graph n).Adj u v ↔ (graph n).Adj v u :=
  ⟨(graph n).loopless,fun _ _ => ⟨(graph n).symm,(graph n).symm⟩⟩

private def other (x : Key) (e : Key × Key) := if e.1 = x then e.2 else e.1
private theorem other_spec {x : Key} {e : Key × Key} (h : e.1=x ∨ e.2=x) :
    e=(x,other x e) ∨ e=(other x e,x) := by
  obtain ⟨a,b⟩ := e
  rcases h with ha|hb
  · exact Or.inl (by simp_all [other])
  · by_cases eq : a=x <;> simp_all [other]

private def incidentTokens (g : Graph) (x : Key) := tagged blocks (fun b => g.incident b x)
private theorem inc_mem {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) {x : Key}
    (hx : g.Valid x) {a : Block × Nat} : a ∈ incidentTokens g x ↔
    a.2 < g.k a.1 ∧ ((pair g a).1=x ∨ (pair g a).2=x) := by
  rw [incidentTokens,mem_tagged,incidentSpec h _ _ hx]; simp [blocks_all]

private theorem same_token {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) {a b : Block × Nat}
    (ha : a.2 < g.k a.1) (hb : b.2 < g.k b.1) {x y : Key}
    (e : pair g a = (x,y) ∨ pair g a = (y,x)) (f : pair g b = (x,y) ∨ pair g b = (y,x)) :
    a=b := by
  have same : pair g a = pair g b ∨ pair g a = ((pair g b).2,(pair g b).1) := by
    rcases e with e|e <;> rcases f with f|f <;> simp [e,f]
  obtain ⟨b,t⟩ := unorderedEdgeUnique h ha hb same
  exact Prod.ext b t

private theorem neighbor_enumeration {n : Nat} (hn : 100 ≤ n) (u : Fin n) :
    let g := G n; let x := key n u
    ((incidentTokens g x).map (fun a => pack hn (other x (pair g a)))).Perm ((graph n).neighbors u) := by
  let g := G n; let x := key n u
  have bal : Balance n g.p g.m g.r := balance n hn
  have hx : g.Valid x := ((vertexLabelling bal).2 _ u.isLt).1
  let f := fun a => other x (pair g a)
  have facts {a : Block × Nat} (ha : a ∈ incidentTokens g x) :
      a.2 < g.k a.1 ∧ g.Valid (f a) ∧ (pair g a = (x,f a) ∨ pair g a = (f a,x)) := by
    obtain ⟨at',hit⟩ := (inc_mem bal hx).mp ha
    obtain ⟨l,r⟩ := edgeValid bal a.1 at'
    exact ⟨at',by dsimp [f,other]; split <;> assumption,other_spec hit⟩
  apply (List.perm_ext_iff_of_nodup _ _).mpr
  · intro v
    constructor
    · intro hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      obtain ⟨ht,valid,edge⟩ := facts ha
      apply mem_neighbors.mpr
      change g.Adj x (key n (pack hn (f a)))
      rw [unpack hn valid]
      exact ⟨a.1,a.2,ht,edge⟩
    · intro hv
      obtain ⟨b,t,ht,eq⟩ := mem_neighbors.mp hv
      have e : pair g (b,t)=(x,key n v) ∨ pair g (b,t)=(key n v,x) := eq
      have hit : (pair g (b,t)).1=x ∨ (pair g (b,t)).2=x := by
        rcases e with he|he <;> simp [he]
      refine List.mem_map.mpr ⟨(b,t),(inc_mem bal hx).mpr ⟨ht,hit⟩,?_⟩
      change pack hn (other x (pair g (b,t))) = v
      have fy : other x (pair g (b,t)) = key n v := by
        rcases e with he|he <;> rw [he] <;> simp [other] <;> grind
      rw [fy,repack]
  · apply nodup_map_on (nodup_tagged blocks_nodup (fun b => incidentNodup bal b x))
    intro a ha b hb eq
    obtain ⟨at',av,ae⟩ := facts ha; obtain ⟨bt,bv,be⟩ := facts hb
    have fy := congrArg (key n) eq
    change key n (pack hn (f a)) = key n (pack hn (f b)) at fy
    rw [unpack hn av,unpack hn bv] at fy
    rw [fy] at ae
    exact same_token bal at' bt ae be
  · exact List.Pairwise.filter _ (List.nodup_finRange _)

private theorem fin_degree {n : Nat} (hn : 100 ≤ n) (u : Fin n) :
    (graph n).degree u = (G n).degree (key n u) := by
  have h := (neighbor_enumeration hn u).length_eq.symm
  rw [List.length_map] at h
  change ((graph n).neighbors u).length = _
  rw [h]; simp [incidentTokens,tagged,blocks,Graph.degree,Nat.add_assoc]

/-- Strict inequality against a *lower* endpoint of the nested root intervals
means strict inequality against the exact algebraic coefficient. The index is
shared by all the triangles of this graph. -/
theorem finite_upper (n : Nat) (hn : 100 ≤ n) :
    ∃ j, ∀ u v w : Fin n, (graph n).Triangle u v w →
      ((graph n).degree u+(graph n).degree v+(graph n).degree w : Nat) < (y0Name.box j).l*(n : Rat)+5 := by
  obtain ⟨j,hj⟩ := key_bound n hn
  refine ⟨j,fun u v w tri => ?_⟩
  rw [fin_degree hn,fin_degree hn,fin_degree hn,Rat.natCast_add,Rat.natCast_add]
  exact hj _ _ _ tri

theorem exists_triangle (n : Nat) (hn : 100 ≤ n) : ∃ u v w, (graph n).Triangle u v w := by
  let g := G n
  have bal : Balance n g.p g.m g.r := balance n hn
  have valid {x y : Key} (h : g.Adj x y) : g.Valid x ∧ g.Valid y := by
    obtain ⟨b,t,ht,eq|eq⟩ := h <;> obtain ⟨l,r⟩ := edgeValid bal b ht <;> rw [eq] at l r
    · exact ⟨l,r⟩
    · exact ⟨r,l⟩
  obtain ⟨i,j,k,h⟩ := (bothTriangleTypes bal).1
  obtain ⟨a,b⟩ := valid h.1; have c := (valid h.2.1).2
  refine ⟨pack hn (0,i),pack hn (1,j),pack hn (2,k),?_⟩
  change g.Triangle (key n (pack hn (0,i))) (key n (pack hn (1,j))) (key n (pack hn (2,k)))
  rw [unpack hn a,unpack hn b,unpack hn c]; exact h

noncomputable def SimpleGraph.scores {n : Nat} (H : SimpleGraph n) : List Nat := by
  classical
  let vs := List.finRange n
  let ts := tagged vs (fun _ => tagged vs (fun _ => vs))
  exact (ts.filter (fun t => decide (H.Triangle t.1 t.2.1 t.2.2))).map
    (fun t => H.score t.1 t.2.1 t.2.2)

/-- A maximum of actual scores; its empty-list default is never used above the cutoff. -/
noncomputable def SimpleGraph.maximum {n : Nat} (H : SimpleGraph n) := H.scores.max?.getD 0

private theorem mem_scores {n : Nat} {H : SimpleGraph n} {s : Nat} : s ∈ H.scores ↔
    ∃ u v w, H.Triangle u v w ∧ H.score u v w = s := by
  classical
  simp only [SimpleGraph.scores,List.mem_map,List.mem_filter,mem_tagged,List.mem_finRange,
    true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,v,w⟩,h,e⟩; exact ⟨u,v,w,h,e⟩
  · rintro ⟨u,v,w,h,e⟩; exact ⟨(u,v,w),h,e⟩

theorem maximum_attained (n : Nat) (hn : 100 ≤ n) :
    ∃ u v w, (graph n).Triangle u v w ∧ (graph n).score u v w = (graph n).maximum := by
  obtain ⟨u,v,w,h⟩ := exists_triangle n hn
  cases he : (graph n).scores.max? with
  | none =>
    have mem : (graph n).score u v w ∈ (graph n).scores := mem_scores.mpr ⟨u,v,w,h,rfl⟩
    rw [List.max?_eq_none_iff.mp he] at mem; contradiction
  | some s =>
    unfold SimpleGraph.maximum
    rw [he]; exact mem_scores.mp (List.max?_mem he)

theorem maximum_upper (n : Nat) (hn : 100 ≤ n) :
    ∃ j, ((graph n).maximum : Rat) < (y0Name.box j).l*n+5 := by
  obtain ⟨u,v,w,tri,eq⟩ := maximum_attained n hn
  obtain ⟨j,b⟩ := finite_upper n hn
  rw [← eq]; exact ⟨j,b u v w tri⟩

/-- Closed upper cut of the named algebraic number, including equality. -/
def RationalUpper (b : Rat) : Prop := ∀ j, (y0Name.box j).l ≤ b

theorem rational_finite_upper (n : Nat) (hn : 100 ≤ n) {b : Rat} (hb : RationalUpper b) :
    ((graph n).maximum : Rat) < b*n+5 := by
  obtain ⟨j,h⟩ := maximum_upper n hn
  have cmp := OrderedRing.mul_le_mul_of_nonneg_right (hb j) (Rat.natCast_nonneg (a := n))
  grind only

private theorem larger_nat (b : Rat) : ∃ k : Nat, b < (k : Rat) := by
  refine ⟨b.floor.toNat+1,?_⟩
  have step := Rat.lt_floor_add_one b
  rw [Rat.intCast_add] at step
  have h := Rat.intCast_le_intCast.mpr (show b.floor ≤ (b.floor.toNat : Int) by omega)
  rw [Rat.intCast_natCast] at h; rw [Rat.natCast_add]; grind only

/-- The epsilon definition of `limsup maximum/n ≤ y₀` in the rational cut. -/
theorem limsup_rational {b : Rat} (hb : RationalUpper b) (ε : Rat) (hε : 0 < ε) :
    ∃ N : Nat, 100 ≤ N ∧ ∀ n ≥ N, ((graph n).maximum : Rat)/n < b+ε := by
  obtain ⟨k,hk⟩ := larger_nat (5/ε)
  refine ⟨100+k,by omega,fun n hn => ?_⟩
  have h100 : 100 ≤ n := by omega
  have positive := Rat.natCast_pos.mpr (show 0 < n by omega)
  have kn := Rat.natCast_le_natCast.mpr (show k ≤ n by omega)
  have large := (Rat.div_lt_iff hε).mp (Std.lt_of_lt_of_le hk kn)
  have finite := rational_finite_upper n h100 hb
  apply (Rat.div_lt_iff positive).mpr; grind +distrib only

/-- Every strict rational upper bound on the root eventually bounds the ratio
itself, with no epsilon added to that bound. -/
theorem eventually_below {b : Rat} (hb : ∃ j, (y0Name.box j).h < b) :
    ∃ N : Nat, 100 ≤ N ∧ ∀ n ≥ N, ((graph n).maximum : Rat)/n < b := by
  obtain ⟨j,h⟩ := hb
  have upper : RationalUpper (y0Name.box j).h := by
    intro k
    exact Rat.le_trans (y0Name.contained (show k ≤ max j k by omega)).1
      (sample_in (show j ≤ max j k by omega)).2
  obtain ⟨N,hN,l⟩ := limsup_rational upper (b-(y0Name.box j).h) (by grind only)
  exact ⟨N,hN,fun n hn => by have := l n hn; grind only⟩

section OrderedField
attribute [local instance] Ring.intCast Semiring.natCast
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- This interval selects the intended root, not either of its neighboring conjugates. -/
def IsY0 (y : F) : Prop := 146/100 < y ∧ y < 1464/1000 ∧ P y=0

private def asScalar (F : Type) [Field F] (r : Rat) : F := (r.num : F)/(r.den : F)
private def Rep (r : Rat) (x : F) : Prop := ∃ a b : Int, 0<b ∧
  r*(b : Rat)=(a : Rat) ∧ x*(b : F)=(a : F)

private theorem rep_rat (r : Rat) : Rep r (asScalar F r) := by
  have d := r.den_pos
  have dr := Rat.natCast_pos.mpr d
  have df := OrderedRing.pos_natCast_of_pos (R := F) _ d
  have eq := Rat.num_divInt_den r
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at eq
  refine ⟨r.num,r.den,by omega,?_,?_⟩
  · rw [Rat.intCast_natCast]
    exact (congrArg (fun z : Rat => z*(r.den : Rat)) eq.symm).trans
      (Rat.div_mul_cancel (Std.ne_of_lt dr).symm)
  · rw [Ring.intCast_natCast]; exact Field.div_mul_cancel (Std.ne_of_lt df).symm

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem rep_nat (m : Nat) : Rep (m : Rat) (m : F) :=
  ⟨m,1,by decide,by rw [Rat.intCast_one,Rat.intCast_natCast]; grind only,
    by rw [Ring.intCast_one,Ring.intCast_natCast]; grind only⟩
omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem rep_num (m : Nat) : Rep (OfNat.ofNat m : Rat) (OfNat.ofNat m : F) := by
  rw [Semiring.ofNat_eq_natCast (α := F)]; exact rep_nat m
private theorem rep_frac (a b : Nat) (h : 0 < b) :
    Rep (OfNat.ofNat a / OfNat.ofNat b : Rat) (OfNat.ofNat a / OfNat.ofNat b : F) := by
  have hr := Rat.natCast_pos.mpr h
  have hf := OrderedRing.pos_natCast_of_pos (R := F) _ h
  refine ⟨a,b,by omega,?_,?_⟩
  · rw [Rat.intCast_natCast,Rat.intCast_natCast]
    change (a : Rat)/(b : Rat)*b = a; exact Rat.div_mul_cancel (Std.ne_of_lt hr).symm
  · rw [Ring.intCast_natCast,Ring.intCast_natCast,Semiring.ofNat_eq_natCast,Semiring.ofNat_eq_natCast]
    exact Field.div_mul_cancel (by grind only)

private theorem rep_add {r s : Rat} {x y : F} (h : Rep r x) (g : Rep s y) : Rep (r+s) (x+y) := by
  obtain ⟨a,b,bp,rx,fx⟩ := h; obtain ⟨c,d,dp,ry,fy⟩ := g
  refine ⟨a*d+c*b,b*d,Int.mul_pos bp dp,?_,?_⟩
  · simp only [Rat.intCast_add,Rat.intCast_mul]; grind only
  · simp only [Ring.intCast_add,Ring.intCast_mul]; grind only
private theorem rep_sub {r s : Rat} {x y : F} (h : Rep r x) (g : Rep s y) : Rep (r-s) (x-y) := by
  obtain ⟨a,b,bp,rx,fx⟩ := h; obtain ⟨c,d,dp,ry,fy⟩ := g
  refine ⟨a*d-c*b,b*d,Int.mul_pos bp dp,?_,?_⟩
  · simp only [Rat.intCast_sub,Rat.intCast_mul]; grind only
  · simp only [Ring.intCast_sub,Ring.intCast_mul]; grind only
private theorem rep_mul {r s : Rat} {x y : F} (h : Rep r x) (g : Rep s y) : Rep (r*s) (x*y) := by
  obtain ⟨a,b,bp,rx,fx⟩ := h; obtain ⟨c,d,dp,ry,fy⟩ := g
  refine ⟨a*c,b*d,Int.mul_pos bp dp,?_,?_⟩
  · simp only [Rat.intCast_mul]; grind only
  · simp only [Ring.intCast_mul]; grind only

private theorem rep_lt {r s : Rat} {x y : F} (h : Rep r x) (g : Rep s y) (lt : r<s) : x<y := by
  obtain ⟨a,b,bp,qv,fv⟩ := rep_sub g h
  have qpos := OrderedRing.mul_pos (show 0<s-r by grind only) (Rat.intCast_pos.mpr bp)
  have apos := Rat.intCast_pos.mp (qv ▸ qpos)
  have fpos := OrderedRing.pos_intCast_of_pos (R := F) _ apos
  have bpF := OrderedRing.pos_intCast_of_pos (R := F) _ bp
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right bpF).mp; grind +distrib only
private theorem rep_le {r s : Rat} {x y : F} (h : Rep r x) (g : Rep s y) (le : r≤s) : x≤y := by
  obtain ⟨a,b,bp,qv,fv⟩ := rep_sub g h
  have qpos := OrderedRing.mul_nonneg (show 0≤s-r by grind only) (Rat.le_of_lt (Rat.intCast_pos.mpr bp))
  have apos := Rat.intCast_nonneg.mp (qv ▸ qpos)
  have fpos := OrderedRing.nonneg_intCast_of_nonneg (R := F) _ apos
  have bpF := OrderedRing.pos_intCast_of_pos (R := F) _ bp
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right bpF).mp; grind +distrib only

private theorem rep_septic {r : Rat} {x : F} (h : Rep r x) : Rep (P r) (P x) := by
  unfold P
  repeat' first | exact h | apply rep_num | apply rep_add | apply rep_sub | apply rep_mul

/- A divided-difference argument on the full isolating interval, valid even
in a non-Archimedean ordered field. All coefficients are exact integers. -/
private def shiftP (s : F) := 322063171522*s+3793554997223*s^2+
  s^2*(s*(6001910291240-10621520280*s))+s^4*(s*(496419296-709904*s))+384*s^7
omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem shiftP_eq (x : F) : 125^7*P x = 5857731593-shiftP (183-125*x) := by
  unfold P shiftP; grind only
private theorem mul_mono {a b c d : F} (ab : a≤b) (cd : c≤d) (cp : 0≤c) (bp : 0≤b) :
    a*c ≤ b*d := Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right ab cp)
      (OrderedRing.mul_le_mul_of_nonneg_left cd bp)
private theorem pow_mono {s t : F} (hs : 0≤s) (st : s≤t) (k : Nat) :
    0≤s^k ∧ s^k≤t^k := by
  induction k with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero]; grind only
  | succ k ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    exact ⟨OrderedRing.mul_nonneg ih.1 hs,mul_mono ih.2 st hs (Std.le_trans ih.1 ih.2)⟩
private theorem bump {s t : F} (hs : 0≤s) (st : s≤t) (t1 : t≤1)
    {a b : F} (bp : 0≤b) (big : 2*b≤a) : 0≤s*(a-b*s) ∧ s*(a-b*s) ≤ t*(a-b*t) := by
  have bs := OrderedRing.mul_le_mul_of_nonneg_left (show s≤1 by grind only) bp
  have sum := OrderedRing.mul_le_mul_of_nonneg_left (show s+t≤2 by grind only) bp
  have pos := OrderedRing.mul_nonneg (show 0≤t-s by grind only)
    (show 0≤a-b*(s+t) by grind only)
  exact ⟨OrderedRing.mul_nonneg hs (by grind only),by grind +distrib only⟩
private theorem shiftP_strict {s t : F} (hs : 0≤s) (st : s<t) (ht : t≤1) : shiftP s < shiftP t := by
  have le := Std.le_of_lt st
  have p := pow_mono hs le
  have a := bump hs le ht (a := 6001910291240) (b := 10621520280) (by grind only) (by grind only)
  have b := bump hs le ht (a := 496419296) (b := 709904) (by grind only) (by grind only)
  have h3 := mul_mono (p 2).2 a.2 a.1 (Std.le_trans (p 2).1 (p 2).2)
  have h5 := mul_mono (p 4).2 b.2 b.1 (Std.le_trans (p 4).1 (p 4).2)
  have p2 := (p 2).2; have p7 := (p 7).2
  unfold shiftP; grind only
private theorem septic_strict {x y : F} (xl : 146/100 ≤ x) (xy : x<y) (yu : y≤1464/1000) :
    P x < P y := by
  have h := shiftP_strict (s := 183-125*y) (t := 183-125*x) (by grind only) (by grind only)
    (by grind only)
  have a := shiftP_eq x; have b := shiftP_eq y; grind only

private theorem sample_le_field (j : Nat) {y : F} (hy : IsY0 y) : asScalar F (sample j) ≤ y := by
  obtain ⟨yl,_,zero⟩ := hy
  have s := brackets j
  have upper : sample j ≤ (1464/1000 : Rat) :=
    Rat.le_trans (sample_in (show 0 ≤ j by omega)).2 (by decide +kernel)
  have x := rep_rat (F := F) (sample j)
  have hi := rep_le x (rep_frac 1464 1000 (by decide)) upper
  have sign := rep_le (rep_septic x) (rep_num 0) s.2.2.2.1
  apply Classical.byContradiction; intro bad
  have h := septic_strict (Std.le_of_lt yl) (show y < asScalar F (sample j) by grind only) hi
  rw [zero] at h; grind only

/-- Any realization of the isolated septic zero gives the literal finite
inequality. No completeness or Archimedean assumption is needed here. -/
theorem finite_upper_field {y : F} (hy : IsY0 y) (n : Nat) (hn : 100 ≤ n) (u v w : Fin n)
    (tri : (graph n).Triangle u v w) : ((graph n).score u v w : F) < y*(n : F)+5 := by
  obtain ⟨j,h⟩ := finite_upper n hn
  have real := rep_lt (rep_nat (F := F) ((graph n).score u v w))
    (rep_add (rep_mul (rep_rat (sample j)) (rep_nat n)) (rep_num 5)) (h _ _ _ tri)
  have cmp := OrderedRing.mul_le_mul_of_nonneg_right (sample_le_field j hy)
    (OrderedRing.natCast_nonneg (R := F) (a := n))
  grind only

theorem maximum_upper_field {y : F} (hy : IsY0 y) (n : Nat) (hn : 100 ≤ n) :
    ((graph n).maximum : F) < y*(n : F)+5 := by
  obtain ⟨u,v,w,tri,eq⟩ := maximum_attained n hn
  rw [← eq]; exact finite_upper_field hy n hn _ _ _ tri

/-- Polynomial IVT supplies a unique such scalar whenever the field has it.
The rational Cauchy-name theorems do not require this hypothesis. -/
theorem isolated_root (ivt : HasPolynomialIVT F) : ∃ y : F, IsY0 y ∧ ∀ z, IsY0 z → z=y := by
  obtain ⟨a,_,_,lo,hi,_,_,_,_,root,_,_,_,uniq⟩ := rootIsolation ivt
  exact ⟨a,⟨by unfold yLo at lo; grind only,by unfold yHi at hi; grind only,root⟩,
    fun z hz => uniq z hz.1 hz.2.1 hz.2.2⟩

/-- The usual ordered-field epsilon formulation; cofinality of the natural
numbers is necessary for the additive `5/n` to tend to zero in that field. -/
theorem limsup_field (arch : ∀ x : F, ∃ k : Nat, x < (k : F)) {y b : F} (hy : IsY0 y)
    (hb : y≤b) (ε : F) (ep : 0<ε) :
    ∃ N : Nat, 100 ≤ N ∧ ∀ n ≥ N, ((graph n).maximum : F)/(n : F) < b+ε := by
  obtain ⟨k,hk⟩ := arch (5/ε)
  refine ⟨100+k,by omega,fun n hn => ?_⟩
  have np := OrderedRing.pos_natCast_of_pos (R := F) n (by omega)
  have kn := OrderedRing.natCast_le_natCast_of_le (R := F) k n (by omega)
  have large := OrderedRing.mul_lt_mul_of_pos_right (Std.lt_of_lt_of_le hk kn) ep
  rw [Field.div_mul_cancel (show ε≠0 by grind only)] at large
  have h := maximum_upper_field hy n (by omega)
  have m := OrderedRing.mul_le_mul_of_nonneg_right hb (Std.le_of_lt np)
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right np).mp
  rw [Field.div_mul_cancel (show (n : F)≠0 by grind only)]; grind +distrib only

end OrderedField

/- An executable version of the *same* cuts. On its small certified cell,
each cumulative mass (and the wing density) is the increasing zero of its
own integer polynomial. Comparing a rational with that value thus takes one
rational sign test: ties round up. No precision oracle or search without a
stopping bound is needed. Coefficients below are in ascending order. -/
private def floorPoly : Fin 5 → List Int
  | 0 => [-7,-1,-520,1808,5912,-18552,-16608,49824]
  | 1 => [2831063,-18653568,52634980,-84788352,84125360,-49051776,14980416,-2391552]
  | 2 => [-251243,1888356,-6088148,10890352,-11644784,7431360,-2624064,398592]
  | 3 => [3353069,-21880272,61029708,-94680640,88753552,-50692224,16508352,-2391552]
  | 4 => [8,-72,-60,68,1877,545,720,-192]

private def pq (x : Rat) : List Int → Rat
  | [] => 0 | a::cs => (a : Rat)+x*pq x cs
private def pe (x : E) : List Int → E
  | [] => 0 | a::cs => .lit (a : Rat)+x*pe x cs
private def ddq (x y : Rat) : List Int → Rat
  | [] => 0 | _::cs => pq y cs+x*ddq x y cs
private def dde : List Int → E
  | [] => 0 | _::cs => pe (.var 1) cs+(.var 0)*dde cs

private theorem pq_value (x : E) (env : Nat → Rat) (cs : List Int) :
    (pe x cs).val env = pq (x.val env) cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih => change (a : Rat)+x.val env*(pe x cs).val env = _; rw [ih]; rfl
private theorem dd_value (env : Nat → Rat) (cs : List Int) :
    (dde cs).val env = ddq (env 0) (env 1) cs := by
  induction cs with
  | nil => rfl
  | cons _ cs ih => change (pe (.var 1) cs).val env+env 0*(dde cs).val env = _
                    rw [pq_value,ih]; rfl
private theorem pq_difference (cs : List Int) (x y : Rat) :
    pq x cs-pq y cs=(x-y)*ddq x y cs := by
  induction cs with
  | nil => simp only [pq,ddq]; grind only
  | cons a cs ih => simp only [pq,ddq]; grind only

private theorem slopes {i : Fin 5} {x y : Rat} (hx : (cell i).Has x) (hy : (cell i).Has y) :
    1/2 ≤ ddq x y (floorPoly i) ∧ ddq x y (floorPoly i) ≤ 1000000 := by
  have ok : ∀ i : Fin 5,
      (dde (floorPoly i)).within (fun _ => cell i) (1/2) 1000000 = true := by decide +kernel
  let env : Nat → Rat := fun j => if j=0 then x else y
  have h (j : Nat) : (cell i).Has (env j) := by dsimp [env]; split <;> assumption
  have b := E.bounds _ h (ok i)
  rw [dd_value] at b; exact b

private theorem param_zero (i : Fin 5) : Small (fun t => pq (value (param i) t) (floorPoly i)) := by
  have ok : ∀ i : Fin 5, ((pe (param i) (floorPoly i)).range (fun _ => initial)).isSome := by
    decide +kernel
  have zero : ∀ i : Fin 5, (frac (pe (param i) (floorPoly i))).1.reduce = V.const 0 := by
    decide +kernel
  have h := small_of_reduction _ (ok i) (zero i)
  change Small (fun t => (pe (param i) (floorPoly i)).val (fun _ => t)) at h
  simpa only [pq_value] using h

private def compareParam (i : Fin 5) (r : Rat) : Bool :=
  if r < (cell i).l then true else if (cell i).h < r then false else decide (pq r (floorPoly i) ≤ 0)
private def ParamCut (i : Fin 5) (r : Rat) : Prop :=
  ∀ ε : Rat, 0<ε → Tail (fun j => r ≤ value (param i) (sample j)+ε)

private theorem compareParam_spec (i : Fin 5) (r : Rat) : compareParam i r = true ↔ ParamCut i r := by
  have cellAt (j : Nat) := paramBounds i (sample j) (sample_in (show 0≤j by omega))
  unfold compareParam
  split
  next low =>
    refine ⟨fun _ ε ep => ⟨0,fun j _ => ?_⟩,fun _ => rfl⟩
    have h : (cell i).l ≤ value (param i) (sample j) := (cellAt j).1; grind only
  next notLow =>
    split
    next high =>
      refine ⟨fun h => by contradiction,fun h => ?_⟩
      obtain ⟨j,hj⟩ := h ((r-(cell i).h)/2) (by grind only)
      have a := hj j (Nat.le_refl j)
      have u : value (param i) (sample j) ≤ (cell i).h := (cellAt j).2
      exact False.elim (by grind only)
    next notHigh =>
      have hr : (cell i).Has r := ⟨by grind only,by grind only⟩
      rw [decide_eq_true_eq]
      constructor
      · intro pr ε ep
        obtain ⟨j,hj⟩ := param_zero i (ε/4) (by grind only)
        refine ⟨j,fun k hk => ?_⟩
        let f := value (param i) (sample k); let cs := floorPoly i
        have small : -(ε/4) ≤ pq f cs := (hj k hk).1
        have eq := pq_difference cs r f
        have lower := (slopes hr (cellAt k)).1
        change 1/2 ≤ ddq r f cs at lower
        change pq r cs ≤ 0 at pr; change r ≤ f+ε
        apply Classical.byContradiction; intro bad
        have mult := OrderedRing.mul_le_mul_of_nonneg_left lower (show 0≤r-f by grind only)
        grind +distrib only
      · intro cut
        apply Classical.byContradiction; intro notLe
        let cs := floorPoly i; let P0 := pq r cs
        have pp : 0<P0 := by change 0<pq r (floorPoly i); grind only
        obtain ⟨j,hj⟩ := cut (P0/4000000) (by grind only)
        obtain ⟨l,hl⟩ := param_zero i (P0/4) (by grind only)
        let k := j+l; let f := value (param i) (sample k)
        have near : r ≤ f+P0/4000000 := hj k (by dsimp [k]; omega)
        have small : pq f cs ≤ P0/4 := (hl k (by dsimp [k]; omega)).2
        have eq : P0-pq f cs = (r-f)*ddq r f cs := pq_difference cs r f
        obtain ⟨low,high⟩ := slopes hr (cellAt k)
        change 1/2 ≤ ddq r f cs at low; change ddq r f cs ≤ 1000000 at high
        have a := OrderedRing.mul_le_mul_of_nonneg_right
          (show r-f ≤ P0/4000000 by grind only) (show 0 ≤ ddq r f cs by grind only)
        have b := OrderedRing.mul_le_mul_of_nonneg_left high (show 0 ≤ P0/4000000 by grind only)
        grind only

private def belowTest (i : Fin 5) (m : Nat) (o : Rat) (k : Nat) : Bool :=
  compareParam i (((k : Rat)-o)/(m : Rat))

private theorem belowTest_spec (i : Fin 5) {m : Nat} (hm : 0<m) (o : Rat) (k : Nat) :
    belowTest i m o k = true ↔ below i m o k := by
  let r := ((k : Rat)-o)/(m : Rat); let M := (m : Rat)
  have mp : 0<M := Rat.natCast_pos.mpr hm
  have eq : r*M=(k : Rat)-o := Rat.div_mul_cancel (Std.ne_of_lt mp).symm
  rw [belowTest,compareParam_spec,belowIff]
  constructor
  · intro cut ε ep
    have small : 0<ε/M := (Rat.lt_div_iff mp).mpr (by grind only)
    obtain ⟨j,hj⟩ := cut (ε/M) small
    refine ⟨j,fun l jl => ?_⟩
    have le := OrderedRing.mul_le_mul_of_nonneg_right (hj l jl) (Rat.le_of_lt mp)
    have id : ε/M*M=ε := Rat.div_mul_cancel (Std.ne_of_lt mp).symm
    change r*M ≤ (value (param i) (sample l)+ε/M)*M at le
    change (k : Rat) ≤ M*value (param i) (sample l)+o+ε
    grind +distrib only
  · intro cut ε ep
    obtain ⟨j,hj⟩ := cut (ε*M) (OrderedRing.mul_pos ep mp)
    refine ⟨j,fun l jl => ?_⟩
    have le : (k : Rat) ≤ M*value (param i) (sample l)+o+ε*M := hj l jl
    change r ≤ value (param i) (sample l)+ε
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right mp).mp; grind +distrib only

private def searchFloor (test : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0,lo,_ => lo
  | fuel+1,lo,width =>
    if width=0 then lo else
      let step := width/2+1
      if test (lo+step) then searchFloor test fuel (lo+step) (width-step)
      else searchFloor test fuel lo (step-1)

private theorem searchFloor_spec {test : Nat → Bool} {r : Nat} (ok : ∀ k, test k = true ↔ k≤r)
    (fuel lo w : Nat) (fw : w≤fuel) (lr : lo≤r) (rw' : r≤lo+w) : searchFloor test fuel lo w=r := by
  induction fuel generalizing lo w with
  | zero => change lo=r; omega
  | succ fuel ih =>
    simp only [searchFloor]; split
    · omega
    · split
      next yes => exact ih _ _ (by omega) ((ok _).mp yes) (by omega)
      next no =>
        have bound : ¬lo+(w/2+1)≤r := fun h => no ((ok _).mpr h)
        exact ih _ _ (by omega) lr (by omega)

/-- Exact floor of `m` times the indicated algebraic parameter plus `o`
for `m>0` and `0≤o≤1`, by bounded binary search using rational arithmetic. -/
def floorParam (i : Fin 5) (m : Nat) (o : Rat) : Nat :=
  searchFloor (belowTest i m o) (m+2) 0 (m+2)

theorem floorParam_eq (i : Fin 5) {m : Nat} (hm : 0<m) (o : Rat) (o0 : 0≤o) (o1 : o≤1) :
    floorParam i m o = rounded i m o := by
  let r := rounded i m o
  obtain ⟨good,bad⟩ := floorAtRoot i m o o0 o1
  have down {a b : Nat} (ab : a≤b) (h : below i m o b) : below i m o a := by
    intro j ε ep
    obtain ⟨t,ht,le⟩ := h j ε ep
    exact ⟨t,ht,Rat.le_trans (Rat.natCast_le_natCast.mpr ab) le⟩
  have ok (k : Nat) : belowTest i m o k = true ↔ k≤r := by
    rw [belowTest_spec i hm]
    exact ⟨fun h => by
      apply Classical.byContradiction; intro kBig
      exact bad (down (show r+1≤k by omega) h),fun h => down h good⟩
  obtain ⟨v,hv,up,_⟩ := roundWitness i m hm o o0 o1
  have le := OrderedRing.mul_le_mul_of_nonneg_left (Rat.le_trans hv.2 (cellsUnit i).2.2)
    (Rat.natCast_nonneg (a := m))
  have cap : r≤m+2 := by
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_add]; change (r : Rat) ≤ m+2
    change (r : Rat) ≤ _ at up; grind only
  exact searchFloor_spec ok _ _ _ (Nat.le_refl _) (Nat.zero_le _) (by omega)

/-- The source's actual A,B,D,E,C cuts, residual AC count and DE count,
now executable with no real-number or classical-choice oracle. -/
def graphData (n : Nat) : Graph :=
  let a := floorParam 0 n (1/2); let b := floorParam 1 n (1/2)
  let d := floorParam 2 n (1/2); let e := floorParam 3 n (1/2)
  let p : Parts := ⟨a,b-a,n-e,d-b,e-d⟩
  let r := floorParam 4 (p.d*p.e) 0
  ⟨p,target n-(fixed p+r),r⟩

theorem graphData_eq (n : Nat) (hn : 100≤n) : graphData n = G n := by
  have nn : 0<n := by omega
  have ce (i : Fin 5) : floorParam i n (1/2) = cutSize n i :=
    floorParam_eq i nn _ (by decide +kernel) (by decide +kernel)
  unfold graphData
  simp only [ce]
  change (let p := parts n
          let r := floorParam 4 (p.d*p.e) 0
          (⟨p,target n-(fixed p+r),r⟩ : Graph)) = G n
  have sz := (balance n hn).sizes
  have rp : 0<(parts n).d*(parts n).e := Nat.mul_pos sz.2.2.2.1 sz.2.2.2.2
  dsimp only; rw [floorParam_eq 4 rp _ (by decide) (by decide)]; rfl

/- In a row interval `[l,h)`, column `j` appears precisely when the count
of residues `j` in `[0,h)` exceeds its count in `[0,l)`. Thus an adjacency
query need not enumerate even a single block's edge list. -/
private theorem row_window {u v k i j : Nat} (hi : i<u) (hj : j<v) :
    Wire.colsize v (Wire.start u k i) j < Wire.colsize v (Wire.start u k (i+1)) j ↔
    ∃ t, t<k ∧ Wire.row u k t=i ∧ t%v=j := by
  have up : 0<u := by omega
  have vp : 0<v := by omega
  let l := Wire.start u k i; let h := Wire.start u k (i+1)
  have span : l+Wire.rowsize u k i=h := Wire.rowSlots u k i
  constructor
  · intro increase
    let c := Wire.colsize v l j; let t := j+v*c
    have th : t<h := (Wire.colSlots vp hj).mpr increase
    have tl : l≤t := by
      apply Nat.le_of_not_gt; intro bad
      have no : c<c := (Wire.colSlots vp hj).mp bad
      exact Nat.lt_irrefl _ no
    have row := (Wire.rowNumbering (k := k) up hi t).mpr ⟨t-l,by omega,by omega⟩
    exact ⟨t,row.1,row.2,by simp [t,Nat.add_mod,Nat.mod_eq_of_lt hj]⟩
  · rintro ⟨t,ht,ri,cj⟩
    obtain ⟨s,hs,eq⟩ := (Wire.rowNumbering up hi t).mp ⟨ht,ri⟩
    change t=l+s at eq
    have col := Nat.mod_add_div t v
    rw [cj] at col
    have high : t/v < Wire.colsize v h j := (Wire.colSlots vp hj).mp (by omega)
    have low : ¬t/v < Wire.colsize v l j := fun b => by
      have bad := (Wire.colSlots vp hj).mpr b; omega
    change Wire.colsize v l j < Wire.colsize v h j; omega

private def forward (g : Graph) (b : Block) (x y : Key) : Bool :=
  let u := size g.p (ends b).1; let v := size g.p (ends b).2
  decide (x.1=(ends b).1 ∧ y.1=(ends b).2 ∧ x.2<u ∧ y.2<v ∧
    Wire.colsize v (Wire.start u (g.k b) x.2) y.2 <
    Wire.colsize v (Wire.start u (g.k b) (x.2+1)) y.2)

private theorem forward_spec {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) (b : Block) (x y : Key) :
    forward g b x y=true ↔ ∃ t, t<g.k b ∧ g.edge b t=(x,y) := by
  unfold forward; rw [decide_eq_true_eq]
  constructor
  · rintro ⟨xb,yb,xi,yj,inc⟩
    obtain ⟨t,ht,row,col⟩ := (row_window xi yj).mp inc
    refine ⟨t,ht,Prod.ext (Prod.ext xb.symm row) (Prod.ext yb.symm col)⟩
  · rintro ⟨t,ht,eq⟩
    have xb := congrArg (fun p : Key × Key => p.1.1) eq
    have yb := congrArg (fun p : Key × Key => p.2.1) eq
    have xj := congrArg (fun p : Key × Key => p.1.2) eq
    have yj := congrArg (fun p : Key × Key => p.2.2) eq
    have valid := edgeValid h b ht
    rw [eq] at valid
    obtain ⟨vx,vy⟩ := valid
    change (ends b).1=x.1 at xb; change (ends b).2=y.1 at yb
    change x.2<size g.p x.1 at vx; change y.2<size g.p y.1 at vy
    rw [← xb] at vx; rw [← yb] at vy
    exact ⟨xb.symm,yb.symm,vx,vy,(row_window vx vy).mpr ⟨t,ht,xj,yj⟩⟩

/-- Boolean adjacency in six arithmetic block tests per orientation.
`graphData n` can be shared across queries. -/
def dataAdjacent (g : Graph) (x y : Key) : Bool :=
  blocks.any (fun b => forward g b x y || forward g b y x)

private theorem data_adj {n : Nat} {g : Graph} (h : Balance n g.p g.m g.r) (x y : Key) :
    dataAdjacent g x y = true ↔ g.Adj x y := by
  simp only [dataAdjacent,List.any_eq_true,blocks_all,true_and,Bool.or_eq_true,forward_spec h,Graph.Adj]
  constructor
  · rintro ⟨b,⟨t,ht,e⟩|⟨t,ht,e⟩⟩
    · exact ⟨b,t,ht,Or.inl e⟩
    · exact ⟨b,t,ht,Or.inr e⟩
  · rintro ⟨b,t,ht,e|e⟩
    · exact ⟨b,Or.inl ⟨t,ht,e⟩⟩
    · exact ⟨b,Or.inr ⟨t,ht,e⟩⟩

def adjacent (n : Nat) (u v : Fin n) : Bool :=
  let g := graphData n
  dataAdjacent g (unlabel g.p u.val) (unlabel g.p v.val)

theorem adjacent_iff (n : Nat) (hn : 100≤n) (u v : Fin n) :
    adjacent n u v = true ↔ (graph n).Adj u v := by
  unfold adjacent; rw [graphData_eq n hn]; exact data_adj (balance n hn) _ _

private theorem direct_symm (g : Graph) (x y : Key) : dataAdjacent g x y = dataAdjacent g y x := by
  exact congrArg (fun f => blocks.any f) (funext (fun b => Bool.or_comm (forward g b x y) _))
private theorem direct_loopless (g : Graph) (x : Key) : ¬dataAdjacent g x x = true := by
  have different : ∀ b : Block, (ends b).1 ≠ (ends b).2 := by decide +kernel
  simp only [dataAdjacent,List.any_eq_true,blocks_all,true_and,Bool.or_self,forward,decide_eq_true_eq]
  rintro ⟨b,l,r,_⟩
  exact different b (l.symm.trans r)

/-- The graph itself has an executable adjacency relation. The domain
is `Fin n`; the two proof fields do not participate in evaluation. -/
def explicitGraph (n : Nat) : SimpleGraph n where
  Adj u v := adjacent n u v = true
  symm {_u _v} h := (direct_symm (graphData n) _ _).symm.trans h
  loopless _ := direct_loopless (graphData n) _

private theorem graph_ext {n : Nat} {H J : SimpleGraph n} (h : ∀ u v, H.Adj u v ↔ J.Adj u v) : H=J := by
  obtain ⟨a,hs,hi⟩ := H; obtain ⟨b,js,ji⟩ := J
  have e : a=b := funext (fun u => funext (fun v => propext (h u v)))
  subst b; rfl

theorem explicitGraph_eq (n : Nat) (hn : 100≤n) : explicitGraph n=graph n :=
  graph_ext (adjacent_iff n hn)

section Final
attribute [local instance] Semiring.natCast
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- The finite statement for the executable family, with actual edge and
neighbor counts, the exact isolated septic coefficient and the additive five. -/
theorem sharpness (n : Nat) (hn : 100≤n) {y : F} (hy : IsY0 y) :
    let H := explicitGraph n
    H.edgeCount = n^2/4+1 ∧ 4*H.edgeCount > n^2 ∧
    (∃ u v w, H.Triangle u v w) ∧
    (∀ u v w, H.Triangle u v w → (H.score u v w : F) < y*(n : F)+5) ∧
    (H.maximum : F) < y*(n : F)+5 := by
  dsimp only; rw [explicitGraph_eq n hn]
  exact ⟨edge_count n hn,above_turan n hn,exists_triangle n hn,
    finite_upper_field hy n hn,maximum_upper_field hy n hn⟩

/-- The same executable family, not a second or re-optimized sequence. -/
theorem sharpness_limsup (arch : ∀ x : F, ∃ k : Nat, x < (k : F)) {y b : F} (hy : IsY0 y)
    (hb : y≤b) (ε : F) (ep : 0<ε) :
    ∃ N : Nat, 100 ≤ N ∧ ∀ n ≥ N, ((explicitGraph n).maximum : F)/(n : F) < b+ε := by
  obtain ⟨N,hN,bound⟩ := limsup_field arch hy hb ε ep
  exact ⟨N,hN,fun n hn => by rw [explicitGraph_eq n (Nat.le_trans hN hn)]; exact bound n hn⟩

end Final

-- A small independent check of the executable cuts and edge budgets from §5.
example : (graphData 100).p.a=43 ∧ (graphData 100).p.b=24 ∧ (graphData 100).p.c=7 ∧
    (graphData 100).p.d=13 ∧ (graphData 100).p.e=13 ∧ (graphData 100).m=133 ∧
    (graphData 100).r=50 := by decide +kernel


end Erdos1033.SharpnessConstruction
