import Erdos1033.StepKKTToLeaf4MiddleShort
import Erdos1033.StepKKTToLeaf4MarkedGeometry
import Erdos1033.MarkedGraphonToUpperCutoffLawsV2
import Erdos1033.StepKKTToLeaf4TinyBills

/-! Finite paid marks and further bounds for the middle-short branch. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

noncomputable section
namespace Erdos1033.Leaf4MiddleShortRemainder

open Classical Lean.Grind FiniteGraphToStarLaws ExtremalKKT
open StepGraphonMaximizationToKKT UnconditionalAdmissibleKKT
open StepKKTToLeaf4MiddleShort StepKKTToLeaf4MiddleShort.StepKKTMiddleShortContext
open KKTToSection (Leaf4MarkedStep)
open Leaf4RawBills (Kind Mark State)
open SupportIndexedMarkLawsAndMoments (PosSupp IsSlotPerm posSuppList)

variable {K : Nat} (C : StepKKTMiddleShortContext K)

private theorem sumList {n : Nat} (f : Fin n → R) :
    fsum f = (List.finRange n).foldr (fun i r => f i+r) 0 := by
  unfold fsum; generalize List.finRange n=l
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (fun r => f i+r) ih

private theorem sumGet {X : Type} (l : List X) (f : X → R) :
    fsum (fun k : Fin l.length => f (l.get k)) = l.foldr (fun i r => f i+r) 0 := by
  have ids : (List.finRange l.length).map l.get=l := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂; simp
  rw [sumList,← List.foldr_map (f := l.get) (g := fun i r => f i+r),ids]

private abbrev ix := Fin (posSuppList C.w).length
private abbrev atomAt (r : ix C) : PosSupp C.w := (posSuppList C.w).get r
private abbrev massAt (r : ix C) := C.wt (atomAt C r).val

private theorem integralIndex (f : Triple K → R) :
    mean (massAt C) (fun r => f (atomAt C r).val) = tripleIntegral C.wt f := by
  unfold mean
  change fsum (fun r : ix C => (fun z : PosSupp C.w => C.wt z.val*f z.val) ((posSuppList C.w).get r)) = _
  exact (sumGet (posSuppList C.w) (fun z => C.wt z.val*f z.val)).trans
    ((SupportIndexedMarkLawsAndMoments.posSuppIntegral_eq_list_sum C.w (fun z => f z.val)).symm.trans
      (SupportIndexedMarkLawsAndMoments.posSuppIntegral_lift C.wt_nonneg f).1)

private def tag (τ : Triple K) : Kind :=
  if C.isU τ then .mixed else if C.isQ τ then .wing else .ordinary

private def roles (z : Mark (Fin K)) : Prop :=
  match z.kind with
  | .mixed => C.isH z.i ∧ C.isB z.j ∧ C.isL z.l
  | .wing => C.isH z.i ∧ C.d z.j+C.d z.l=C.m+C.t ∧ C.d z.l≤C.d z.j ∧ C.d z.j≤C.t
  | .ordinary => C.d z.i<C.D ∧ C.d z.j<C.D ∧ C.d z.l<C.D
  | _ => False

private theorem sortedExists (τ : Triple K) (hp : 0<C.wt τ) :
    ∃ z, z.kind=tag C τ ∧ IsSlotPerm τ z ∧ roles C z := by
  rcases τ with ⟨i,j,k⟩
  by_cases hu : C.isU (i,j,k)
  · have eq : tag C (i,j,k)=.mixed := ite_eq_left hu
    have mk (h v l : Fin K) (hh : C.isH h) (hv : C.isB v) (hl : C.isL l)
        (pm : IsSlotPerm (i,j,k) ⟨.mixed,h,v,l⟩) :
        ∃ z, z.kind=tag C (i,j,k) ∧ IsSlotPerm (i,j,k) z ∧ roles C z :=
      ⟨⟨.mixed,h,v,l⟩,eq.symm,pm,hh,hv,hl⟩
    rcases C.isU_slots hp hu with ⟨hl,⟨hh,hv⟩|⟨hv,hh⟩⟩ |
      ⟨hl,⟨hh,hv⟩|⟨hv,hh⟩⟩ | ⟨hl,⟨hh,hv⟩|⟨hv,hh⟩⟩
    all_goals exact mk _ _ _ hh hv hl (by simp [IsSlotPerm])
  · by_cases hq : C.isQ (i,j,k)
    · have eq : tag C (i,j,k)=.wing := by simp [tag,hu,hq]
      have mk (h x y : Fin K) (hh : C.isH h) (sx : C.m<C.d x) (sy : C.m<C.d y)
          (sum : C.d x+C.d y=C.t+C.m)
          (a : IsSlotPerm (i,j,k) ⟨.wing,h,x,y⟩) (b : IsSlotPerm (i,j,k) ⟨.wing,h,y,x⟩) :
          ∃ z, z.kind=tag C (i,j,k) ∧ IsSlotPerm (i,j,k) z ∧ roles C z := by
        rcases Std.le_total (a:=C.d x) (b:=C.d y) with l|l
        · exact ⟨⟨.wing,h,y,x⟩,eq.symm,b,hh,by grind only,l,by grind only⟩
        · exact ⟨⟨.wing,h,x,y⟩,eq.symm,a,hh,by grind only,l,by grind only⟩
      rcases C.isQ_slots hp hq with ⟨h,_,_,x,y,s⟩ | ⟨h,_,_,x,y,s⟩ | ⟨h,_,_,x,y,s⟩
      all_goals exact mk _ _ _ h x y s (by simp [IsSlotPerm]) (by simp [IsSlotPerm])
    · have d := C.isW_bounds hp ⟨hu,hq⟩
      exact ⟨⟨.ordinary,i,j,k⟩,by simp [tag,hu,hq],.inl ⟨rfl,rfl,rfl⟩,d.2.1,d.2.2.2.1,d.2.2.2.2.2⟩

private def markAt (r : ix C) := (sortedExists C (atomAt C r).val (atomAt C r).property).choose
private theorem markSpec (r : ix C) :
    (markAt C r).kind=tag C (atomAt C r).val ∧ IsSlotPerm (atomAt C r).val (markAt C r) ∧
      roles C (markAt C r) := (sortedExists C _ (atomAt C r).property).choose_spec

private theorem mixedAnchor :
    ∃ h j : Fin K, C.isH h ∧ C.d j=C.t ∧ Tight C.μ C.W C.β (h,j,C.botAnchor) := by
  let l := C.botAnchor
  have pos : 0<C.p l := (show C.p l=C.q from C.hbot_price).symm ▸ C.q_pos
  have nz : 0 < fsum (fun i => fsum (fun j => C.wt (l,i,j))) := by
    apply Std.not_le.mp; intro no
    have eq := (C.face.prices l).2
    have inv := Field.IsOrdered.inv_pos_iff.mpr (C.hp l)
    have pp : 0<(3:R)/C.μ l := by
      rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos (by grind only) inv
    have hn := OrderedRing.mul_le_mul_of_nonneg_left no (Std.le_of_lt pp)
    change C.p l = (3/C.μ l) * fsum (fun i => fsum (fun j => C.wt (l,i,j))) at eq
    grind only
  obtain ⟨i,hi⟩ := (fsum_pos_iff fun i => fsum_nonneg fun j => C.wt_nonneg (l,i,j)).mp nz
  obtain ⟨j,hj⟩ := (fsum_pos_iff fun j => C.wt_nonneg (l,i,j)).mp hi
  obtain ⟨li,ij,jl⟩ := C.wt_pos_occ hj
  have su := C.wt_pos_sum hj
  rcases C.hbot_mixed l i j hj C.hbot_deg with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨i,j,a,b,⟨ij,jl,li⟩,by change C.d i+C.d j+C.d l=C.β; unfold slots at su; grind only⟩
  · exact ⟨j,i,b,a,⟨C.symW i j ▸ ij,C.symW l i ▸ li,C.symW j l ▸ jl⟩,
      by change C.d j+C.d i+C.d l=C.β; unfold slots at su; grind only⟩

/-- This is the ordinary cheap-filling clause of the canonical master star; it
is used only to instantiate the existing marked-step API. -/
def BottomFilling : Prop := ∀ i, C.p i < C.A → C.W C.botAnchor i=1

private def indexedStep (half : C.ρ=1/2) (fill : BottomFilling C) :
    Leaf4MarkedStep K (posSuppList C.w).length R := by
  let h := (mixedAnchor C).choose
  let j := (mixedAnchor C).choose_spec.choose
  have dh : C.isH h := (mixedAnchor C).choose_spec.choose_spec.1
  have dh' : C.d h=C.D := dh
  have dl : C.d C.botAnchor=C.m := C.hbot_deg
  have dj : C.d j=C.t := (mixedAnchor C).choose_spec.choose_spec.2.1
  have tight := (mixedAnchor C).choose_spec.choose_spec.2.2
  have cost (i) : rowCost C.μ C.W C.p i=1/2-C.β*C.s := by rw [← half]; exact C.rows i
  refine {
    μ := C.μ, μ_pos := C.hp, μ_one := C.one, W := C.W, W_sym := C.symW, W_box := C.feas.2.1,
    β := C.β, W_cap := C.capW, w := C.w, w_supp := C.face.support, edge_price_le := C.face.signs.occupied,
    h, j, l := C.botAnchor, anchor_tight := tight, density_half := half, q := C.q,
    q_half := C.hq_bounds.1, q_lt_one := C.hq_bounds.2, price_le_q := C.hp_le, price_l := C.hbot_price,
    deg_range := fun i => ⟨Std.le_trans (Std.le_of_eq dl) (C.hm_le i),
      Std.le_trans (C.hD_ge i) (Std.le_of_eq dh'.symm)⟩,
    deg_order := ⟨by change C.d C.botAnchor<C.d j; rw [dl,dj]; exact C.m_lt_t,
      by change C.d j<C.d h; rw [dj,dh']; exact C.t_lt_D⟩,
    anchor_cost := ⟨cost h,cost j,cost _⟩, bridge := C.isB,
    highMiss := fun i hi => C.W_top_vanish dh (dj ▸ hi),
    tieBridge := fun i di hit => ⟨di.trans dj,h,dh,hit⟩,
    bottom_filling := fun i => ⟨fill i,?_⟩, marks := markAt C, mw := massAt C,
    mw_nonneg := fun r => C.wt_nonneg _, marks_occ := ?_, marks_tight := ?_,
    marks_marginal := ?_, marks_mass := ?_, marks_support := ?_ }
  · intro expensive
    apply Std.le_antisymm _ (C.W_nonneg _ _); apply Std.not_lt.mp; intro hit
    have p := C.face.signs.occupied _ _ hit
    change C.p C.botAnchor+C.p i≤1 at p; rw [show C.p C.botAnchor=C.q from C.hbot_price] at p
    change 1-C.q<C.p i at expensive; grind only
  · intro r
    have ⟨a,b,c⟩ := (markSpec C r).2.1.occupied_edges C.symW (C.wt_pos_occ (atomAt C r).2)
    exact ⟨a,c,C.symW _ _ ▸ b⟩
  · intro r
    exact ((markSpec C r).2.1.total_eq C.d).trans (C.wt_pos_sum (atomAt C r).2)
  · intro f
    rw [← table_test,← integralIndex C]
    exact fsum_congr fun r => congrArg (massAt C r * ·) ((markSpec C r).2.1.total_eq f).symm
  · have e := (integralIndex C (fun _ => 1)).trans C.total_wt
    simpa only [mean,Semiring.mul_one] using e
  · intro r
    have s := (markSpec C r).2.2
    dsimp only [roles] at s
    cases k : (markAt C r).kind <;> rw [k] at s
    · exact ⟨s.1.trans dh.symm,s.2.1,C.hL_sat _ s.2.2⟩
    · change C.d _+C.d _=C.d C.botAnchor+C.d j ∧ _ ∧ C.d _≤C.d j
      rw [dl,dj]; exact s.2
    · contradiction
    · change C.d _<C.d h ∧ C.d _<C.d h ∧ C.d _<C.d h
      rw [dh']; exact s
    · contradiction

private def rawState : State R :=
  ⟨3/2-C.β,C.s,C.q,C.D+C.t-1,C.D-1/2,C.b,C.wM⟩

private theorem stateEq (half : C.ρ=1/2) (fill : BottomFilling C) :
    (indexedStep C half fill).state=rawState C := by
  have dh := (mixedAnchor C).choose_spec.choose_spec.1
  have dj := (mixedAnchor C).choose_spec.choose_spec.2.1
  change C.d _=C.D at dh
  have mb : mean (massAt C) (fun r => (markAt C r).kind.b)=C.b := by
    change _ = tripleIntegral C.wt (C.indT C.isU)
    rw [← integralIndex C (C.indT C.isU)]
    refine fsum_congr fun r => congrArg (massAt C r * ·) ?_
    change (markAt C r).kind.b=C.indT C.isU (atomAt C r).val
    rw [(markSpec C r).1]
    unfold tag indT
    split
    · rfl
    · split <;> rfl
  have mw : mean (massAt C) (fun r => (markAt C r).kind.w)=C.wM := by
    change _ = tripleIntegral C.wt (C.indT C.isW)
    rw [← integralIndex C]
    refine fsum_congr fun r => congrArg (massAt C r * ·) ?_
    change (markAt C r).kind.w=C.indT C.isW (atomAt C r).val
    rw [(markSpec C r).1]
    unfold tag indT isW
    split <;> rename_i hh
    · split <;> first | rfl | contradiction | grind only
    · split <;> split <;> first | rfl | contradiction | grind only
  change State.mk (3/2-C.β) C.s C.q
    (C.d (mixedAnchor C).choose+C.d (mixedAnchor C).choose_spec.choose-1)
    (C.d (mixedAnchor C).choose-1/2)
    (mean (massAt C) (fun r => (markAt C r).kind.b))
    (mean (massAt C) (fun r => (markAt C r).kind.w)) = _
  rw [dh,dj,mb,mw]; rfl

private theorem rawCoords (half : C.ρ=1/2) :
    (rawState C).D=C.D ∧ (rawState C).t=C.t ∧ (rawState C).m=C.m ∧
      (rawState C).c=C.c ∧ (rawState C).V=C.V_0-(C.D-C.t)*C.Z_phys ∧
      (rawState C).a=C.a ∧ (rawState C).Q=C.Q ∧ (rawState C).e=C.e_π ∧
      (rawState C).α=C.α_phys := by
  have part := C.mass_partition
  have sum := C.Dtm_eq_β
  rw [C.V_0_eq]
  dsimp only [rawState,State.D,State.t,State.m,State.c,State.β,State.V,State.V₀,State.N,
    State.k,State.Z,State.A,State.a,State.Q,State.α,State.e,
    a,c,dx,uρ,Z_phys,A,e_π,dg,u,α_phys]
  rw [half]; grind only

/-- Two of the missing rows follow from the finite product proof, after indexing
the *actual* positive atoms, not assuming its marked-step input. -/
theorem spread_and_twice (half : C.ρ=1/2) (fill : BottomFilling C)
    (bp seen star : R) :
    (C.physicalData bp seen star).spread2998 ∧ (C.physicalData bp seen star).twiceAL := by
  let S := indexedStep C half fill
  have se : S.state=rawState C := stateEq C half fill
  obtain ⟨_,_,_,cc,vv,aa,qq,ee,al⟩ := rawCoords C half
  have cost (i) : rowCost S.μ S.W (price S.μ S.w) i=S.state.c := by
    rw [se,cc]; exact C.rows i
  have mix (r : ix C) (m : (S.marks r).kind=.mixed) : S.observables.deg (S.marks r).j=S.state.t := by
    rw [se,(rawCoords C half).2.1]
    have a := (markSpec C r).2.2
    change (markAt C r).kind=.mixed at m
    unfold roles at a; rw [m] at a
    exact a.2.1.1
  have sp := C.spoke_payments (S := C.b+C.e_π) (H := C.α_phys-C.Q) (B := 0)
    (fun _ _ h j e => C.HB_L_pi_sum_ge h j.1 e)
    (fun _ h => C.top_L_pi_ge_alpha_sub_Q h) (fun i _ => C.L_pi_nonneg i)
  have pay := StepKKTToLeaf4TinyBills.wings_of_equal_row_cost S cost mix
    (by rw [se,(rawCoords C half).1,(rawCoords C half).2.1]; exact C.Dt_gt_one)
    (by rw [se,qq,al,(rawCoords C half).2.2.1,cc,ee]; change _ ≤ C.b*(C.m-C.c-C.b-C.e_π)
        unfold C_phys at sp; grind only)
  change NonStripPart2.WingPayments S.state at pay
  rw [se] at pay
  obtain ⟨_,_,spread,bill⟩ := pay
  have f : (rawState C).F=C.t-C.m := by unfold State.F; rw [(rawCoords C half).2.1,(rawCoords C half).2.2.1]
  have ex : 3*C.s-C.A+(rawState C).Γ≤C.E_phys := by
    unfold State.Γ; rw [cc,(rawCoords C half).2.2.1,C.E_phys_eq,C.Γ_phys_eq]
    change 3*C.s-C.A+(C.c-C.q*C.m)≤_; have := C.blk_nonneg; grind only
  have scale := OrderedRing.mul_le_mul_of_nonneg_left ex
    (OrderedRing.mul_nonneg (show 0≤C.t-C.m by have := C.m_lt_t; grind only) (Std.le_of_lt C.q_pos))
  rw [f,aa,vv,al] at spread
  rw [f,aa,qq,vv,al] at bill
  change C.T*C.a*((C.t-C.m)-(C.s-C.α_phys+C.wM))≤_ at spread
  change 0 ≤ 2*C.A*(C.V_0-(C.D-C.t)*C.Z_phys)-2*C.T*(C.t-C.m)*C.Q+
    (C.t-C.m)*(C.q*(3*C.s-C.A+(rawState C).Γ)-C.T*C.b)+
    C.T*(C.a*(C.s-C.α_phys+C.wM)-C.b*(C.t-C.m)) at bill
  have part : C.a+C.wM=C.s := C.mass_partition
  have nd := C.L_nonneg
  have extra := C.V_0_eq
  change C.V_0=(C.q-3*C.s)*(C.D-C.ρ)-(3*C.ρ-C.β)*C.s at extra
  constructor
  · change C.T*C.a*posR (C.a+(C.t-C.m)-2*C.s+C.α_phys)≤_
    change _ ≤ (C.q-3*C.s)*(C.D-C.ρ)-(3*C.ρ-C.β)*C.s-(C.D-C.t)*C.Z_phys
    unfold posR; split <;> grind only
  · change (2*C.T*C.a-C.q*C.E_phys)*(C.t-C.m)-C.T*C.a*(2*C.s-C.α_phys-C.a)≤
      2*C.A*((C.q-3*C.s)*(C.D-C.ρ)-(3*C.ρ-C.β)*C.s-(C.D-C.t)*C.Z_phys)
    have aid : C.a=C.b+C.Q := rfl
    rw [show C.wM=C.s-C.a by grind only,show C.Q=C.a-C.b by grind only] at bill
    rw [← extra]
    grind only

private abbrev av := SupportIndexedMarkLawsAndMoments.vertexMoment C.μ C.hp
private abbrev ti := tripleIntegral C.wt

private theorem monoT {f g : Triple K → R} (h : ∀ τ, 0<C.wt τ → f τ≤g τ) :
    ti C f≤ti C g := by
  unfold ti tripleIntegral
  refine fsum_mono fun i => fsum_mono fun j => fsum_mono fun k => ?_
  by_cases p : 0<C.wt (i,j,k)
  · exact OrderedRing.mul_le_mul_of_nonneg_left (h _ p) (Std.le_of_lt p)
  · have z := Std.le_antisymm (Std.not_lt.mp p) (C.wt_nonneg (i,j,k)); rw [z]; grind only

private theorem addT (f g : Triple K → R) :
    ti C (fun t => f t+g t) = ti C f+ti C g := by
  simp only [ti,tripleIntegral,← fsum_add]
  exact fsum_congr fun i => fsum_congr fun j => fsum_congr fun k => by grind only

private theorem scaleT (a : R) (f : Triple K → R) :
    ti C (fun t => a*f t) = a*ti C f := by
  simp only [ti,tripleIntegral,← fsum_scale]
  exact fsum_congr fun i => fsum_congr fun j => fsum_congr fun k => by grind only

private theorem mulDiv {x : R} (h : 0<x) (y : R) : x*(y/x)=y := by
  rw [CommSemiring.mul_comm,Field.div_mul_cancel (Ne.symm (Std.ne_of_lt h))]

private theorem ratioNN {x y : R} (h : 0≤x) (p : 0<y) : 0≤x/y := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg h (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr p))

private def G (i : Fin K) := posR (C.p i-C.A)/C.p i
private def g (i : Fin K) := (C.q-C.p i)/C.p i
private def gc (i : Fin K) := g C i*(C.D-C.d i)

private theorem cheapG {i : Fin K} (h : C.p i≤C.A) : G C i=0 := by
  unfold G; rw [posR_of_nonpos (by grind only),Field.div_eq_mul_inv,Semiring.zero_mul]

private theorem excessPaid : ti C (fun τ => slots τ (G C))=C.E_phys := by
  rw [show ti C (fun τ => slots τ (G C)) = _ from (C.pi_integral _).symm]
  refine fsum_congr fun i => congrArg (C.μ i * ·) ?_
  change C.p i*G C i=posR (C.p i-C.A)
  by_cases hp : 0<C.p i
  · exact mulDiv hp _
  · have z := Std.le_antisymm (Std.not_lt.mp hp) (C.p_nonneg i)
    rw [z,Semiring.zero_mul,posR_of_nonpos (by have := C.A_pos; grind only)]

private theorem deficitPaid : ti C (fun τ => slots τ (gc C))≤C.V_0 := by
  rw [show ti C (fun τ => slots τ (gc C)) = _ from (C.pi_integral _).symm]
  apply (av C).mono
  intro i
  change C.p i*gc C i≤(C.q-C.p i)*(C.D-C.d i)
  by_cases hp : 0<C.p i
  · unfold gc g; rw [← Semiring.mul_assoc,mulDiv hp]; exact Std.le_refl _
  · have z := Std.le_antisymm (Std.not_lt.mp hp) (C.p_nonneg i)
    rw [z,Semiring.zero_mul]
    exact OrderedRing.mul_nonneg (by have := C.q_pos; grind only) (by have := C.hD_ge i; grind only)

private theorem arrange (f : Fin K → R) (τ : Triple K) :
    ∃ z : Mark (Fin K), IsSlotPerm τ z ∧ f z.l≤f z.j ∧ f z.j≤f z.i := by
  rcases τ with ⟨i,j,k⟩
  rcases Std.le_total (a:=f i) (b:=f j) with ij|ji
  · by_cases jk : f j≤f k
    · exact ⟨⟨.ordinary,k,j,i⟩,by simp [IsSlotPerm],ij,jk⟩
    · by_cases ik : f i≤f k
      · exact ⟨⟨.ordinary,j,k,i⟩,by simp [IsSlotPerm],ik,by grind only⟩
      · exact ⟨⟨.ordinary,j,i,k⟩,by simp [IsSlotPerm],by grind only,ij⟩
  · by_cases ik : f i≤f k
    · exact ⟨⟨.ordinary,k,i,j⟩,by simp [IsSlotPerm],ji,ik⟩
    · by_cases jk : f j≤f k
      · exact ⟨⟨.ordinary,i,k,j⟩,by simp [IsSlotPerm],jk,by grind only⟩
      · exact ⟨⟨.ordinary,i,j,k⟩,by simp [IsSlotPerm],by grind only,ji⟩

private theorem permAll {τ : Triple K} {z : Mark (Fin K)} {P : Fin K → Prop}
    (pm : IsSlotPerm τ z) :
    (P τ.1 ∧ P τ.2.1 ∧ P τ.2.2) ↔ (P z.i ∧ P z.j ∧ P z.l) := by
  rcases pm with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> grind only

/-- Every occupied top/bridge pair has a strictly positive bottom payment at
both ends, even before testing the top-only mass. -/
theorem spoke_surplus_pos : 0<C.e_π := by
  have ds := OrderedRing.mul_pos C.q_pos C.dg_pos
  have et := OrderedRing.mul_nonneg (Std.le_of_lt C.q_pos) C.η_nonneg
  have l := C.eLam_nonneg
  unfold eLam A at l; unfold e_π; grind only

private theorem spokeZero {i : Fin K} (exp : C.A<C.p i) : C.L_pi i=0 := by
  unfold L_pi mean
  rw [fsum_congr (g := fun _ => (0:R)) (fun v => ?_),fsum_const,Semiring.mul_zero]
  by_cases bot : C.isL v
  · have zv : C.W i v=0 := by
      apply Std.le_antisymm _ (C.W_nonneg i v); apply Std.not_lt.mp; intro hit
      have h := C.face.signs.occupied _ _ hit
      change C.p i+C.p v≤1 at h; rw [show C.p v=C.q from C.hL_sat _ bot] at h
      change 1-C.q<C.p i at exp; grind only
    change C.μ v*(C.p v*C.indV C.isL v*C.W i v)=0
    rw [zv]; grind only
  · simp only [indV,bot,ite_false,Semiring.mul_zero,Semiring.zero_mul]

theorem bridgeCheap {j : Fin K} (hj : C.isB j) : C.p j≤C.A := by
  apply Std.not_lt.mp; intro exp
  obtain ⟨h,hh,edge⟩ := hj.2
  have h := C.HB_L_pi_right_ge hh hj.1 edge
  rw [spokeZero C exp] at h; exact (Std.not_lt_of_ge h) (spoke_surplus_pos C)

private def bad (τ : Triple K) := C.indT C.isW_unc τ +
  (if C.Q<C.α_phys then 0 else C.indT C.isQ τ)

private theorem badPaid : ti C (bad C) = C.δ+(if C.Q<C.α_phys then 0 else C.Q) := by
  unfold bad; rw [addT]
  by_cases qa : C.Q<C.α_phys
  · simp only [qa,ite_true]
    have eq := scaleT C 0 (fun _ => (1:R))
    simp only [Semiring.zero_mul] at eq
    rw [eq]; rfl
  · simp only [qa,ite_false]; rfl

private theorem smallSlot {τ : Triple K} (hp : 0<C.wt τ) {z : Mark (Fin K)}
    (pm : IsSlotPerm τ z) (lo : C.p z.l≤C.p z.j) (hi : C.p z.j≤C.p z.i) :
    G C z.l≤C.T*bad C τ := by
  obtain ⟨pi,pj,pl⟩ := (permAll (P:=fun i => 0<C.p i) pm).mp (C.wt_pos_price_pos hp)
  obtain ⟨_,_,jl⟩ := pm.occupied_edges C.symW (C.wt_pos_occ hp)
  have sign : C.p z.j+C.p z.l≤1 := C.face.signs.occupied _ _ jl
  have atMost : G C z.l≤C.T := by
    by_cases small : C.p z.l≤C.A
    · rw [cheapG C small]; exact C.T_nonneg
    · have eq := mulDiv pl (posR (C.p z.l-C.A))
      change C.p z.l*G C z.l=posR (C.p z.l-C.A) at eq
      rw [posR_of_nonneg (by grind only)] at eq
      have non := OrderedRing.mul_nonneg (Std.le_of_lt C.A_pos) (show 0≤1-2*C.p z.l by grind only)
      apply Std.not_lt.mp; intro opp
      have mult := OrderedRing.mul_lt_mul_of_pos_left opp pl
      unfold A T at *; grind only
  have cheap (h : ¬ (C.A<C.p τ.1 ∧ C.A<C.p τ.2.1 ∧ C.A<C.p τ.2.2)) : G C z.l=0 :=
    cheapG C (Std.not_lt.mp (fun ex => h ((permAll (P:=fun i => C.A<C.p i) pm).mpr
      ⟨Std.lt_of_lt_of_le ex (Std.le_trans lo hi),Std.lt_of_lt_of_le ex lo,ex⟩)))
  by_cases hu : C.isU τ
  · have zh := cheap (by
      intro all
      rcases τ with ⟨i,j,k⟩
      rcases C.isU_slots hp hu with ⟨_,⟨_,b⟩|⟨b,_⟩⟩ | ⟨_,⟨_,b⟩|⟨b,_⟩⟩ | ⟨_,⟨_,b⟩|⟨b,_⟩⟩
      all_goals have cb := bridgeCheap C b; dsimp only at all; grind only)
    have nu : ¬C.isW_unc τ := fun h => h.1.1 hu
    have nq : ¬C.isQ τ := fun h => h.1 hu
    rw [zh]; simp [bad,indT,nu,nq]; grind only
  · by_cases hq : C.isQ τ
    · have nu : ¬C.isW_unc τ := fun h => h.1.2 hq
      by_cases qa : C.Q<C.α_phys
      · have zh := cheap (by
          intro all
          rcases hq.2 with a|a|a
          all_goals have ce := C.top_price_le_A_of_Q_lt_alpha qa a; grind only)
        rw [zh]; simp [bad,indT,nu,qa]; grind only
      · simp only [bad,indT,nu,hq,qa,ite_false,ite_true]; grind only
    · by_cases cen : C.isW_cen τ
      · have zh := cheap (by
          intro all
          rcases cen.2 with b|b|b
          all_goals have ce := bridgeCheap C b; grind only)
        have nu : ¬C.isW_unc τ := fun h => h.2 cen
        rw [zh]; simp [bad,indT,nu,hq]; grind only
      · have unc : C.isW_unc τ := ⟨⟨hu,hq⟩,cen⟩
        simp [bad,indT,unc,hq]; grind only

private theorem gap_order {x y : Fin K} (px : 0<C.p x) (py : 0<C.p y) (le : C.p y≤C.p x) :
    g C x≤g C y := by
  have eqx : C.p x*g C x=C.q-C.p x := mulDiv px _
  have eqy : C.p y*g C y=C.q-C.p y := mulDiv py _
  have gn : 0≤g C x := ratioNN (by have := C.hp_le x; grind only) px
  have paid := OrderedRing.mul_le_mul_of_nonneg_right le gn
  apply Std.not_lt.mp; intro rev
  have r := OrderedRing.mul_lt_mul_of_pos_left rev py; grind only

private theorem adjacent {x y : Fin K} (px : 0<C.p x) (py : 0<C.p y) (sign : C.p x+C.p y≤1) :
    C.A*G C y≤C.q*g C x := by
  have gx : 0≤g C x := ratioNN (by have := C.hp_le x; grind only) px
  by_cases h : C.p y≤C.A
  · rw [cheapG C h,Semiring.mul_zero]; exact OrderedRing.mul_nonneg (Std.le_of_lt C.q_pos) gx
  · have gy : 0≤G C y := ratioNN (posR_nonneg _) py
    have eqx : C.p x*g C x=C.q-C.p x := mulDiv px _
    have eqy : C.p y*G C y=C.p y-C.A := by
      unfold G; rw [mulDiv py,posR_of_nonneg (by grind only)]
    have x := OrderedRing.mul_le_mul_of_nonneg_right (C.hp_le x) gx
    have y := OrderedRing.mul_le_mul_of_nonneg_right (Std.not_le.mp h |> Std.le_of_lt) gy
    have a : C.A=1-C.q := rfl
    grind only

/-- At most one nonmaximum price uses the degree-deficit budget. A second
one only contributes on uncentered marks and on inactive top-only marks. -/
theorem refined_excess (bp seen star : R) : (C.physicalData bp seen star).refined3000 := by
  intro _
  let l := 3*C.D-C.β
  have ln : 0≤l := by dsimp only [l]; have := C.Dtm_eq_β; have := C.m_lt_t; have := C.t_lt_D; grind only
  have qn := Std.le_of_lt C.q_pos
  have an := Std.le_of_lt C.A_pos
  have pt (τ) (h : 0<C.wt τ) :
      C.q*C.A*l*slots τ (G C) ≤ C.T*C.A*l*1 + C.q*C.q*slots τ (gc C) +
        (C.q*C.A*l*C.T)*bad C τ := by
    obtain ⟨z,pm,lo,hi⟩ := arrange C.p τ
    have ⟨pi,pj,pl⟩ := (permAll (P:=fun i => 0<C.p i) pm).mp (C.wt_pos_price_pos h)
    have ⟨ij,_,_⟩ := pm.occupied_edges C.symW (C.wt_pos_occ h)
    have paid := adjacent C pi pj (C.face.signs.occupied _ _ ij)
    have rq := G_le_T_div_q C.hq_bounds.1 C.hq_bounds.2 pi (C.hp_le z.i)
    change G C z.i≤C.T/C.q at rq
    have gr := OrderedRing.mul_le_mul_of_nonneg_left rq qn
    rw [mulDiv C.q_pos] at gr
    have a := OrderedRing.mul_le_mul_of_nonneg_left gr (OrderedRing.mul_nonneg an ln)
    have b := OrderedRing.mul_le_mul_of_nonneg_left paid (OrderedRing.mul_nonneg qn ln)
    have c := OrderedRing.mul_le_mul_of_nonneg_left (smallSlot C h pm lo hi)
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg qn an) ln)
    have sum := (pm.total_eq C.d).trans (C.wt_pos_sum h)
    have dy := OrderedRing.mul_le_mul_of_nonneg_right (gap_order C pi pj hi)
      (show 0≤C.D-C.d z.j by have := C.hD_ge z.j; grind only)
    have dz := OrderedRing.mul_le_mul_of_nonneg_right (gap_order C pi pl (Std.le_trans lo hi))
      (show 0≤C.D-C.d z.l by have := C.hD_ge z.l; grind only)
    have cost : g C z.i*l ≤ z.total (gc C) := by
      unfold Mark.total at sum ⊢; unfold gc; dsimp only [l]; rw [← sum]; grind only
    have d := OrderedRing.mul_le_mul_of_nonneg_left cost (OrderedRing.mul_nonneg qn qn)
    rw [← pm.total_eq,← pm.total_eq]
    unfold Mark.total at d ⊢; grind only
  have e := monoT C pt
  have one : ti C (fun _ => 1)=C.s := C.total_wt
  rw [addT,addT,scaleT,scaleT,scaleT,scaleT,one,excessPaid,badPaid] at e
  have v := OrderedRing.mul_le_mul_of_nonneg_left (deficitPaid C) (OrderedRing.mul_nonneg qn qn)
  rw [C.V_0_eq] at v
  dsimp only [l] at e
  exact Std.le_trans e (by
    change _ ≤ C.T*C.A*(3*C.D-C.β)*C.s+C.q*C.q*((C.q-3*C.s)*C.dx-C.uρ*C.s)+
      C.q*C.A*(3*C.D-C.β)*C.T*(C.δ+if C.Q<C.α_phys then 0 else C.Q)
    grind only)

private theorem gnn {i : Fin K} (p : 0<C.p i) : 0≤g C i := ratioNN (by have := C.hp_le i; grind only) p
private theorem gcnn {i : Fin K} (p : 0<C.p i) : 0≤gc C i :=
  OrderedRing.mul_nonneg (gnn C p) (by have := C.hD_ge i; grind only)

private theorem cheapCost {i : Fin K} (p : 0<C.p i) (h : C.isB i) :
    (C.T/C.A)*(C.D-C.t)≤gc C i := by
  have ch := bridgeCheap C h
  have a := mulDiv C.A_pos C.T
  have b : C.p i*g C i=C.q-C.p i := mulDiv p _
  have n := ratioNN C.T_nonneg C.A_pos
  have paid := OrderedRing.mul_le_mul_of_nonneg_right ch n
  have bound : C.T/C.A≤g C i := by
    apply Std.not_lt.mp; intro opp
    have := OrderedRing.mul_lt_mul_of_pos_left opp p
    dsimp only [T,A] at *; grind only
  unfold gc; rw [h.1]
  exact OrderedRing.mul_le_mul_of_nonneg_right bound (by have := C.t_lt_D; grind only)

private theorem wingCost {x y : Fin K} (px : 0<C.p x) (py : 0<C.p y) (xy : 0<C.W x y)
    (sum : C.d x+C.d y=C.D+C.m) :
    C.T*((C.D-C.m)-absR (C.d x-C.d y))≤gc C x+gc C y := by
  have a := paired_g_weighted_ge C.hq_bounds.1 py px
    (show C.p y+C.p x≤1 from C.face.signs.occupied _ _ (C.symW x y ▸ xy))
    (C.hp_le y) (C.hp_le x) (show 0≤C.D-C.d y by have := C.hD_ge y; grind only)
    (show 0≤C.D-C.d x by have := C.hD_ge x; grind only)
  rw [show (C.D-C.d y)-(C.D-C.d x)=C.d x-C.d y by grind only,
    show (C.D-C.d y)+(C.D-C.d x)=C.D-C.m by grind only] at a
  change C.T*((C.D-C.m)-absR (C.d x-C.d y)) ≤ g C y*(C.D-C.d y)+g C x*(C.D-C.d x) at a
  change _ ≤ g C x*(C.D-C.d x)+g C y*(C.D-C.d y); grind only

/-- The reflected degree-deficit cost, with no price-separation or branch
condition: the chosen bridge and its two complementary slots are disjoint. -/
theorem reflected_degree_cost :
    C.T*posR ((C.D-C.m)*C.w_c-C.P_W)+(C.T/C.A)*(C.D-C.t)*(C.b+C.w_c)≤C.V_0 := by
  let k := (C.T/C.A)*(C.D-C.t)
  have pay (on : Bool) (τ : Triple K) (hp : 0<C.wt τ) :
      k*C.indT C.isU τ+(k+(if on then C.T else 0)*(C.D-C.m))*C.indT C.isW_cen τ+
      (-(if on then C.T else 0))*(C.indT C.isW_cen τ*C.wWingDiff τ)≤slots τ (gc C) := by
    rcases τ with ⟨i,j,l⟩
    obtain ⟨pi,pj,pl⟩ := C.wt_pos_price_pos hp
    have ni := gcnn C pi; have nj := gcnn C pj; have nl := gcnn C pl
    by_cases mix : C.isU (i,j,l)
    · have nc : ¬C.isW_cen (i,j,l) := fun h => h.1.1 mix
      simp only [indT,mix,nc,ite_true,ite_false,slots,Semiring.mul_zero,Semiring.zero_mul,Semiring.mul_one]
      rcases C.isU_slots hp mix with ⟨_,⟨_,b⟩|⟨b,_⟩⟩ | ⟨_,⟨_,b⟩|⟨b,_⟩⟩ | ⟨_,⟨_,b⟩|⟨b,_⟩⟩
      all_goals have paid := cheapCost C (by assumption) b; dsimp only [k]; grind only
    · by_cases cen : C.isW_cen (i,j,l)
      · have edges := C.wt_pos_occ hp
        have su := C.wt_pos_sum hp; dsimp only [slots] at su
        have ord := C.Dtm_eq_β
        have args {v x y : Fin K} (b : C.isB v) (pv : 0<C.p v) (px : 0<C.p x) (py : 0<C.p y)
            (edge : 0<C.W x y) (su : C.d v+C.d x+C.d y=C.β) :
            k+(if on then C.T else 0)*((C.D-C.m)-absR (C.d x-C.d y))≤gc C v+gc C x+gc C y := by
          have bc := cheapCost C pv b
          have wc := wingCost C px py edge (by have := b.1; grind only)
          have := gcnn C px; have := gcnn C py
          cases on <;> dsimp only [Bool.false_eq_true,ite_false,ite_true,k] <;> grind only
        simp only [indT,mix,cen,ite_true,ite_false,slots,wWingDiff,Semiring.mul_zero,Semiring.one_mul,
          Semiring.mul_one]
        by_cases h : C.isB i
        · rw [ite_eq_left h]; have := args h pi pj pl edges.2.1 su; grind only
        · simp only [h,ite_false]
          by_cases b : C.isB j
          · rw [ite_eq_left b]; have := args b pj pl pi edges.2.2 (by grind only); grind only
          · simp only [b,ite_false]
            have bl : C.isB l := by
              have dis : C.isB i ∨ C.isB j ∨ C.isB l := cen.2
              grind only
            have := args bl pl pi pj edges.1 (by grind only); grind only
      · simp only [indT,mix,cen,ite_false,slots,Semiring.mul_zero,Semiring.zero_mul]; grind only
  have int (on : Bool) := monoT C (pay on)
  have zero := int false; have full := int true
  simp only [addT,scaleT,Bool.false_eq_true,ite_false,ite_true] at zero full
  change k*C.b+(k+0*(C.D-C.m))*C.w_c+(-0)*C.P_W≤_ at zero
  change k*C.b+(k+C.T*(C.D-C.m))*C.w_c+(-C.T)*C.P_W≤_ at full
  have cap := deficitPaid C
  change _+k*(C.b+C.w_c)≤_
  unfold posR; split <;> grind only

private def bill3 (u v w : R) (τ : Triple K) :=
  u*C.indT C.isU τ+v*C.indT C.isQ τ+w*C.indT C.isW τ

private theorem bill3Paid (u v w : R) : ti C (bill3 C u v w)=u*C.b+v*C.Q+w*C.wM := by
  unfold bill3; rw [addT,addT,scaleT,scaleT,scaleT]; rfl

private theorem bill3cases (u v w : R) {τ : Triple K} :
    (C.isU τ → bill3 C u v w τ=u) ∧ (C.isQ τ → bill3 C u v w τ=v) ∧
      (C.isW τ → bill3 C u v w τ=w) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have nq : ¬C.isQ τ := fun q => q.1 h
    have nw : ¬C.isW τ := fun w => w.1 h
    simp only [bill3,indT,h,nq,nw,ite_true,ite_false]; grind only
  · have nw : ¬C.isW τ := fun w => w.2 h
    simp only [bill3,indT,h,h.1,nw,ite_true,ite_false]; grind only
  · simp only [bill3,indT,h,h.1,h.2,ite_true,ite_false]; grind only

private def cheapTops := ∀ i, C.isH i → C.p i≤C.A

private theorem cheap_or_jump : cheapTops C ∨ C.α_phys+2*C.b≤C.a := by
  by_cases ch : cheapTops C
  · exact .inl ch
  right
  obtain ⟨h,hh,exp⟩ : ∃ h, C.isH h ∧ C.A<C.p h := by
    apply Classical.byContradiction; intro na
    exact ch fun i hi => Std.not_lt.mp fun ex => na ⟨i,hi,ex⟩
  have zero := spokeZero C exp
  have mb {v} (b : C.isB v) : C.W h v=0 := by
    apply Std.le_antisymm _ (C.W_nonneg h v); apply Std.not_lt.mp; intro e
    have p := C.HB_L_pi_left_ge hh b.1 e; rw [zero] at p
    exact (Std.not_lt_of_ge p) (spoke_surplus_pos C)
  have ml {v} (b : C.isL v) : C.W h v=0 := by
    apply Std.le_antisymm _ (C.W_nonneg h v); apply Std.not_lt.mp; intro e
    have p : C.p h+C.p v≤1 := C.face.signs.occupied _ _ e
    rw [show C.p v=C.q from C.hL_sat _ b] at p
    change 1-C.q<C.p h at exp; grind only
  have pt (τ) (hp : 0<C.wt τ) : slots τ (C.W h)≤bill3 C 0 2 1 τ := by
    rcases τ with ⟨x,y,z⟩
    obtain ⟨m,q,w⟩ := bill3cases C 0 2 1 (τ:=(x,y,z))
    by_cases mix : C.isU (x,y,z)
    · rw [m mix]
      rcases C.isU_slots hp mix with ⟨l,⟨t,b⟩|⟨b,t⟩⟩ | ⟨l,⟨t,b⟩|⟨b,t⟩⟩ | ⟨l,⟨t,b⟩|⟨b,t⟩⟩
      all_goals dsimp only [slots]; rw [ml l,mb b,C.W_top_top_zero hh t]; grind only
    · by_cases wing : C.isQ (x,y,z)
      · rw [q wing]; exact C.top_slot_Q_le hh hp wing
      · rw [w ⟨mix,wing⟩]; exact C.top_slot_W_le hh hp ⟨mix,wing⟩
  have net := monoT C pt
  rw [bill3Paid,show ti C (fun τ => slots τ (C.W h)) = _ from (C.pi_integral _).symm] at net
  have row := C.paid_row h
  have eq := congrArg (mean C.μ) (funext fun i => show C.p i*C.W h i=C.W h i*C.p i by grind only)
  change mean C.μ (fun i => C.p i*C.W h i)≤_ at net
  rw [eq,row,show C.d h=C.D from hh] at net
  have part := C.mass_partition; change C.a+C.wM=C.s at part
  change C.D-C.c-C.s+2*C.b≤C.a
  have id : C.a=C.b+C.Q := rfl
  grind only

private theorem allCheap_excess (ch : cheapTops C) :
    C.E_phys≤C.T*(3*C.s-C.a)-(C.T*C.T/C.q)*C.b := by
  have paid (τ) (hp : 0<C.wt τ) : slots τ (G C)≤bill3 C (C.T/C.q) (2*C.T) (3*C.T) τ := by
    rcases τ with ⟨x,y,z⟩
    obtain ⟨px,py,pz⟩ := C.wt_pos_price_pos hp
    have edges := C.wt_pos_occ hp
    have pair {i j} (pi : 0<C.p i) (pj : 0<C.p j) (e : 0<C.W i j) :
        G C i+G C j≤2*C.T := paired_G_sum_le C.hq_bounds.1 C.hq_bounds.2 pi pj
        (C.hp_le i) (C.hp_le j) (C.face.signs.occupied _ _ e)
    have xy := pair px py edges.1; have yz := pair py pz edges.2.1; have zx := pair pz px edges.2.2
    have largest {i} (p : 0<C.p i) : G C i≤C.T/C.q := G_le_T_div_q C.hq_bounds.1 C.hq_bounds.2 p (C.hp_le i)
    obtain ⟨m,q,w⟩ := bill3cases C (C.T/C.q) (2*C.T) (3*C.T) (τ:=(x,y,z))
    by_cases mix : C.isU (x,y,z)
    · rw [m mix]
      rcases C.isU_slots hp mix with ⟨_,⟨t,b⟩|⟨b,t⟩⟩ | ⟨_,⟨t,b⟩|⟨b,t⟩⟩ | ⟨_,⟨t,b⟩|⟨b,t⟩⟩
      all_goals
        dsimp only [slots]; rw [cheapG C (ch _ t),cheapG C (bridgeCheap C b)]
        have := largest px; have := largest py; have := largest pz; grind only
    · by_cases wing : C.isQ (x,y,z)
      · rw [q wing]
        rcases wing.2 with t|t|t
        all_goals dsimp only [slots]; rw [cheapG C (ch _ t)]; grind only
      · rw [w ⟨mix,wing⟩]; dsimp only [slots]; grind only
  have pay := monoT C paid; rw [excessPaid,bill3Paid] at pay
  have qpos := C.q_pos
  have quot : C.T/C.q-2*C.T= -(C.T*C.T/C.q) := by
    have eq := mulDiv qpos C.T; have eq' := mulDiv qpos (C.T*C.T)
    apply Std.le_antisymm <;> apply Std.not_lt.mp <;> intro opp <;>
      have h := OrderedRing.mul_lt_mul_of_pos_left opp qpos <;> dsimp only [T] at * <;> grind only
  have part : C.a+C.wM=C.s := C.mass_partition
  have id : C.a=C.b+C.Q := rfl
  rw [show C.Q=C.a-C.b by grind only,show C.wM=C.s-C.a by grind only,
    show C.T/C.q=2*C.T-(C.T*C.T/C.q) by grind only] at pay
  grind only

private def rinv (i : Fin K) := 1/maxR C.A (C.p i)
private theorem invFacts (i : Fin K) : 0≤rinv C i ∧ C.p i*rinv C i≤1 ∧ 1/C.q≤rinv C i := by
  let m := maxR C.A (C.p i)
  have mp : 0<m := Std.lt_of_lt_of_le C.A_pos (maxR_ge_left _ _)
  have eq : m*rinv C i=1 := mulDiv mp _
  have n : 0≤rinv C i := ratioNN (by grind only) mp
  have n' := ratioNN (show (0:R)≤1 by grind only) C.q_pos
  have h := OrderedRing.mul_le_mul_of_nonneg_right (maxR_ge_right C.A (C.p i)) n
  have qm : m≤C.q := maxR_le (by have := C.hq_bounds.1; dsimp only [A]; grind only) (C.hp_le i)
  refine ⟨n,by change C.p i*rinv C i≤_; change C.p i*rinv C i≤m*rinv C i at h; grind only,?_⟩
  apply Std.not_lt.mp; intro rev
  have l := OrderedRing.mul_lt_mul_of_pos_left rev mp
  have r := OrderedRing.mul_le_mul_of_nonneg_right qm n'
  rw [mulDiv C.q_pos] at r; grind only

private theorem invCheap {i} (h : C.p i≤C.A) : rinv C i=1/C.A := by
  unfold rinv
  rw [show maxR C.A (C.p i)=C.A by unfold maxR; split <;> grind only]

private theorem invPair {i j} (hit : 0<C.W i j) : 4≤rinv C i+rinv C j :=
  clipped_inv_add_ge_four C.hq_bounds.1 C.hq_bounds.2 (C.hp_le i) (C.hp_le j) (C.face.signs.occupied _ _ hit)

private theorem avOne : (av C).val (fun _ => 1)=1 := by
  change fsum (fun i => C.μ i*1)=1; simpa only [Semiring.mul_one] using C.one

/-- Ordinary capacity of a cheap top section, keeping its actual bottom holes. -/
theorem top_capacity (ch : ∀ i, C.isH i → C.p i≤C.A) {h : Fin K} (hh : C.isH h) :
    C.D+C.a/C.A+4*C.wM+(C.b-C.L_pi h)/C.q≤1 := by
  let f (i : Fin K) := if C.isL i then 0 else (1-C.W h i)*rinv C i
  let hole (i : Fin K) := (1/C.q)*(C.p i*C.indV C.isL i-C.p i*C.indV C.isL i*C.W h i)
  have non (i) : 0≤f i := by
    dsimp only [f]; split
    · exact Std.le_refl _
    · exact OrderedRing.mul_nonneg (by have := C.W_le_one h i; grind only) (invFacts C i).1
  have root {v} (t : C.isH v) : f v=1/C.A := by
    have nb : ¬C.isL v := by
      change C.d v≠C.m
      have dh : C.d v=C.D := t; have := C.t_lt_D; have := C.m_lt_t; grind only
    simp only [f,nb,ite_false,C.W_top_top_zero hh t,invCheap C (ch _ t)]; grind only
  have pay (τ) (hp : 0<C.wt τ) : bill3 C (1/C.A) (1/C.A) 4 τ≤slots τ f := by
    rcases τ with ⟨i,j,k⟩
    have ni := non i; have nj := non j; have nk := non k
    obtain ⟨m,q,w⟩ := bill3cases C (1/C.A) (1/C.A) 4 (τ:=(i,j,k))
    by_cases mix : C.isU (i,j,k)
    · rw [m mix]
      rcases C.isU_slots hp mix with ⟨_,⟨t,_⟩|⟨_,t⟩⟩ | ⟨_,⟨t,_⟩|⟨_,t⟩⟩ | ⟨_,⟨t,_⟩|⟨_,t⟩⟩
      all_goals dsimp only [slots]; rw [root t]; grind only
    · by_cases wing : C.isQ (i,j,k)
      · rw [q wing]; rcases wing.2 with t|t|t
        all_goals dsimp only [slots]; rw [root t]; grind only
      · have nw : C.isW (i,j,k) := ⟨mix,wing⟩
        rw [w nw]
        obtain ⟨z,pm,lo,hi⟩ := arrange (rinv C) (i,j,k)
        have nbs := (permAll (P:=fun v => ¬C.isL v) pm).mp
          ⟨fun e => mix (.inl e),fun e => mix (.inr (.inl e)),fun e => mix (.inr (.inr e))⟩
        have four := invPair C (pm.occupied_edges C.symW (C.wt_pos_occ hp)).2.2
        have ct := C.top_slot_W_le hh hp nw
        rw [← pm.total_eq] at ct ⊢
        dsimp only [Mark.total] at ct ⊢
        simp only [f,nbs.1,nbs.2.1,nbs.2.2,ite_false]
        have one := OrderedRing.mul_le_mul_of_nonneg_right ct (invFacts C z.i).1
        have jle := OrderedRing.mul_le_mul_of_nonneg_left hi (C.W_nonneg h z.j)
        have lle := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans lo hi) (C.W_nonneg h z.l)
        grind only
  have low := monoT C pay
  rw [bill3Paid,show ti C (fun τ => slots τ f)=_ from (C.pi_integral f).symm] at low
  have upper := (av C).mono (f:=fun i => C.p i*f i+hole i) (g:=fun i => 1-C.W h i) (fun i => by
    have r := OrderedRing.mul_le_mul_of_nonneg_right (invFacts C i).2.1
      (show 0≤1-C.W h i by have := C.W_le_one h i; grind only)
    by_cases b : C.isL i
    · have eq := mulDiv C.q_pos 1
      simp only [f,hole,indV,b,ite_true,show C.p i=C.q from C.hL_sat _ b]
      have e : (1/C.q)*(C.q-C.q*C.W h i)=1-C.W h i := calc
        _ = (C.q*(1/C.q))*(1-C.W h i) := by grind only
        _ = _ := by rw [eq]; grind only
      grind only
    · simp only [f,hole,indV,b,ite_false]; grind only)
  have holeEq : (av C).val hole=(1/C.q)*(C.b-C.L_pi h) := by
    unfold hole; rw [(av C).scale,(av C).sub]; change _ = _
    have p : (av C).val (fun i => C.p i*C.indV C.isL i)=C.b := C.pi_L_eq
    rw [p]; rfl
  rw [(av C).add,(av C).sub,avOne,holeEq] at upper
  change _ ≤ 1-C.d h at upper
  rw [show C.d h=C.D from hh] at upper
  change _ ≤ (av C).val (fun i => C.p i*f i) at low
  dsimp only [a]; simp only [Field.div_eq_mul_inv] at *; grind only

/-- A dichotomy on the actual finite kernel, not on two separately chosen
price assignments. -/
theorem all_tops_or_jump (bp seen star : R) : (C.physicalData bp seen star).allTopsOrJump := by
  rcases cheap_or_jump C with ch|jump
  · left; refine ⟨allCheap_excess C ch,?_⟩
    obtain ⟨h,hh⟩ := C.hD_attained
    have cap := top_capacity C ch hh
    have hn := ratioNN (show 0≤C.b-C.L_pi h by have := C.L_pi_le_b h; grind only) C.q_pos
    change C.D+C.a/C.A+4*C.wM≤1; grind only
  · exact .inr fun _ => jump

/-- Total clipped volume, counting the two cheap mixed slots and each paid
top-only pair. -/
theorem probe_volume (qa : C.Q<C.α_phys) :
    C.a*(4+1/C.A)+(C.T*C.T/(C.q*C.A))*C.b≤1 := by
  have pay (τ) (hp : 0<C.wt τ) : bill3 C (2*(1/C.A)+1/C.q) (1/C.A+4) 0 τ≤slots τ (rinv C) := by
    rcases τ with ⟨i,j,k⟩
    have ni := invFacts C i; have nj := invFacts C j; have nk := invFacts C k
    have edges := C.wt_pos_occ hp
    obtain ⟨m,q,w⟩ := bill3cases C (2*(1/C.A)+1/C.q) (1/C.A+4) 0 (τ:=(i,j,k))
    by_cases mix : C.isU (i,j,k)
    · rw [m mix]
      rcases C.isU_slots hp mix with ⟨_,⟨t,b⟩|⟨b,t⟩⟩ | ⟨_,⟨t,b⟩|⟨b,t⟩⟩ | ⟨_,⟨t,b⟩|⟨b,t⟩⟩
      all_goals dsimp only [slots]; rw [invCheap C (C.top_price_le_A_of_Q_lt_alpha qa t),invCheap C (bridgeCheap C b)]; grind only
    · by_cases wing : C.isQ (i,j,k)
      · rw [q wing]
        have a := invPair C edges.1; have b := invPair C edges.2.1; have c := invPair C edges.2.2
        rcases wing.2 with t|t|t
        all_goals dsimp only [slots]; rw [invCheap C (C.top_price_le_A_of_Q_lt_alpha qa t)]; grind only
      · rw [w ⟨mix,wing⟩]; dsimp only [slots]; grind only
  have low := monoT C pay
  rw [bill3Paid,show ti C (fun τ => slots τ (rinv C))=_ from (C.pi_integral _).symm] at low
  have cap := (av C).mono (f:=fun i => C.p i*rinv C i) (g:=fun _ => 1) (fun i => (invFacts C i).2.1)
  rw [avOne] at cap
  have bound := Std.le_trans low cap
  have eqA := mulDiv C.A_pos 1; have eqQ := mulDiv C.q_pos 1
  have pos := OrderedRing.mul_pos C.q_pos C.A_pos
  have eqT := mulDiv pos (C.T*C.T)
  have coeff : C.T*C.T/(C.q*C.A)=1/C.A+1/C.q-4 := by
    have t : (C.q*C.A)*(1/C.A+1/C.q-4)=C.T*C.T := calc
      _ = C.q*(C.A*(1/C.A))+C.A*(C.q*(1/C.q))-4*C.q*C.A := by grind only
      _ = _ := by rw [eqA,eqQ]; dsimp only [A,T]; grind only
    apply Std.le_antisymm <;> apply Std.not_lt.mp <;> intro opp <;>
      have h := OrderedRing.mul_lt_mul_of_pos_left opp pos <;> grind only
  rw [coeff]; dsimp only [a]; grind only

private def anchor (i : Fin K) := C.isH i ∨ C.isB i
private def anc (i : Fin K) := if anchor C i then C.q-C.p i else 0

private theorem anchor_floor (qa : C.Q<C.α_phys) :
    (C.T/C.A)*(C.a+C.b+C.w_c)≤(av C).val (anc C) := by
  let χ := C.indV (anchor C)
  have hit {i} (h : anchor C i) : χ i=1 := ite_eq_left h
  have nn (i) : 0≤χ i := by dsimp only [χ,indV]; split <;> grind only
  have pt (τ) (hp : 0<C.wt τ) : 2*C.indT C.isU τ+C.indT C.isQ τ+C.indT C.isW_cen τ≤slots τ χ := by
    rcases τ with ⟨i,j,k⟩
    have ni := nn i; have nj := nn j; have nk := nn k
    by_cases mix : C.isU (i,j,k)
    · have nq : ¬C.isQ (i,j,k) := fun h => h.1 mix
      have nc : ¬C.isW_cen (i,j,k) := fun h => h.1.1 mix
      simp only [indT,mix,nq,nc,ite_true,ite_false,slots]
      rcases C.isU_slots hp mix with ⟨_,⟨t,b⟩|⟨b,t⟩⟩ | ⟨_,⟨t,b⟩|⟨b,t⟩⟩ | ⟨_,⟨t,b⟩|⟨b,t⟩⟩
      all_goals rw [hit (.inl t),hit (.inr b)]; grind only
    · by_cases wing : C.isQ (i,j,k)
      · have nc : ¬C.isW_cen (i,j,k) := fun h => h.1.2 wing
        simp only [indT,mix,wing,nc,ite_true,ite_false,slots]
        rcases wing.2 with t|t|t
        all_goals rw [hit (.inl t)]; grind only
      · by_cases cen : C.isW_cen (i,j,k)
        · simp only [indT,mix,wing,cen,ite_true,ite_false,slots]
          rcases cen.2 with b|b|b
          all_goals rw [hit (.inr b)]; grind only
        · simp only [indT,mix,wing,cen,ite_false,slots]; grind only
  have low := monoT C pt
  rw [addT,addT,scaleT,show ti C (fun τ => slots τ χ)=_ from (C.pi_integral _).symm] at low
  change 2*C.b+C.Q+C.w_c≤(av C).val (fun i => C.p i*χ i) at low
  have mult := OrderedRing.mul_le_mul_of_nonneg_left low (ratioNN C.T_nonneg C.A_pos)
  have hi := (av C).mono (f:=fun i => (C.T/C.A)*(C.p i*χ i)) (g:=anc C) (fun i => by
    by_cases h : anchor C i
    · have cl : C.p i≤C.A := h.elim (C.top_price_le_A_of_Q_lt_alpha qa) (bridgeCheap C)
      have eq := mulDiv C.A_pos C.T
      have p := OrderedRing.mul_le_mul_of_nonneg_right cl (ratioNN C.T_nonneg C.A_pos)
      rw [hit h]; simp only [anc,h,ite_true]; dsimp only [A,T] at *; grind only
    · simp [χ,anc,indV,h]; grind only)
  rw [(av C).scale] at hi
  dsimp only [a]; grind only

private theorem swapM {n m : Nat} (μ : Fin n → R) (ν : Fin m → R) (f : Fin n → Fin m → R) :
    mean μ (fun i => mean ν (f i))=mean ν (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr (g:=fun i => fsum fun j => μ i*(ν j*f i j)) (fun _ => (fsum_scale ..).symm),fsum_swap]
  apply fsum_congr; intro j; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

open StepKKTToLeaf4TinyBills (maxPriceSlot MiddleCoverContact shared_miss_of_not_middleCover missed_slot_cheap)

private def unc (r : ix C) := C.indT C.isW_unc (atomAt C r).val

private theorem anchor_misses (half : C.ρ=1/2) (fill : BottomFilling C)
    (high : C.β<3*C.t) (qa : C.Q<C.α_phys) {v : Fin K} (hv : anchor C v) :
    let S := indexedStep C half fill
    C.T*S.mMoment.val (fun r => unc C r*C.W (maxPriceSlot S r) v)≤C.eLam := by
  let S := indexedStep C half fill
  have dD : S.state.D=C.D := (stateEq C half fill) ▸ (rawCoords C half).1
  have dt : S.state.t=C.t := (stateEq C half fill) ▸ (rawCoords C half).2.1
  obtain ⟨h,j,hh,bj,edge,side⟩ : ∃ h j, C.isH h ∧ C.d j=C.t ∧ 0<C.W h j ∧ (v=h ∨ v=j) := by
    rcases hv with a|b
    · obtain ⟨j,bj,e⟩ := C.top_has_HB_partner_of_Q_lt_alpha qa a
      exact ⟨v,j,a,bj,e,.inl rfl⟩
    · obtain ⟨h,a,e⟩ := b.2; exact ⟨h,v,a,b.1,e,.inr rfl⟩
  let f (i : Fin K) := if C.W h i=0 ∧ C.W j i=0 ∧ C.p i≤1/2 then (1:R) else 0
  have nn (i) : 0≤f i := by dsimp only [f]; split <;> grind only
  have pay (r : ix C) : unc C r*C.W (maxPriceSlot S r) v≤(S.marks r).total f := by
    let z := S.marks r
    have ni := nn z.i; have nj := nn z.j; have nl := nn z.l
    change _≤f z.i+f z.j+f z.l
    by_cases u : C.isW_unc (atomAt C r).val
    · have one : unc C r=1 := ite_eq_left u
      rw [one,Semiring.one_mul]
      have cap := C.W_le_one (maxPriceSlot S r) v
      by_cases take : 0<C.W (maxPriceSlot S r) v
      · have hw : (S.marks r).kind.w=(1:R) := by
          change (markAt C r).kind.w=(1:R); rw [(markSpec C r).1]
          simp only [tag,u.1.1,u.1.2,ite_false,Kind.w]
        have nbs := (permAll (P:=fun i => ¬C.isB i) (markSpec C r).2.1).mp
          ⟨fun b => u.2 ⟨u.1,.inl b⟩,fun b => u.2 ⟨u.1,.inr (.inl b)⟩,fun b => u.2 ⟨u.1,.inr (.inr b)⟩⟩
        change ¬C.isB z.i ∧ ¬C.isB z.j ∧ ¬C.isB z.l at nbs
        have no : ¬MiddleCoverContact S h j z := by
          intro mc; rcases mc with ⟨d,e,_⟩|⟨d,e,_⟩|⟨d,e,_⟩
          · exact nbs.1 ⟨d.trans dt,h,hh,e⟩
          · exact nbs.2.1 ⟨d.trans dt,h,hh,e⟩
          · exact nbs.2.2 ⟨d.trans dt,h,hh,e⟩
        have oh : 1<S.state.D+S.state.t := by rw [dt,dD]; exact C.Dt_gt_one
        have high' : S.state.β<3*S.state.t := by rw [dt,S.state_coords.1]; exact high
        obtain ⟨i,mem,mh,mj⟩ := shared_miss_of_not_middleCover S (hh.trans dD.symm) (bj.trans dt.symm) high' oh r hw no
        have mv : S.W v i=0 := side.elim (fun e => e ▸ mh) (fun e => e ▸ mj)
        have cheap := missed_slot_cheap S r take mv mem
        have fi : f i=1 := ite_eq_left ⟨mh,mj,cheap⟩
        change i=z.i ∨ i=z.j ∨ i=z.l at mem
        rcases mem with rfl|rfl|rfl <;> grind only
      · grind only
    · simp only [unc,indT,u,ite_false,Semiring.zero_mul]; grind only
  have low := S.mMoment.mono pay
  have eq : S.mMoment.val (fun r => (S.marks r).total f)=(av C).val (fun i => C.p i*f i) :=
    S.marking.marginal f
  rw [eq] at low
  have bound := (av C).mono (f:=fun i => C.T*(C.p i*f i))
    (g:=fun i => (C.q-C.p i)*(1-C.W h i-C.W j i)) (fun i => by
      dsimp only [f]; split
      · next a =>
        have := OrderedRing.mul_nonneg (Std.le_of_lt C.q_pos) (show 0≤1-2*C.p i by have := a.2.2; grind only)
        rw [a.1,a.2.1]; dsimp only [T]; grind only
      · have := C.HB_probe_term_nonneg hh bj edge i; grind only)
  rw [(av C).scale,show (av C).val (fun i => (C.q-C.p i)*(1-C.W h i-C.W j i))=C.eLam from
    C.HB_probe_lambda_mean h j hh bj] at bound
  exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left low C.T_nonneg) bound

/-- Integrate incidences of actual highest-price slots, first over the true
uncentered marks, then over the neutral mass of all top and bridge cells. -/
theorem high_rlo (half : C.ρ=1/2) (fill : BottomFilling C) (bp seen star : R) :
    (C.physicalData bp seen star).highRlo := by
  dsimp only [MiddleShortData.highRlo]
  intro high qa tp _ _
  let S := indexedStep C half fill
  let M := (av C).val (anc C)
  let L := (C.T/C.A)*(C.a+C.b+C.w_c)
  let pick := maxPriceSlot S
  have mass : S.mMoment.val (unc C)=C.δ := integralIndex C (C.indT C.isW_unc)
  have comp (i) : 0≤anc C i ∧ anc C i≤C.q-C.p i := by
    have := C.hp_le i; dsimp only [anc]; split <;> grind only
  have ut (r) : 0≤unc C r := by dsimp only [unc,indT]; split <;> grind only
  have point (r) : M+C.Z_phys-C.F_phys ≤ (av C).val (fun i => anc C i*C.W (pick r) i) := by
    let x := pick r
    have p := (av C).mono (f:=fun i => anc C i-anc C i*C.W x i)
      (g:=fun i => (C.q-C.p i)-C.W x i*(C.q-C.p i)) (fun i => by
        have := OrderedRing.mul_le_mul_of_nonneg_right (comp i).2
          (show 0≤1-C.W x i by have := C.W_le_one x i; grind only); grind only)
    rw [(av C).sub,(av C).sub,show (av C).val (fun i => C.q-C.p i)=C.F_phys from C.F_phys_eq.symm,
      show (av C).val (fun i => C.W x i*(C.q-C.p i))=C.c-C.A*C.d x from C.lambda_row x] at p
    have := OrderedRing.mul_le_mul_of_nonneg_left (C.hD_ge x) (Std.le_of_lt C.A_pos)
    change M-(av C).val (fun i => anc C i*C.W (pick r) i)≤C.F_phys-(C.c-C.A*C.d x) at p
    dsimp only [Z_phys]; grind only
  have low := S.mMoment.mono (f:=fun r => (M+C.Z_phys-C.F_phys)*unc C r)
    (g:=fun r => (av C).val (fun i => anc C i*(unc C r*C.W (pick r) i))) (fun r => by
      have eq : (fun i => anc C i*(unc C r*C.W (pick r) i))=
          (fun i => unc C r*(anc C i*C.W (pick r) i)) := funext fun _ => by grind only
      rw [eq,(av C).scale]
      have := OrderedRing.mul_le_mul_of_nonneg_right (point r) (ut r); grind only)
  rw [S.mMoment.scale,mass] at low
  change _≤mean (massAt C) (fun r => mean C.μ (fun i => anc C i*(unc C r*C.W (pick r) i))) at low
  rw [swapM] at low
  change _≤(av C).val (fun i => S.mMoment.val (fun r => anc C i*(unc C r*C.W (pick r) i))) at low
  simp only [S.mMoment.scale] at low
  have top := (av C).mono
    (f:=fun i => C.T*(anc C i*S.mMoment.val (fun r => unc C r*C.W (pick r) i)))
    (g:=fun i => C.eLam*anc C i) (fun i => by
      by_cases h : anchor C i
      · have m := anchor_misses C half fill high qa h
        change C.T*S.mMoment.val (fun r => unc C r*C.W (pick r) i)≤C.eLam at m
        have := OrderedRing.mul_le_mul_of_nonneg_left m (comp i).1; grind only
      · simp only [anc,h,ite_false]; grind only)
  rw [(av C).scale,(av C).scale] at top
  have u := Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left low C.T_nonneg) top
  change C.T*((M+C.Z_phys-C.F_phys)*C.δ)≤C.eLam*M at u
  have floor : L≤M := anchor_floor C qa
  have ln : 0≤L := OrderedRing.mul_nonneg (ratioNN C.T_nonneg C.A_pos)
    (by have := C.a_nonneg; have := C.b_pos; have := C.w_c_nonneg; grind only)
  change C.T*C.δ*(L+C.Z_phys-C.F_phys)≤L*C.eLam
  by_cases slope : C.eLam≤C.T*C.δ
  · have := OrderedRing.mul_nonneg (show 0≤C.T*C.δ-C.eLam by grind only) (show 0≤M-L by grind only)
    grind only
  · have := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt (Std.not_le.mp slope)) ln
    have := OrderedRing.mul_le_mul_of_nonneg_left C.Z_phys_le_F (OrderedRing.mul_nonneg C.T_nonneg C.δ_nonneg)
    grind only

private def lowGap (i : Fin K) := if C.d i≤C.t then posR (C.A-C.p i) else 0
def gammaSeen := (av C).val (lowGap C)

theorem gamma_seen_floor (qa : C.Q<C.α_phys) {h : Fin K} (hh : C.isH h) :
    0≤gammaSeen C ∧ C.Γ_phys-C.A*(1-C.D-(C.b-C.L_pi h)/C.q)+C.a≤gammaSeen C := by
  have zp (i) : 0≤lowGap C i := by unfold lowGap; split; exact posR_nonneg _; exact Std.le_refl _
  refine ⟨(av C).nonneg zp,?_⟩
  let bot (i : Fin K) := C.p i*C.indV C.isL i
  have hp := (av C).mono (f:=fun i => (posR (C.A-C.p i)-lowGap C i)+C.p i*C.indV C.isH i+
    (C.A/C.q)*(bot i-bot i*C.W h i)) (g:=fun i => C.A*(1-C.W h i)) (fun i => by
      by_cases l : C.isL i
      · have d : C.d i=C.m := l
        have notop : ¬C.isH i := by change C.d i≠C.D; have := C.m_lt_t; have := C.t_lt_D; grind only
        have low : C.d i≤C.t := by rw [d]; exact Std.le_of_lt C.m_lt_t
        have pq : C.p i=C.q := C.hL_sat _ l
        simp only [bot,lowGap,low,indV,l,notop,ite_true,ite_false,pq]
        have e : (C.A/C.q)*(C.q-C.q*C.W h i)=C.A*(1-C.W h i) := calc
          _ = (C.q*(C.A/C.q))*(1-C.W h i) := by grind only
          _ = _ := by rw [mulDiv C.q_pos]
        grind only
      · simp only [bot,indV,l,ite_false,Semiring.mul_zero,Semiring.zero_mul]
        by_cases top : C.isH i
        · have hi : C.t<C.d i := by rw [show C.d i=C.D from top]; exact C.t_lt_D
          have cheap := C.top_price_le_A_of_Q_lt_alpha qa top
          simp only [top,ite_true,lowGap,Std.not_le.mpr hi,ite_false,C.W_top_top_zero hh top,
            posR_of_nonneg (show 0≤C.A-C.p i by grind only)]
          grind only
        · simp only [top,ite_false,Semiring.mul_zero,lowGap]
          split
          · have := OrderedRing.mul_nonneg (Std.le_of_lt C.A_pos)
              (show 0≤1-C.W h i by have := C.W_le_one h i; grind only)
            grind only
          · next ng =>
            rw [C.W_top_vanish hh (Std.not_le.mp ng)]
            have := C.p_nonneg i; have := C.A_pos; unfold posR; split <;> grind only)
  rw [(av C).add,(av C).add,(av C).sub,(av C).scale,(av C).sub,(av C).scale,(av C).sub,avOne] at hp
  change (C.Γ_phys-gammaSeen C)+(av C).val (fun i => C.p i*C.indV C.isH i)+
    (C.A/C.q)*((av C).val bot-C.L_pi h)≤C.A*(1-C.d h) at hp
  rw [show (av C).val bot=C.b from C.pi_L_eq,show (av C).val (fun i => C.p i*C.indV C.isH i)=C.a from
    C.pi_H_eq,show C.d h=C.D from hh] at hp
  simp only [Field.div_eq_mul_inv] at *; grind only

private def rootOrder (i : Fin K) := if C.isH i then C.L_pi i else C.b+1
def hStar := StepKKTToMasterSelectedBridge.argMinAux K C.hK (rootOrder C)
def fStar := C.L_pi (hStar C)/C.b

private theorem hStar_min : C.isH (hStar C) ∧ ∀ i, C.isH i → C.L_pi (hStar C)≤C.L_pi i := by
  have min (i) : rootOrder C (hStar C)≤rootOrder C i := StepKKTToMasterSelectedBridge.argMin_le C.hK _ i
  have on : C.isH (hStar C) := by
    apply Classical.byContradiction; intro n
    obtain ⟨i,hi⟩ := C.hD_attained; have g := min i
    have t : C.isH i := hi; simp only [rootOrder,n,t,ite_false,ite_true] at g
    have := C.L_pi_le_b i; grind only
  refine ⟨on,fun i hi => ?_⟩; simpa only [rootOrder,on,hi,ite_true] using min i

/-- The same, actual finite top attains the spoke bound and the ordinary and
cheap-volume bounds. No separate abstract optimizer is chosen. -/
theorem selected_probe (qa : C.Q<C.α_phys) :
    0≤fStar C ∧ fStar C≤1 ∧ C.Q*fStar C≤C.C_phys-C.b-C.e_π ∧
    C.D+C.a/C.A+4*C.wM+(C.b/C.q)*(1-fStar C)≤1 ∧
    0≤gammaSeen C ∧ C.Γ_phys-C.A*(1-C.D-(C.b/C.q)*(1-fStar C))+C.a≤gammaSeen C := by
  have ⟨h,lo⟩ := hStar_min C
  have e : C.b*fStar C=C.L_pi (hStar C) := mulDiv C.b_pos _
  have fn : 0≤fStar C := ratioNN (C.L_pi_nonneg _) C.b_pos
  have fu : fStar C≤1 := by
    apply Std.not_lt.mp; intro bad
    have p := OrderedRing.mul_lt_mul_of_pos_left bad C.b_pos; have := C.L_pi_le_b (hStar C); grind only
  have paid := C.spoke_payments (S:=C.b+C.e_π) (H:=C.L_pi (hStar C)) (B:=0)
    (fun _ _ h j e => C.HB_L_pi_sum_ge h j.1 e) lo (fun i _ => C.L_pi_nonneg i)
  have spoke : C.Q*fStar C≤C.C_phys-C.b-C.e_π := by
    rw [← e] at paid; apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_left bad C.b_pos; grind only
  have cap := top_capacity C (fun _ => C.top_price_le_A_of_Q_lt_alpha qa) h
  have ⟨gn,gr⟩ := gamma_seen_floor C qa h
  have hole : (C.b/C.q)*(1-fStar C)=(C.b-C.L_pi (hStar C))/C.q := by
    rw [← e]; simp only [Field.div_eq_mul_inv]; grind only
  rw [hole]; exact ⟨fn,fu,spoke,cap,gn,gr⟩

private def bridgeAt (τ : Triple K) := if C.isB τ.1 then τ.1 else if C.isB τ.2.1 then τ.2.1 else τ.2.2
private theorem mixedSlots {τ} (hp : 0<C.wt τ) (u : C.isU τ) :
    ∃ h l, C.isH h ∧ C.isB (bridgeAt C τ) ∧ C.isL l ∧
      ∀ f : Fin K → R, slots τ f=f h+f (bridgeAt C τ)+f l := by
  have nt {i} (h : C.isH i) : ¬C.isB i := fun b => by
    have := b.1; change C.d i=C.D at h; have := C.t_lt_D; grind only
  have nl {i} (h : C.isL i) : ¬C.isB i := fun b => by
    have := b.1; change C.d i=C.m at h; have := C.m_lt_t; grind only
  rcases τ with ⟨x,y,z⟩
  rcases C.isU_slots hp u with ⟨l,⟨t,b⟩|⟨b,t⟩⟩ | ⟨l,⟨t,b⟩|⟨b,t⟩⟩ | ⟨l,⟨t,b⟩|⟨b,t⟩⟩
  all_goals
    refine ⟨_,_,t,?_,l,?_⟩ <;> simp [bridgeAt,nt t,nl l,b,slots] <;> intros <;> grind only

private def testB (f : Fin K → R) (τ : Triple K) := C.indT C.isU τ*f (bridgeAt C τ)
private def meanB (f : Fin K → R) := ti C (testB C f)

private theorem bMono {f g : Fin K → R} (h : ∀ j, C.isB j → f j≤g j) : meanB C f≤meanB C g := by
  apply monoT; intro τ hp
  by_cases u : C.isU τ
  · obtain ⟨_,_,_,b,_⟩ := mixedSlots C hp u
    simpa only [testB,indT,u,ite_true,Semiring.one_mul] using h _ b
  · simp only [testB,indT,u,ite_false,Semiring.zero_mul,Std.le_refl]

private theorem bAffine (r t : R) (f : Fin K → R) :
    meanB C (fun j => r+t*f j)=r*C.b+t*meanB C f := by
  have e : testB C (fun j => r+t*f j)=fun τ => r*C.indT C.isU τ+t*testB C f τ := by
    funext τ; unfold testB; grind only
  unfold meanB; rw [e,addT,scaleT,scaleT]; rfl

private theorem bConst (r : R) : meanB C (fun _ => r)=r*C.b := by
  have eq := bAffine C r 0 (fun _ => (0:R))
  simp only [Semiring.zero_mul,AddCommMonoid.add_zero] at eq
  exact eq

private theorem paidKernel (j : Fin K) : ti C (fun τ => slots τ (C.W j))=C.d j-C.c := by
  unfold ti
  rw [← C.pi_integral]; exact (congrArg (mean C.μ) (funext fun i => show C.p i*C.W j i=C.W j i*C.p i by
    grind only)).trans (C.paid_row j)

private theorem bottomKernel (j : Fin K) :
    ti C (fun τ => slots τ (fun v => C.indV C.isL v*C.W j v))=C.L_pi j := by
  unfold ti
  rw [← C.pi_integral]; exact congrArg (mean C.μ) (funext fun _ => by grind only)

private theorem root_hits_bridges {h : Fin K} (hh : C.isH h) :
    C.α_phys-C.Q+C.b-C.L_pi h≤meanB C (C.W h) := by
  let low (i : Fin K) := C.indV C.isL i*C.W h i
  have nn (τ : Triple K) : 0≤slots τ low := by
    have n (i) : 0≤low i := OrderedRing.mul_nonneg (by unfold indV; split <;> grind only) (C.W_nonneg h i)
    have := n τ.1; have := n τ.2.1; have := n τ.2.2; dsimp only [slots]; grind only
  have pt (τ) (hp : 0<C.wt τ) : slots τ (C.W h)≤testB C (C.W h) τ+slots τ low+bill3 C 0 2 1 τ := by
    obtain ⟨m,q,w⟩ := bill3cases C 0 2 1 (τ:=τ)
    by_cases mix : C.isU τ
    · obtain ⟨t,l,top,_,bot,sw⟩ := mixedSlots C hp mix
      rw [m mix,sw,sw]; simp only [testB,indT,mix,ite_true,Semiring.one_mul,C.W_top_top_zero hh top]
      have a : 0≤low t := OrderedRing.mul_nonneg (by unfold indV; split <;> grind only) (C.W_nonneg _ _)
      have b : 0≤low (bridgeAt C τ) := OrderedRing.mul_nonneg (by unfold indV; split <;> grind only) (C.W_nonneg _ _)
      have lhit : low l=C.W h l := by simp only [low,indV,bot,ite_true,Semiring.one_mul]
      grind only
    · simp only [testB,indT,mix,ite_false,Semiring.zero_mul]
      have n := nn τ
      by_cases wing : C.isQ τ
      · rw [q wing]; have := C.top_slot_Q_le hh hp wing; grind only
      · rw [w ⟨mix,wing⟩]; have := C.top_slot_W_le hh hp ⟨mix,wing⟩; grind only
  have e := monoT C pt
  rw [paidKernel,addT,addT,bill3Paid,show ti C (fun τ => slots τ low)=C.L_pi h from bottomKernel C h] at e
  change C.d h-C.c≤meanB C (C.W h)+C.L_pi h+_ at e
  rw [show C.d h=C.D from hh] at e
  have s : C.a+C.wM=C.s := C.mass_partition
  have a : C.a=C.b+C.Q := rfl
  dsimp only [α_phys]; grind only

/-- Average paid bottom spoke of the actual mixed bridge slots, normalized
by their (strictly positive) mass, not a separately optimized bridge. -/
def bPay := meanB C C.L_pi/C.b

theorem mixed_probe_payments (qa : C.Q<C.α_phys) :
    let miss := posR (C.b*fStar C+C.Q-C.α_phys)
    C.e_π+(1-fStar C)*posR (C.b-miss)≤bPay C ∧ bPay C≤C.b ∧ bPay C≤C.C_phys ∧
    0≤C.b*(C.C_phys-bPay C)-C.a*(C.α_phys-C.Q) := by
  let h := hStar C
  let miss := posR (C.b*fStar C+C.Q-C.α_phys)
  have hh : C.isH h := (hStar_min C).1
  have hs : C.b*fStar C=C.L_pi h := mulDiv C.b_pos _
  have bs : C.b*bPay C=meanB C C.L_pi := mulDiv C.b_pos _
  have f1 := (selected_probe C qa).2.1
  have maximum := bMono C (g:=fun _ => C.b) (fun j _ => C.L_pi_le_b j); rw [bConst,← bs] at maximum
  have maxb : bPay C≤C.b := by apply Std.not_lt.mp; intro bad; have := OrderedRing.mul_lt_mul_of_pos_left bad C.b_pos; grind only
  have hits := root_hits_bridges C hh
  have hitsnn := bMono C (f:=fun _ => 0) (g:=C.W h) (fun _ _ => C.W_nonneg _ _); rw [bConst] at hitsnn
  have clip : posR (C.b-miss)≤meanB C (C.W h) := by
    have := posR_ge_self (C.b*fStar C+C.Q-C.α_phys)
    change C.b*fStar C+C.Q-C.α_phys≤miss at this
    unfold posR; split <;> grind only
  have per := bMono C (f:=fun j => C.e_π+(C.b-C.L_pi h)*C.W h j) (g:=C.L_pi) (fun j bj => by
    obtain ⟨v,t,e⟩ := bj.2
    have lo := C.HB_L_pi_right_ge t bj.1 e
    by_cases hit : 0<C.W h j
    · have a := C.HB_L_pi_sum_ge hh bj.1 hit
      have p := OrderedRing.mul_le_mul_of_nonneg_left (C.W_le_one h j)
        (show 0≤C.b-C.L_pi h by have := C.L_pi_le_b h; grind only)
      grind only
    · have nn := C.W_nonneg h j
      have z : C.W h j=0 := by grind only
      rw [z,Semiring.mul_zero,AddCommMonoid.add_zero]; exact lo)
  rw [bAffine,← bs,← hs] at per
  have p := OrderedRing.mul_le_mul_of_nonneg_left clip (show 0≤C.b*(1-fStar C) from
    OrderedRing.mul_nonneg C.b_nonneg (by grind only))
  refine ⟨?_,maxb,Std.le_trans maxb C.b_le_C_phys,?_⟩
  · apply Std.not_lt.mp; intro bad
    have m := OrderedRing.mul_lt_mul_of_pos_left bad C.b_pos; grind only
  · let amt := C.α_phys-C.Q
    have pt (τ) (hp : 0<C.wt τ) : testB C C.L_pi τ+bill3 C amt amt 0 τ≤slots τ C.L_pi := by
      obtain ⟨m,q,w⟩ := bill3cases C amt amt 0 (τ:=τ)
      by_cases mix : C.isU τ
      · obtain ⟨v,l,t,_,_,eq⟩ := mixedSlots C hp mix
        have := C.top_L_pi_ge_alpha_sub_Q t; have := C.L_pi_nonneg l
        rw [m mix,eq]; simp only [testB,indT,mix,ite_true,Semiring.one_mul]; dsimp only [amt]; grind only
      · simp only [testB,indT,mix,ite_false,Semiring.zero_mul]
        have x := C.L_pi_nonneg τ.1; have y := C.L_pi_nonneg τ.2.1; have z := C.L_pi_nonneg τ.2.2
        by_cases wing : C.isQ τ
        · rw [q wing]; rcases wing.2 with t|t|t
          all_goals have := C.top_L_pi_ge_alpha_sub_Q t; dsimp only [slots,amt]; grind only
        · rw [w ⟨mix,wing⟩]; dsimp only [slots]; grind only
    have b := monoT C pt
    rw [addT,bill3Paid,show ti C (fun τ => slots τ C.L_pi)=_ from (C.pi_integral _).symm,C.mean_pi_L_pi] at b
    change meanB C C.L_pi+_≤_ at b; rw [← bs] at b
    dsimp only [a,amt] at *; grind only

private def widthW : R := if C.β<3*C.t then 2 else 3

private theorem rowWidth {j : Fin K} (hj : C.isB j) : ∀ τ, 0<C.wt τ → slots τ (C.W j)≤widthW C := by
  intro ⟨x,y,z⟩ hw
  unfold widthW; split
  · next high => exact C.bridge_slot_W_le_two high hj.1 hw
  · have := C.W_le_one j x; have := C.W_le_one j y; have := C.W_le_one j z
    dsimp only [slots]; grind only

private theorem bridge_two_accounts {j : Fin K} (bj : C.isB j) :
    let m := mean C.μ (fun i => C.indV C.isH i*C.p i*(1-C.W j i))
    C.t-C.c-C.a-widthW C*C.wM-C.Q≤C.L_pi j ∧
      C.t-C.c-C.a-widthW C*C.wM-m≤C.L_pi j := by
  let low (i : Fin K) := C.indV C.isL i*C.W j i
  let miss (i : Fin K) := C.indV C.isH i*(1-C.W j i)
  have ln (i) : 0≤low i := OrderedRing.mul_nonneg (by unfold indV; split <;> grind only) (C.W_nonneg j i)
  have mn (i) : 0≤miss i := OrderedRing.mul_nonneg (by unfold indV; split <;> grind only)
    (by have := C.W_le_one j i; grind only)
  have pt (τ) (hp : 0<C.wt τ) :
      slots τ (C.W j)≤bill3 C 1 2 (widthW C) τ+slots τ low ∧
      slots τ (C.W j)≤bill3 C 1 1 (widthW C) τ+slots τ low+slots τ miss := by
    rcases τ with ⟨x,y,z⟩
    obtain ⟨u,q,w⟩ := bill3cases C 1 2 (widthW C) (τ:=(x,y,z))
    obtain ⟨u',q',w'⟩ := bill3cases C 1 1 (widthW C) (τ:=(x,y,z))
    have lnn : 0≤slots (x,y,z) low := by have := ln x; have := ln y; have := ln z; dsimp only [slots]; grind only
    have mnn : 0≤slots (x,y,z) miss := by have := mn x; have := mn y; have := mn z; dsimp only [slots]; grind only
    by_cases mix : C.isU (x,y,z)
    · rw [u mix,u' mix]; have e := C.bridge_slot_U_le bj.1 hp mix
      change _≤1+slots (x,y,z) low at e; grind only
    · by_cases wing : C.isQ (x,y,z)
      · rw [q wing,q' wing]
        have := C.bridge_slot_Q_le_two bj.1 hp wing
        have e := C.bridge_slot_Q_le_miss bj.1 hp wing; change _≤1+slots (x,y,z) miss at e; grind only
      · rw [w ⟨mix,wing⟩,w' ⟨mix,wing⟩]; have := rowWidth C bj (x,y,z) hp; grind only
  have l := monoT C fun τ hp => (pt τ hp).1
  have r := monoT C fun τ hp => (pt τ hp).2
  have me : ti C (fun τ => slots τ miss)=mean C.μ (fun i => C.indV C.isH i*C.p i*(1-C.W j i)) :=
    (C.pi_integral _).symm.trans (congrArg (mean C.μ) (funext fun i => by dsimp only [miss]; grind only))
  rw [paidKernel,addT,bill3Paid,show ti C (fun τ => slots τ low)=C.L_pi j from bottomKernel C j,bj.1] at l
  rw [paidKernel,addT,addT,bill3Paid,show ti C (fun τ => slots τ low)=C.L_pi j from bottomKernel C j,me,bj.1] at r
  dsimp only [a]; grind only

/-- The auxiliary bridge payment pays the stronger of the two missed-top
accounts also on the low branch, where the residual triple may use three slots. -/
theorem mixed_probe_row (qa : C.Q<C.α_phys) (tp : 0<C.T) :
    C.t-C.c-C.a-widthW C*C.wM-C.missedCap≤bPay C := by
  let u := C.t-C.c-C.a-widthW C*C.wM-C.missedCap
  have per (j) (bj : C.isB j) : u≤C.L_pi j := by
    have ⟨l,r⟩ := bridge_two_accounts C bj
    have cost := C.bridge_miss_pi_H_le qa bj
    have ⟨_,_⟩ := C.hq_bounds
    have lim := mulDiv tp (C.A*C.eLam)
    have miss : mean C.μ (fun v => C.indV C.isH v*C.p v*(1-C.W j v))≤C.A*C.eLam/C.T := by
      apply Std.not_lt.mp; intro bad; have := OrderedRing.mul_lt_mul_of_pos_left bad tp; grind only
    dsimp only [u,missedCap,minR]; split <;> grind only
  have e := bMono C (f:=fun _ => u) (g:=C.L_pi) per; rw [bConst] at e
  have bs : C.b*bPay C=meanB C C.L_pi := mulDiv C.b_pos _
  change u≤bPay C; apply Std.not_lt.mp; intro bad
  have h := OrderedRing.mul_lt_mul_of_pos_left bad C.b_pos; grind only

private theorem wingNumber {τ : Triple K} {z : Mark (Fin K)} (pm : IsSlotPerm τ z)
    (hh : C.isH z.i) (order : C.d z.l≤C.d z.j) (up : C.d z.j≤C.t) :
    C.qWingDiff τ=z.Δ C.d := by
  have nj : ¬C.isH z.j := by change C.d z.j≠C.D; have := C.t_lt_D; grind only
  have nl : ¬C.isH z.l := by change C.d z.l≠C.D; have := C.t_lt_D; grind only
  rcases pm with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  all_goals
    simp only [a,b,c] at hh nj nl order
    simp only [qWingDiff,Mark.Δ,b,c,hh,nj,nl,ite_true,ite_false,absR]
    split <;> grind only

private theorem indexedSpread (half : C.ρ=1/2) (fill : BottomFilling C) :
    let S := indexedStep C half fill
    S.sample.PQ S.observables.deg=C.P_Q := by
  change mean (massAt C) (fun r => (markAt C r).kind.Q*(markAt C r).Δ C.d) =
    tripleIntegral C.wt (fun τ => C.indT C.isQ τ*C.qWingDiff τ)
  rw [← integralIndex C]
  refine fsum_congr fun r => congrArg (massAt C r * ·) ?_
  let τ := (atomAt C r).val
  change (markAt C r).kind.Q*(markAt C r).Δ C.d=C.indT C.isQ τ*C.qWingDiff τ
  have ⟨k,pm,rr⟩ := markSpec C r
  change (markAt C r).kind=tag C τ at k
  by_cases wing : C.isQ τ
  · have kw : (markAt C r).kind=.wing := by simpa only [tag,wing.1,wing,ite_false,ite_true] using k
    unfold roles at rr; rw [kw] at rr
    have eq := wingNumber C pm rr.1 rr.2.2.1 rr.2.2.2
    simp only [kw,Kind.Q,indT,wing,ite_true,Semiring.one_mul]; exact eq.symm
  · have zero : (markAt C r).kind.Q=(0:R) := by
      rw [k]; unfold tag; rw [ite_eq_right wing]; split <;> rfl
    rw [zero]; simp only [indT,wing,ite_false,Semiring.zero_mul]

/-- The marked pair deficit uses the original, ordered top-only wings,
including ties, and the same reduced moment as the physical data. -/
theorem upper_pair_deficit (half : C.ρ=1/2) (fill : BottomFilling C) :
    C.T*posR ((C.t-C.m)*C.Q-C.P_Q)≤C.V_0-(C.D-C.t)*C.Z_phys := by
  let S := indexedStep C half fill
  have e := MarkedToLP.wingDeficitRow S.graphonTests (fun r _ => (S.pairPrices r).2.2)
  rw [show S.sample.PQ S.observables.deg=C.P_Q from indexedSpread C half fill,stateEq C half fill] at e
  have ⟨_,t,m,_,v,_,q,_,_⟩ := rawCoords C half
  dsimp only [State.F] at e; rw [t,m,v,q] at e
  change C.T*((C.t-C.m)*C.Q-C.P_Q)≤_ at e
  have := C.L_nonneg; unfold posR; split <;> grind only

def momentS := C.A*(C.D-C.ρ)+(C.D-C.m)*C.E_phys-3*C.s*(C.D-C.ρ)-(3*C.ρ-C.β)*C.s

private theorem momentS_low : (C.D-C.t)*gammaSeen C≤momentS C := by
  have pt := (av C).mono (f:=fun i => (C.D-C.t)*lowGap C i)
    (g:=fun i => C.A*(C.D-C.d i)+(C.D-C.m)*posR (C.p i-C.A)-
      (C.D*C.p i-C.p i*C.d i)) (fun i => by
      have nd : 0≤C.D-C.d i := by have := C.hD_ge i; grind only
      have dm : 0≤C.d i-C.m := by have := C.hm_le i; grind only
      have pe := OrderedRing.mul_nonneg dm (posR_nonneg (C.p i-C.A))
      have step : (C.D-C.t)*lowGap C i≤(C.D-C.d i)*posR (C.A-C.p i) := by
        unfold lowGap; split
        · next h => exact OrderedRing.mul_le_mul_of_nonneg_right (by grind only) (posR_nonneg _)
        · have := OrderedRing.mul_nonneg nd (posR_nonneg (C.A-C.p i)); grind only
      have gap : posR (C.A-C.p i) - posR (C.p i-C.A)=C.A-C.p i := by unfold posR; split <;> split <;> grind only
      have := congrArg ((C.D-C.d i)*·) gap; grind only)
  rw [(av C).scale,(av C).sub,(av C).add,(av C).scale,(av C).sub,(av C).scale,
    (av C).sub,(av C).scale] at pt
  have const : (av C).val (fun _ => C.D)=C.D := by
    rw [show (fun _ : Fin K => C.D)=(fun _ => C.D*1) by simp only [Semiring.mul_one],(av C).scale,avOne,Semiring.mul_one]
  rw [const,show (av C).val C.p=3*C.s from C.mean_p_eq,
    show (av C).val (fun i => C.p i*C.d i)=C.β*C.s from C.mean_pd_eq] at pt
  change (C.D-C.t)*gammaSeen C≤C.A*(C.D-C.ρ)+(C.D-C.m)*C.E_phys-(C.D*(3*C.s)-C.β*C.s) at pt
  unfold momentS; grind only

private theorem filling_zero (fill : BottomFilling C) : C.blk=0 := by
  have z (i) : blockedLow C.W C.A_mask C.p C.botAnchor i=0 := by
    unfold blockedLow; split
    · rfl
    · next no =>
      apply posR_of_nonpos
      change 1-C.p C.botAnchor-C.p i≤0; rw [show C.p C.botAnchor=C.q from C.hbot_price]
      apply Std.not_lt.mp; intro cheap
      have e := fill i (show C.p i<C.A by dsimp only [A]; grind only)
      exact no (.inl (by rw [e]; grind only))
  change mean C.μ (blockedLow C.W C.A_mask C.p C.botAnchor)=0
  rw [funext z]; change fsum (fun i => C.μ i*0)=_
  simp only [Semiring.mul_zero,fsum_const]

/-- Signed price–degree moment on the same minimizing probe, with the
positive excess clipped only after the actual physical moment is known. -/
theorem upper_price_moment (half : C.ρ=1/2) (fill : BottomFilling C) (qa : C.Q<C.α_phys) :
    (C.D-C.t)*gammaSeen C+((C.t-C.m)/2)*posR (C.E_phys-(C.T/C.q)*C.b-3*C.T*C.wM)-
      (C.T/(2*C.q))*C.P_Q≤momentS C := by
  let S := indexedStep C half fill
  have ⟨d,t,m,c,_,_,_,_,_⟩ := rawCoords C half
  have se : S.state=rawState C := stateEq C half fill
  have tops : MarkedToLP.TopCheap S.state S.observables S.marks true := by
    intro r hr
    change C.p (markAt C r).i≤C.A
    apply C.top_price_le_A_of_Q_lt_alpha qa
    have a := (markSpec C r).2.2
    rcases hr with k|⟨_,k⟩
    all_goals
      change (markAt C r).kind=_ at k
      unfold roles at a; rw [k] at a; exact a.1
  have row := MarkedBranch.Remaining.row054 S.graphonTests S.paidMarginal S.momentSection S.pairPrices tops S.pairExcessTests
  have lo : S.lowVal=gammaSeen C := by
    change mean C.μ (MarkedToLP.lowDensity S.state S.observables)=mean C.μ (lowGap C)
    apply congrArg (mean C.μ); funext i
    dsimp only [MarkedToLP.lowDensity,lowGap]; rw [se,t]; rfl
  rw [show S.sample.PQ S.observables.deg=C.P_Q from indexedSpread C half fill,lo,se] at row
  have ee : (rawState C).Eall=C.E_phys := by
    unfold State.Eall State.Γ; rw [c,m,C.E_phys_eq,C.Γ_phys_eq,filling_zero C fill]
    change 3*C.s-C.A+(C.c-C.q*C.m)=_; grind only
  have e : (rawState C).E=C.E_phys-(C.T/C.q)*C.b := by
    change (rawState C).Eall-C.T*(C.b/C.q)=_; rw [ee]; simp only [Field.div_eq_mul_inv]; grind only
  have sm : MarkedBranch.Remaining.momentValue (rawState C)=momentS C := by
    unfold MarkedBranch.Remaining.momentValue momentS State.M
    rw [d,m,ee,half]; change C.A*(C.D-1/2)+(C.D-C.m)*C.E_phys-C.s*(3*(C.D-1/2)+(3/2-C.β))=_; grind only
  dsimp only [MarkedBranch.Formula.r054] at row
  rw [sm,e] at row; dsimp only [State.k,State.F] at row; rw [d,t,m] at row
  change 0≤2*C.q*(momentS C-(C.D-C.t)*gammaSeen C)-C.q*(C.t-C.m)*
    (C.E_phys-(C.T/C.q)*C.b-3*C.T*C.wM)+C.T*C.P_Q at row
  have pp : 0<2*C.q := by have := C.q_pos; grind only
  have cancel := mulDiv pp C.T
  have two : (C.t-C.m)/2+(C.t-C.m)/2=C.t-C.m := by
    have := mulDiv (by grind only : (0:R)<2) (C.t-C.m); grind only
  have times : 2*C.q*((C.t-C.m)/2)=C.q*(C.t-C.m) := by
    have := congrArg (C.q*·) two; grind only
  have rate := ratioNN C.T_nonneg pp
  have prod := OrderedRing.mul_nonneg rate C.P_Q_nonneg
  unfold posR; split
  · apply Std.not_lt.mp; intro bad
    have opp := OrderedRing.mul_lt_mul_of_pos_left bad pp
    have h₁ := congrArg (·*(C.E_phys-(C.T/C.q)*C.b-3*C.T*C.wM)) times
    have h₂ := congrArg (·*C.P_Q) cancel; grind only
  · have := momentS_low C; grind only

private def clippedCost (i : Fin K) := (C.q/maxR C.A (C.p i)-1)*(C.D-C.d i)

private theorem clippedNN (i : Fin K) : 0≤clippedCost C i := by
  have mx := maxR_le (show C.A≤C.q by have := C.hq_bounds.1; dsimp only [A]; grind only) (C.hp_le i)
  have mp := Std.lt_of_lt_of_le C.A_pos (maxR_ge_left C.A (C.p i))
  have eq := mulDiv mp C.q
  have r : 1≤C.q/maxR C.A (C.p i) := by
    apply Std.not_lt.mp; intro bad; have := OrderedRing.mul_lt_mul_of_pos_left bad mp; grind only
  exact OrderedRing.mul_nonneg (by grind only) (by have := C.hD_ge i; grind only)

private theorem clippedBridge {v : Fin K} (b : C.isB v) :
    clippedCost C v=(C.T/C.A)*(C.D-C.t) := by
  have mx := bridgeCheap C b
  have mm : maxR C.A (C.p v)=C.A := by unfold maxR; split <;> grind only
  unfold clippedCost; rw [mm,b.1]
  have r : C.q/C.A-1=C.T/C.A := by
    have t : C.T=C.q-C.A := by dsimp only [A,T]; grind only
    rw [t]; simp only [Field.div_eq_mul_inv]
    have h := Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt C.A_pos)); grind only
  rw [r]

private theorem clippedPair {x y : Fin K} {U : R} (e : 0<C.W x y) (sm : C.d x+C.d y=U+C.m) :
    C.T*((2*C.D-U-C.m)-absR (C.d x-C.d y))≤clippedCost C x+clippedCost C y ∧
      absR (C.d x-C.d y)≤U-C.m := by
  have eq := clipped_paired_weighted_ge C.hq_bounds.1 C.hq_bounds.2 (C.hp_le y) (C.hp_le x)
    (show C.p y+C.p x≤1 from C.face.signs.occupied _ _ (C.symW x y ▸ e))
    (show 0≤C.D-C.d y by have := C.hD_ge y; grind only)
    (show 0≤C.D-C.d x by have := C.hD_ge x; grind only)
  rw [show (C.D-C.d y)-(C.D-C.d x)=C.d x-C.d y by grind only,
    show (C.D-C.d y)+(C.D-C.d x)=2*C.D-U-C.m by grind only] at eq
  change C.T*((2*C.D-U-C.m)-absR (C.d x-C.d y))≤clippedCost C y+clippedCost C x at eq
  exact ⟨by grind only,absR_le_of_bounds (by have := C.hm_le y; grind only) (by have := C.hm_le x; grind only)⟩

private theorem clippedAccounts (τ : Triple K) (hp : 0<C.wt τ) :
    let k := C.D-C.t
    let j := (C.T/C.A)*k
    let F := C.t-C.m
    let M := C.D-C.m
    let Q := C.indT C.isQ τ
    let n := C.indT C.isW_cen τ
    j*C.indT C.isU τ+(C.T*(2*k+F))*Q+(-C.T)*(Q*C.qWingDiff τ)+
      (j+C.T*M)*n+(-C.T)*(n*C.wWingDiff τ)≤slots τ (clippedCost C) ∧
    Q*C.qWingDiff τ≤F*Q ∧ n*C.wWingDiff τ≤M*n := by
  rcases τ with ⟨i,u,v⟩
  have ni := clippedNN C i; have nu := clippedNN C u; have nv := clippedNN C v
  have edges := C.wt_pos_occ hp
  by_cases mix : C.isU (i,u,v)
  · have nq : ¬C.isQ (i,u,v) := fun h => h.1 mix
    have nw : ¬C.isW_cen (i,u,v) := fun h => h.1.1 mix
    simp only [indT,mix,nq,nw,ite_true,ite_false,slots,Semiring.mul_zero,Semiring.zero_mul,Semiring.mul_one]
    rcases C.isU_slots hp mix with ⟨_,⟨_,b⟩|⟨b,_⟩⟩ | ⟨_,⟨_,b⟩|⟨b,_⟩⟩ | ⟨_,⟨_,b⟩|⟨b,_⟩⟩
    all_goals have := clippedBridge C b; grind only
  · by_cases wing : C.isQ (i,u,v)
    · have nw : ¬C.isW_cen (i,u,v) := fun h => h.1.2 wing
      simp only [indT,mix,wing,nw,ite_true,ite_false,slots,Semiring.mul_zero,Semiring.zero_mul,Semiring.one_mul,
        Semiring.mul_one,qWingDiff]
      have pair {x y : Fin K} (sm : C.d x+C.d y=C.t+C.m) (edge : 0<C.W x y) :=
        clippedPair C edge sm
      rcases C.isQ_slots hp wing with ⟨top,na,nb,_,_,sm⟩|⟨top,na,nb,_,_,sm⟩|⟨top,na,nb,_,_,sm⟩
      all_goals
        have pp := pair sm (by first | exact edges.2.1 | exact edges.2.2 | exact edges.1)
        simp only [top,na,nb,ite_false,ite_true]; grind only
    · by_cases cen : C.isW_cen (i,u,v)
      · simp only [indT,mix,wing,cen,ite_true,ite_false,slots,Semiring.mul_zero,Semiring.zero_mul,Semiring.one_mul,
          Semiring.mul_one,wWingDiff]
        have sm := C.wt_pos_sum hp; dsimp only [slots] at sm; have total := C.Dtm_eq_β
        by_cases b : C.isB i
        · rw [ite_eq_left b]; have pp := clippedPair C edges.2.1 (show _=C.D+C.m by have := b.1; grind only)
          have := clippedBridge C b; grind only
        · rw [ite_eq_right b]; by_cases bu : C.isB u
          · rw [ite_eq_left bu]; have pp := clippedPair C edges.2.2 (show _=C.D+C.m by have := bu.1; grind only)
            have := clippedBridge C bu; grind only
          · rw [ite_eq_right bu]
            have bv : C.isB v := by have a : C.isB i ∨ C.isB u ∨ C.isB v := cen.2; grind only
            have pp := clippedPair C edges.1 (show _=C.D+C.m by have := bv.1; grind only)
            have := clippedBridge C bv; grind only
      · simp only [indT,mix,wing,cen,ite_false,slots,Semiring.mul_zero,Semiring.zero_mul]; grind only

/-- Single joint cost: the low-price density is separated before charging
the three disjoint classes of marked slots. The centered term can always
be kept, even when the upper-probe row chooses to discard it. -/
theorem upper_joint_moment :
    (C.D-C.t)*((C.q/C.A)*gammaSeen C+C.T*(C.b/C.A+2*C.Q))+
      C.T*posR ((C.t-C.m)*C.Q-C.P_Q)+
      (C.T*posR ((C.D-C.m)*C.w_c-C.P_W)+(C.T/C.A)*(C.D-C.t)*C.w_c)≤C.V_0 := by
  have pay := monoT C fun τ hp => (clippedAccounts C τ hp).1
  have qa := monoT C fun τ hp => (clippedAccounts C τ hp).2.1
  have wa := monoT C fun τ hp => (clippedAccounts C τ hp).2.2
  rw [addT,addT,addT,addT,scaleT,scaleT,scaleT,scaleT,scaleT,
    show ti C (fun τ => slots τ (clippedCost C))=_ from (C.pi_integral _).symm] at pay
  rw [scaleT] at qa wa
  change C.P_Q≤(C.t-C.m)*C.Q at qa; change C.P_W≤(C.D-C.m)*C.w_c at wa
  rw [posR_of_nonneg (by grind only : 0≤(C.t-C.m)*C.Q-C.P_Q),
    posR_of_nonneg (by grind only : 0≤(C.D-C.m)*C.w_c-C.P_W)]
  let k := C.D-C.t
  have cap := (av C).mono (f:=fun i => (k*(C.q/C.A))*lowGap C i+C.p i*clippedCost C i)
    (g:=fun i => (C.q-C.p i)*(C.D-C.d i)) (fun i => by
      have cut := clipped_lambda_decomp (p:=C.p i) C.hq_bounds.2
      change (C.q-C.p i)-(C.q/C.A)*posR (C.A-C.p i)=C.p i*(C.q/maxR C.A (C.p i)-1) at cut
      have eq := congrArg (·*(C.D-C.d i)) cut
      have n := OrderedRing.mul_nonneg (ratioNN (Std.le_of_lt C.q_pos) C.A_pos) (posR_nonneg (C.A-C.p i))
      dsimp only [clippedCost,lowGap,k]; split
      · next low =>
          have := OrderedRing.mul_le_mul_of_nonneg_left (show C.D-C.t≤C.D-C.d i by grind only) n; grind only
      · have := OrderedRing.mul_nonneg n (show 0≤C.D-C.d i by have := C.hD_ge i; grind only); grind only)
  rw [(av C).add,(av C).scale] at cap
  change k*(C.q/C.A)*gammaSeen C+mean C.μ (fun i => C.p i*clippedCost C i)≤C.V_0 at cap
  change (C.T/C.A)*k*C.b+C.T*(2*k+(C.t-C.m))*C.Q+(-C.T)*C.P_Q+
    ((C.T/C.A)*k+C.T*(C.D-C.m))*C.w_c+(-C.T)*C.P_W≤_ at pay
  dsimp only [k] at cap pay; simp only [Field.div_eq_mul_inv] at *; grind only

private theorem splitIndex {m : Nat} (f : Fin (m+m) → R) :
    fsum f=fsum (fun r : Fin m => f ⟨r.val,by omega⟩)+fsum (fun r : Fin m => f ⟨m+r.val,by omega⟩) := by
  let l (r : Fin m) : Fin (m+m) := ⟨r.val,by omega⟩
  let r (i : Fin m) : Fin (m+m) := ⟨m+i.val,by omega⟩
  have listEq : List.finRange (m+m)=(List.finRange m).map l++(List.finRange m).map r := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      apply Fin.ext; by_cases hi : i<m
      · simp [l,hi]
      · simp [List.getElem_append,r,hi]; omega
  have shift {X : Type} (g : X → R) (u : List X) (v : R) :
      u.foldr (fun i a => g i+a) v=u.foldr (fun i a => g i+a) 0+v := by
    induction u with
    | nil => change v=0+v; grind only
    | cons i u ih => simp only [List.foldr_cons,ih]; grind only
  rw [sumList,listEq,List.foldr_append,shift,List.foldr_map,List.foldr_map,sumList,sumList]

private theorem splitSpread {n k : Nat} (S : Leaf4MarkedStep n k R) :
    let M := StepKKTToLeaf4TinyBills.symmTied S
    M.sample.PQ M.observables.deg=S.sample.PQ S.observables.deg := by
  let M := StepKKTToLeaf4TinyBills.symmTied S
  let val (z : Mark (Fin n)) := z.kind.Q*z.Δ S.observables.deg
  let flip (z : Mark (Fin n)) : Mark (Fin n) := ⟨z.kind,z.i,z.l,z.j⟩
  let right (i : Fin k) := if (S.marks i).kind=.wing ∧ MarkedToLP.tied S.state S.observables (S.marks i)=true
      then flip (S.marks i) else S.marks i
  have unchanged (r : Fin k) : val (right r)=val (S.marks r) := by
    unfold right; split
    · next h =>
      have supp := (S.markLaws r).support; rw [h.1] at supp
      have tie : S.observables.deg (S.marks r).j=(S.state.m+S.state.t)/2 := decide_eq_true_iff.mp h.2
      have eq : S.observables.deg (S.marks r).j=S.observables.deg (S.marks r).l := by
        have s := supp.1
        have two := mulDiv (by grind only : (0:R)<2) (S.state.m+S.state.t); grind only
      dsimp only [val,flip,Mark.Δ]; rw [eq]
    · rfl
  have left (r : Fin k) :
      M.mw ⟨r.val,by omega⟩*val (M.marks ⟨r.val,by omega⟩)=(S.mw r/2)*val (S.marks r) := by
    change (if h : r.val<k then S.mw ⟨r.val,h⟩/2 else _)*
      val (if h : r.val<k then S.marks ⟨r.val,h⟩ else _) = _
    rw [dite_eq_left r.isLt,dite_eq_left r.isLt]
  have rightEq (r : Fin k) :
      M.mw ⟨k+r.val,by omega⟩*val (M.marks ⟨k+r.val,by omega⟩)=(S.mw r/2)*val (S.marks r) := by
    have n : ¬k+r.val<k := by omega
    change (if h : k+r.val<k then _ else S.mw ⟨k+r.val-k,by omega⟩/2)*
      val (if h : k+r.val<k then _ else right ⟨k+r.val-k,by omega⟩) = _
    rw [dite_eq_right n,dite_eq_right n]
    have ix : (⟨k+r.val-k,by omega⟩ : Fin k)=r := Fin.ext (by dsimp only; omega)
    rw [ix,unchanged]
  change fsum (fun j => M.mw j*val (M.marks j))=fsum (fun r => S.mw r*val (S.marks r))
  rw [splitIndex,fsum_congr left,fsum_congr rightEq,← fsum_add]
  apply fsum_congr; intro r
  have eq := mulDiv (by grind only : (0:R)<2) (S.mw r)
  have := congrArg (·*val (S.marks r)) eq; grind only

/-- In the signed product bound a midpoint wing is split into two half
copies. Its two partners have equal degrees, so this preserves the original
physical spread even when the kernel is asymmetric on those two rows. -/
theorem upper_product_spread (half : C.ρ=1/2) (fill : BottomFilling C) :
    C.P_Q≤C.a*(2*C.s-C.α_phys-C.a)-C.b*(C.t-C.m) := by
  let S := indexedStep C half fill
  let M := StepKKTToLeaf4TinyBills.symmTied S
  have se : S.state=rawState C := stateEq C half fill
  have me : M.state=S.state := StepKKTToLeaf4TinyBills.symmTied_state S
  obtain ⟨d,t,m,c,_,a,_,_,al⟩ := rawCoords C half
  have allCost (i) : rowCost S.μ S.W (price S.μ S.w) i=S.state.c := by rw [se,c]; exact C.rows i
  have mix (r : ix C) (h : (S.marks r).kind=.mixed) : S.observables.deg (S.marks r).j=S.state.t := by
    have a := S.marks_support r; rw [h] at a
    rw [se,t]; exact a.2.1.1
  have mix' (r) (h : (M.marks r).kind=.mixed) : M.observables.deg (M.marks r).j=M.state.t := by
    have a := M.marks_support r; rw [h] at a
    rw [me,se,t]; exact a.2.1.1
  have geo := StepKKTToLeaf4TinyBills.productTests_of_symmTied S allCost mix (by rw [se,d,t]; exact C.Dt_gt_one)
  have e := MarkedToLP.spreadFromProducts M.graphonTests mix' M.W M.W_box geo
  rw [show M.sample.PQ M.observables.deg=_ from splitSpread S,
    show S.sample.PQ S.observables.deg=C.P_Q from indexedSpread C half fill,me,se,a,al] at e
  dsimp only [State.F] at e; rw [t,m] at e
  change C.P_Q≤C.a*(C.s-C.α_phys+C.wM)-C.b*(C.t-C.m) at e
  have s : C.a+C.wM=C.s := C.mass_partition
  rw [show C.wM=C.s-C.a by grind only] at e; grind only

/-- The auxiliary coordinates are all determined by this one finite kernel. -/
def actualData := C.physicalData (bPay C) (gammaSeen C) (fStar C)

def ReflectedSpread : Prop :=
  C.β<3*C.t → C.Q<C.α_phys → 0<C.T → 2*C.A*C.eLam<C.T*C.a → 0<C.gB_phys →
  C.P_W≤maxR 1 (2*C.w_c/(C.b+C.w_c))*
    (C.b*C.C_phys-C.a*C.reflectedSpoke-C.reflectedBridge*(C.b+C.w_c))+
    C.w_c*(C.A*C.eLam/C.T+3*C.δ+2*C.Q)

def ProbeBudgetSpread : Prop :=
  C.Q<C.α_phys → 0<C.T →
    C.P_Q≤(1+C.Q/C.a)*(C.b*(C.C_phys-bPay C)-C.a*(C.α_phys-C.Q))+3*C.Q*C.wM

/-- Conditional assembly exposes the outstanding signed-spread ceilings.
The costs, volume, minimizing top, bridge budget, and price moment are
proved on the actual finite data, not taken as additional assumptions. -/
theorem remaining_of_spreads (half : C.ρ=1/2) (fill : BottomFilling C)
    (reflected : ReflectedSpread C) (upper : ProbeBudgetSpread C) :
    MiddleShortRemaining (actualData C) := by
  obtain ⟨spread,twice⟩ := spread_and_twice C half fill (bPay C) (gammaSeen C) (fStar C)
  refine ⟨spread,refined_excess C _ _ _,high_rlo C half fill _ _ _,?_,twice,?_,all_tops_or_jump C _ _ _⟩
  · dsimp only [MiddleShortData.reflectedTail]
    intro high qa tp sep gp
    have g : 0<C.gB_phys := C.gB_phys_eq.symm ▸ gp
    have cap := reflected high qa tp sep g
    unfold reflectedSpoke reflectedBridge missedCap at cap; rw [C.gB_phys_eq] at cap
    have cost := reflected_degree_cost C; rw [C.V_0_eq] at cost
    exact ⟨cap,cost⟩
  · dsimp only [MiddleShortData.upperProbe]; intro qa tp
    obtain ⟨sn,so,sp,oc,gn,gs⟩ := selected_probe C qa
    obtain ⟨lb,bb,bc,j⟩ := mixed_probe_payments C qa
    have p₁ := upper qa tp
    have p₂ := upper_product_spread C half fill
    have df := upper_pair_deficit C half fill
    have vm := upper_joint_moment C
    have rest : 0≤C.T*posR ((C.D-C.m)*C.w_c-C.P_W)+(C.T/C.A)*(C.D-C.t)*C.w_c := by
      have := OrderedRing.mul_nonneg C.T_nonneg (posR_nonneg ((C.D-C.m)*C.w_c-C.P_W))
      have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (ratioNN C.T_nonneg C.A_pos)
        (show 0≤C.D-C.t by have := C.t_lt_D; grind only)) C.w_c_nonneg
      grind only
    rw [C.V_0_eq] at vm df
    refine ⟨probe_volume C qa,sn,so,sp,lb,mixed_probe_row C qa tp,bb,bc,j,p₁,p₂,df,oc,gn,gs,?_,
      upper_price_moment C half fill qa⟩
    split
    · exact vm
    · have drop {x y z : R} (n : 0≤y) (p : x+y≤z) : x+0≤z := by grind only
      exact drop rest vm

section Canonical
open StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open MasterGlue (Leaf4 MasterContext)
variable {N : Nat} {μ : Fin N → R} {one : fsum μ=1} {W : Kernel N R}
  {β y : R} {w : List (R × Triple N)}

/-- On the same table selected by `HalfSupport`, the master star supplies the
entire cheap-filling premise. Only price constancy at minimum degree is
assumed in addition to the Leaf 4 and master cases. -/
theorem of_half_face
    (E : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w (1/2-β*totalMarkedMass w))
    (half : density μ W=1/2)
    (master : MasterContext (faceBotProfile E.nonempty μ one W β w) y)
    (leaf : Leaf4 (faceBotProfile E.nonempty μ one W β w))
    (sat : ∀ i, degree μ W i=minDeg E.nonempty μ W → price μ w i=price μ w (botAnchor E.nonempty μ W)) :
    ∃ C : StepKKTMiddleShortContext N, C.μ=μ ∧ C.W=W ∧ C.w=w ∧ C.β=β ∧
      C.m=minDeg E.nonempty μ W ∧ C.D=maxDeg E.nonempty μ W ∧ C.botAnchor=botAnchor E.nonempty μ W ∧
      C.q=price μ w (botAnchor E.nonempty μ W) ∧ C.ρ=1/2 ∧ C.blk=0 ∧ BottomFilling C ∧
      (ReflectedSpread C → ProbeBudgetSpread C → MiddleShortRemaining (actualData C)) := by
  obtain ⟨C,mass,kernel,table,score,lo,hi,anchor,ceiling,dens,blk⟩ :=
    context_of_half_face E half master leaf sat
  have f : BottomFilling C := by
    intro i p
    change price C.μ C.w i<1-C.q at p; rw [mass,table,ceiling] at p
    rw [kernel,anchor]; exact (master.star.filling i trivial).1 p
  exact ⟨C,mass,kernel,table,score,lo,hi,anchor,ceiling,dens,blk,f,remaining_of_spreads C dens f⟩

end Canonical

namespace StripPrototype
open SlotBounds.Check NonStrip.SlotField NonStripPart2.Boxes
attribute [local instance] Ring.intCast Semiring.natCast

private def liftP {n} (p : Poly n) : Poly (n+1) := .x p (.c 0) (.c 0)
private def eRow : Poly 5 :=
  liftP (.x (liftP (liftP (.x (.c 0) (.c (-2)) (.c 0)))) (.x (.c 1) (.c (-1)) (.c 0)) (.c 0))
private def vRow : Poly 5 :=
  .x (liftP (liftP (liftP (.x (.c 0) (.c (-1)) (.c 0)))))
    (liftP (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 1) (.c 0))) (.c 0)

/-- In order: score gap, total mass, price ceiling, normalized middle gap,
normalized maximum excess. All masses not named here remain unrestricted. -/
def box : Nat → SlotBounds.Check.I
  | 0 => ⟨197,220,5000⟩ | 1 => ⟨69,125,750⟩ | 2 => ⟨50,94,100⟩
  | 3 | 4 => ⟨0,4,25⟩ | _ => ⟨0,0,1⟩

def coords : Nat → R
  | 0 => 3/2-C.β | 1 => C.s | 2 => C.q | 3 => (C.D+C.t-1)/C.s
  | 4 => (C.D-1/2)/C.s | _ => 0

private theorem accepted : NonStripPart2.Boxes.verify [eRow,vRow] box (.stop [(0,1),(1,1)])=true := by decide +kernel

private theorem divideRow {s a b d : R} (sp : 0<s) (row : 0≤a*b-d*s) : 0≤a*(b/s)-d := by
  have eq : (a*(b/s)-d)*s=a*b-d*s := calc
    _ = a*((b/s)*s)-d*s := by grind only
    _ = _ := by rw [Field.div_mul_cancel (Ne.symm (Std.ne_of_lt sp))]
  apply Std.not_lt.mp; intro bad
  have h := OrderedRing.mul_lt_mul_of_pos_right bad sp; rw [eq] at h; grind only

/-- One rational leaf across the entire requested score interval, restricted
only by the displayed coordinate box. This is not a full strip cover. -/
theorem excludes (half : C.ρ=1/2) (bounds : ∀ i, inside (box i) (coords C i)) : False := by
  apply NonStripPart2.Boxes.sound (u:=coords C) (ps:=[eRow,vRow]) ?_ box bounds (.stop [(0,1),(1,1)]) accepted
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · have e := C.eLam_nonneg
    change 0≤(1-C.q)*(C.D+C.t-2*C.ρ)-2*(3/2-C.β)*C.s-2*C.q*(C.ρ-1/2) at e
    rw [half] at e
    have h := divideRow (a:=1-C.q) (b:=C.D+C.t-1) (d:=2*(3/2-C.β)) C.hs (by grind only)
    simp only [eRow,liftP,value,coords,Ring.intCast_neg,Ring.intCast_zero,Ring.intCast_one]
    grind only
  · have eqp := List.mem_singleton.mp hp; subst p
    have v := C.V_0_nonneg
    rw [C.V_0_eq] at v
    change 0≤(C.q-3*C.s)*(C.D-C.ρ)-(3*C.ρ-C.β)*C.s at v
    rw [half] at v
    have h := divideRow (a:=C.q-3*C.s) (b:=C.D-1/2) (d:=3/2-C.β) C.hs (by grind only)
    simp only [vRow,liftP,value,coords,Ring.intCast_neg,Ring.intCast_zero,Ring.intCast_one]
    grind only

private def ts (a b : Int) : Poly 2 :=
  .x (.x (.c 0) (.c a) (.c 0)) (.x (.c 0) (.c b) (.c 0)) (.c 0)
private def newRow : Poly 6 := liftP <| .x
  (.x (.x (.c 0) (ts (-2) 4) (ts 1 (-2))) (.x (.c 0) (.x (.c 1) (.c (-2)) (.c 0)) (.c 0)) (.c 0))
  (.c 1) (.c 0)

/-- In order: total mass, price, top mass fraction, wing width plus top
row excess, normalized reduced moment, score gap. -/
def spreadBox : Nat → SlotBounds.Check.I
  | 0 => ⟨110,115,1000⟩ | 1 => ⟨65,75,100⟩ | 2 => ⟨80,84,100⟩ | 3 => ⟨155,174,1000⟩
  | 4 => ⟨0,3,1000⟩ | 5 => ⟨197,220,5000⟩ | _ => ⟨0,0,1⟩

def spreadCoords : Nat → R
  | 0 => C.s | 1 => C.q | 2 => C.a/C.s | 3 => C.t-C.m+C.α_phys
  | 4 => (C.V_0-(C.D-C.t)*C.Z_phys)/C.s | 5 => 3/2-C.β | _ => 0

private theorem newAccepted : NonStripPart2.Boxes.verify [newRow] spreadBox (.stop [(0,1)])=true := by
  decide +kernel

/-- A second leaf, this time using the newly proved 2998 physical spread
rather than just the two baseline moment rows. -/
theorem excludes_spread (half : C.ρ=1/2) (fill : BottomFilling C)
    (bounds : ∀ i, inside (spreadBox i) (spreadCoords C i)) : False := by
  apply NonStripPart2.Boxes.sound (u:=spreadCoords C) (ps:=[newRow]) ?_ spreadBox bounds (.stop [(0,1)]) newAccepted
  intro p h; have ep := List.mem_singleton.mp h; subst p
  let U := C.a/C.s
  let L := C.V_0-(C.D-C.t)*C.Z_phys
  let H := C.t-C.m+C.α_phys
  have cap := (spread_and_twice C half fill 0 0 0).1
  change C.T*C.a*posR (C.a+(C.t-C.m)-2*C.s+C.α_phys)≤_ at cap
  have raw : C.T*C.a*posR (C.a+(C.t-C.m)-2*C.s+C.α_phys)≤L := by
    change _≤C.V_0-(C.D-C.t)*C.Z_phys; rw [C.V_0_eq]; exact cap
  have clip := OrderedRing.mul_le_mul_of_nonneg_left (posR_ge_self (C.a+(C.t-C.m)-2*C.s+C.α_phys))
      (OrderedRing.mul_nonneg C.T_nonneg C.a_nonneg)
  have idU : C.s*U=C.a := mulDiv C.hs _
  have idL := mulDiv C.hs L
  have norm : 0≤L/C.s-C.T*U*(H+C.s*(U-2)) := by
    apply Std.not_lt.mp; intro bad
    have opp := OrderedRing.mul_lt_mul_of_pos_left bad C.hs
    have eq : C.s*(L/C.s-C.T*U*(H+C.s*(U-2)))=L-C.T*C.a*(H+C.a-2*C.s) := calc
      _ = C.s*(L/C.s)-C.T*(C.s*U)*(H+C.s*U-2*C.s) := by grind only
      _ = _ := by rw [idU,idL]
    rw [eq] at opp; dsimp only [H] at opp; grind only
  simp only [newRow,ts,liftP,value,spreadCoords,Ring.intCast_neg,Ring.intCast_zero,Ring.intCast_one]
  dsimp only [U,L,H,T] at norm; grind only

end StripPrototype

end Erdos1033.Leaf4MiddleShortRemainder
