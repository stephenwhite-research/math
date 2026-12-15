import Erdos1033.HalfSupportToNonLeaf4VariationalComplete
import Erdos1033.EndToEndMasterAssembly

set_option autoImplicit false
set_option Elab.async false

noncomputable section
namespace Erdos1033.HalfSupportToWingsVariational

open Classical Lean.Grind
open FiniteGraphToStarLaws ExtremalKKT StepGraphonMaximizationToKKT
open UnconditionalAdmissibleKKT SimplexMassMaximizerRowCost
open StepKKTToMasterSelectedBridge StepKKTToLeaf4MiddleShort
open HalfSupportToMasterProfileGlue MasterGlue MasterProfileToContradiction
open Leaf4RawBills NonStripPart2 NonStripPart3
open LexSelectedToCutRemainderAndSelected (UniqueBottom)
open EndToEndBridgeV3 (realY0)

private theorem bottom_has_top (F : HalfSupportFace) (zero : F.profile.r=0)
    {i j k : Fin F.m} (pos : 0 < weightAt F.w (i,j,k)) (bot : F.profile.degree i=F.profile.m) :
    hasTop F.hm F.μ F.W (i,j,k) := by
  let e (z : Triple F.m) := if ¬hasTop F.hm F.μ F.W z ∧ hasBot F.hm F.μ F.W z then (1:R) else 0
  let n (z : Triple F.m) := weightAt F.w z * e z
  have nn (a b c) : 0≤n (a,b,c) := by
    dsimp only [n,e]; split
    · simpa only [Semiring.mul_one] using (F.face.table (a,b,c)).1
    · simp only [Semiring.mul_zero]; exact Std.le_refl _
  change fsum (fun a => fsum (fun b => fsum (fun c => n (a,b,c))))=0 at zero
  have h := (fsum_eq_zero_iff fun a => fsum_nonneg fun b => fsum_nonneg (nn a b)).mp zero i
  have h := (fsum_eq_zero_iff fun b => fsum_nonneg (nn i b)).mp h j
  have h := (fsum_eq_zero_iff (nn i j)).mp h k
  apply Classical.byContradiction; intro nt
  have hb : hasBot F.hm F.μ F.W (i,j,k) := Or.inl bot
  dsimp only [n,e] at h
  rw [ite_eq_left ⟨nt,hb⟩,Semiring.mul_one] at h
  exact (Std.ne_of_lt pos) h.symm

abbrev BottomPrice (F : HalfSupportFace) :=
  ∀ i, F.profile.degree i=F.profile.m → F.profile.star.p i=F.profile.star.q

theorem bottomPrice_of_unique (F : HalfSupportFace) (unique : UniqueBottom F) : BottomPrice F :=
  fun i h => congrArg (price F.μ F.w) (unique i h)

private theorem halfMassCalc {d s x A b : R} (h : 2*d*s≤A*(2*x)) (e : A*x≤1*x)
    (z : 1/2+x-(1/2-(3/2-d)*s)-s≤b) : s/2≤b := by grind only

private theorem nonnegDiv {u v : R} (hu : 0≤u) (hv : 0<v) : 0≤u/v := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg hu (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hv))

private theorem leOver {r s t : R} (ht : 0<t) (h : t*r≤s) : r≤s/t := by
  apply Std.not_lt.mp; intro bad
  have lt := OrderedRing.mul_lt_mul_of_pos_right bad ht
  rw [Field.div_mul_cancel (Ne.symm (Std.ne_of_lt ht))] at lt
  grind only

/-- No top-only triangle is needed by the reflected wing accounting. Its
    finite context can be built on a Leaf 3 table without changing any entry. -/
def physical (F : HalfSupportFace) (ctx : MasterContext F.profile realY0)
    (leaf : Leaf3 F.profile) (zero : F.profile.r=0) (sat : BottomPrice F) :
    StepKKTMiddleShortContext F.m := by
  let d := degree F.μ F.W
  let p := price F.μ F.w
  have fill (k) : p k<1-p F.bot → F.W F.bot k=1 := (ctx.star.filling k trivial).1
  have block (k) (na : ¬ Allowed F.W (AdmissibleZero F.μ F.W F.β) F.bot k) : 1≤p F.bot+p k := by
    apply Std.not_lt.mp; intro cheap
    have eq := fill k (by grind only)
    exact na (.inl (by rw [eq]; grind only))
  have ceil (i) : p i≤p F.bot := by
    by_cases bot : F.profile.degree i=F.profile.m
    · exact Std.le_of_eq (sat i bot)
    · exact HalfSupportToNonLeaf4VariationalComplete.exterior_price_ceiling F ctx i
        (Std.lt_of_le_of_ne (argMin_le F.hm d i) (Ne.symm bot))
  have small : F.β<3/2 := by have := F.beta_le_masterHi; grind only
  have bounds := faceKKT_q_ge_half_of_botBlockedCheap F.hm F.hp F.one F.feas.2.1 F.face F.hs_pos
    (Std.le_of_eq F.hdens.symm) small block ceil
  have order : F.profile.m<F.β-F.profile.D-F.profile.m ∧ F.β-F.profile.D-F.profile.m<F.profile.D := by
    obtain ⟨lo,hi⟩ := leaf.1
    change F.profile.m<F.β-F.profile.m-F.profile.D at lo
    change F.β-F.profile.m-F.profile.D<F.profile.D at hi
    constructor <;> grind only
  have mixed (i j k) (pos : 0<weightAt F.w (i,j,k)) (bot : d i=F.profile.m) :
      (d j=F.profile.D ∧ d k=F.β-F.profile.D-F.profile.m) ∨
      (d j=F.β-F.profile.D-F.profile.m ∧ d k=F.profile.D) := by
    have tt := bottom_has_top F zero pos bot
    change d i=F.profile.D ∨ d j=F.profile.D ∨ d k=F.profile.D at tt
    have sum := (ExtremalPriceCeilingAndBottomLaws.tight_of_weight_pos F.equalRowCost pos).2
    change d i+d j+d k=F.β at sum
    grind only
  exact {
    hK := F.hm, μ := F.μ, hp := F.hp, one := F.one, W := F.W, β := F.β, feas := F.feas,
    A_mask := AdmissibleZero F.μ F.W F.β, w := F.w, face := F.face, rows := F.stationary,
    half_le := Std.le_of_eq F.hdens.symm, β_lt := small, hs := F.hs_pos,
    m := F.profile.m, D := F.profile.D, q := p F.bot, hD_ge := le_argMax F.hm d, hm_le := argMin_le F.hm d,
    botAnchor := F.bot, hbot_deg := rfl, hbot_price := rfl, hD_attained := ⟨F.top,rfl⟩, hord := order,
    hq_bounds := ⟨bounds.1,bounds.2.1⟩, hp_le := ceil, hL_sat := sat, hbot_mixed := mixed }

section Face
variable (F : HalfSupportFace) (ctx : MasterContext F.profile realY0)
  (leaf : Leaf3 F.profile) (zero : F.profile.r=0) (sat : BottomPrice F)
local notation "C" => physical F ctx leaf zero sat
local notation "p" => MarkedToLP.state F.profile

theorem physical_masses : (C).Q=0 ∧ (C).b=(p).b ∧ (C).wM=(p).w ∧ (C).b+(C).w_c=(p).s-(C).δ := by
  have h := (C).face_profile_masses
  change _ ∧ _ ∧ F.profile.u=(C).b ∧ F.profile.q_m=(C).Q ∧ _ ∧ F.profile.w=(C).wM at h
  obtain ⟨_,_,u,q,_,w⟩ := h
  have qz := leaf.2
  have mp := (C).mass_partition; have wp := (C).w_partition
  change (C).b+(C).Q+(C).wM=(p).s at mp
  refine ⟨q.symm.trans qz,u.symm,w.symm,?_⟩
  grind only

theorem physical_filling : Leaf4MiddleShortRemainder.BottomFilling C :=
  fun i => (ctx.star.filling i trivial).1

def physicalRows : MiddleShort3006Inputs :=
  Leaf4MiddleShortAll41.all41 C F.hdens (physical_filling F ctx leaf zero sat)

include ctx leaf zero sat

private theorem extCore : StepKKTToNonLeaf4Bills.StepExtremalCore F.m F.μ F.one F.W F.β
    (AdmissibleZero F.μ F.W F.β) F.w := by
  refine ⟨EndToEndMasterAssembly.stepKKTCoreOfFace F,F.stationary,(C).hp_le,sat,?_⟩
  intro i no
  apply Std.not_lt.mp; intro cheap
  have hit := (ctx.star.filling i trivial).1 (show F.profile.star.p i<1-F.profile.star.q by
    change 1>F.profile.star.q+F.profile.star.p i at cheap; grind only)
  exact no (.inl (by change 0<F.profile.star.f i; rw [hit]; grind only))

private theorem sel : Selected F.profile := by
  let e := extCore F ctx leaf zero sat
  apply halfSupport_to_selected F
  refine ⟨fun i _ => e.botBlockedCheap i,e.priceCeiling,?_,?_,?_⟩
  · intro eq; exact ((Std.ne_of_lt leaf.1.2) eq).elim
  · intro _ _ rp; exact (Std.ne_of_lt rp) zero.symm
  · intro _; have m := (physical_masses F ctx leaf zero sat).2.1
    change (C).b=F.profile.u at m
    change 0<F.profile.u
    rw [←m]; exact (C).b_pos

private theorem highBills (high : F.profile.β/3<F.profile.t) : HighThirdBills F.profile :=
  StepKKTToNonLeaf4Bills.stepKKT_highThirdBills (extCore F ctx leaf zero sat) F.hdens ctx.toActive
    leaf zero high

private theorem levels : (C).D=(p).D ∧ (C).t=(p).t ∧ (C).m=(p).m ∧ (C).c=(p).c ∧
    (C).e_π=(p).e ∧ (C).α_phys=(p).α ∧ (C).eLam=unseen p ∧ (C).V_0=(p).V₀ ∧
    (C).Z_phys=(p).Z ∧ (C).gB_phys=gWing p := by
  let c := C
  have half : c.ρ=1/2 := F.hdens
  have d : c.D=F.profile.D := rfl
  have m : c.m=F.profile.m := rfl
  have b : c.β=F.profile.β := rfl
  have q : c.q=F.profile.star.q := rfl
  have s : c.s=F.profile.s := rfl
  have y : c.b=F.profile.u := (physical_masses F ctx leaf zero sat).2.1
  change c.D=_ ∧ c.t=_ ∧ c.m=_ ∧ c.c=_ ∧ c.e_π=_ ∧ c.α_phys=_ ∧ c.eLam=_ ∧
    c.V_0=_ ∧ c.Z_phys=_ ∧ c.gB_phys=_
  rw [c.V_0_eq,c.gB_phys_eq]
  dsimp only [StepKKTMiddleShortContext.t,StepKKTMiddleShortContext.c,
    StepKKTMiddleShortContext.e_π,StepKKTMiddleShortContext.α_phys,StepKKTMiddleShortContext.eLam,
    StepKKTMiddleShortContext.dx,StepKKTMiddleShortContext.dg,StepKKTMiddleShortContext.u,
    StepKKTMiddleShortContext.uρ,StepKKTMiddleShortContext.η,StepKKTMiddleShortContext.Z_phys,
    StepKKTMiddleShortContext.A,State.D,State.t,State.m,State.c,State.β,State.e,State.α,State.V₀,
    State.N,State.Z,State.A,unseen,gWing,MarkedToLP.state,Profile.t]
  rw [half,d,m,b,q,s,y]; grind only

theorem physical_guards (high : F.profile.β/3<F.profile.t) (price : 16/25<F.profile.star.q) :
    (C).β<3*(C).t ∧ (C).Q<(C).α_phys ∧ 0<(C).T ∧ 2*(C).A*(C).eLam<(C).T*(C).a ∧
    0<(C).gB_phys ∧ (C).wM≤(C).b := by
  let c := C
  let x := p
  have pay := highBills F ctx leaf zero sat high
  obtain ⟨_,two,exp⟩ := highPriceAnchorRange (sel F ctx leaf zero sat) leaf (Std.le_of_lt price) pay
  obtain ⟨D,t,m,cost,e,α,K,_,_,gb⟩ := levels F ctx leaf zero sat
  obtain ⟨qz,b,w,_⟩ := physical_masses F ctx leaf zero sat
  have below := pay.2.2.1
  change x.α≤x.b+F.profile.r at below
  rw [zero,AddCommMonoid.add_zero] at below
  have bnd : x.α≤c.b := b ▸ below
  have eqA : c.A=x.A := rfl
  have eqT : c.T=x.T := rfl
  have eqs : c.s=x.s := rfl
  have a : c.a=c.b := by change c.b+c.Q=c.b; rw [qz,AddCommMonoid.add_zero]
  have qp : 16/25<c.q := price
  have tp : 0<c.T := by dsimp only [StepKKTMiddleShortContext.T]; grind only
  have ap := c.A_pos
  have sp := c.hs
  have rad : 2*c.eLam<(32/125)*c.s := by
    change 2*unseen x<(32/125)*x.s at two; exact K ▸ two
  have ecap : (19/50)*c.A*c.s<c.T*c.α_phys := by
    change (19/50)*x.A*x.s<x.T*x.α at exp
    change c.α_phys=x.α at α; rw [α]; exact exp
  have ac := OrderedRing.mul_pos (OrderedRing.mul_pos (show (0:R)<19/50 by grind only) ap) sp
  have alpos : 0<c.α_phys := by
    apply Std.not_le.mp; intro nonpos
    have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Std.le_of_lt tp) nonpos; grind only
  have t₀ : c.t=F.profile.t := by
    change F.profile.β-F.profile.D-F.profile.m=F.profile.β-F.profile.m-F.profile.D; grind only
  have hip : c.β<3*c.t := by rw [t₀]; change F.profile.β<3*F.profile.t; grind only
  have sep : 2*c.A*c.eLam<c.T*c.a := by
    have r := OrderedRing.mul_lt_mul_of_pos_left rad ap
    have m := OrderedRing.mul_le_mul_of_nonneg_left (α.symm ▸ bnd) (Std.le_of_lt tp)
    rw [a]; grind only
  have gp : 0<c.gB_phys := by
    have e₀ := Leaf4MiddleShortRemainder.spoke_surplus_pos c
    change c.e_π=x.e at e; change c.gB_phys=x.e+x.b-x.α at gb
    grind only
  have dpos : 0<x.d := by
    change 0<3/2-F.β; have := F.beta_le_masterHi; grind only
  have ds := OrderedRing.mul_pos dpos sp
  have tD : x.t<x.D := t ▸ D ▸ c.t_lt_D
  have gx : x.g≤2*x.x := by dsimp only [State.t,State.D] at tD; grind only
  have ag : 2*x.d*x.s≤x.A*x.g := pay.2.1
  have lx := OrderedRing.mul_le_mul_of_nonneg_left gx (Std.le_of_lt ap)
  have acap : x.A≤1 := by change 1-c.q≤1; grind only
  have xp : 0<x.x := by
    apply Std.not_le.mp; intro neg
    have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Std.le_of_lt ap) neg
    change 0<x.d*x.s at ds; grind only
  have ax := OrderedRing.mul_le_mul_of_nonneg_right acap (Std.le_of_lt xp)
  have mass := c.mass_partition
  have cap : c.s/2≤c.b := by
    dsimp only [State.α,State.D,State.c,State.β] at bnd
    change x.s/2≤c.b
    change 2*x.d*x.s≤x.A*x.g at ag
    have xcap : x.A*x.g≤x.A*(2*x.x) := lx
    have dd : 2*x.d*x.s≤x.A*(2*x.x) := Std.le_trans ag xcap
    exact halfMassCalc dd ax bnd
  change c.β<3*c.t ∧ c.Q<c.α_phys ∧ _ ∧ _ ∧ _ ∧ _
  exact ⟨hip,qz ▸ alpos,tp,sep,gp,by grind only⟩

omit ctx leaf zero sat in
private theorem div_le_one {a b : R} (bp : 0<b) (le : a≤b) : a/b≤1 := by
  have inv := Field.div_mul_cancel (x:=a) (Ne.symm (Std.ne_of_lt bp))
  apply Std.not_lt.mp; intro bad
  have := OrderedRing.mul_lt_mul_of_pos_right bad bp
  grind only

/-- Quantities on the single actual table, with both a measured spread and
    its scalar upper bound. The first purchase has no small-mass exception. -/
structure ScalarWingRows (x : State R) (δ P : R) : Prop where
  mass : 0≤δ ∧ δ≤x.w
  cash : (x.b-gWing x)*δ≤jWing x
  purchase :
    let L := x.T*(x.s+x.b-δ)/x.A
    δ*(L+x.Z-x.N)≤L*unseen x/x.T
  cap : P≤spreadCap x δ
  deficit : x.k*(x.s-δ)*x.T/x.A+x.T*(x.M*(x.w-δ)-P)≤x.V₀

theorem scalarWingRows (high : F.profile.β/3<F.profile.t) (price : 16/25<F.profile.star.q) :
    ScalarWingRows p (C).δ (C).P_W := by
  let c := C
  let x := p
  obtain ⟨hip,qa,tp,sep,gp,wb⟩ := physical_guards F ctx leaf zero sat high price
  obtain ⟨D,t,m,cc,e,α,K,V,Z,gb⟩ := levels F ctx leaf zero sat
  obtain ⟨qz,b,w,center⟩ := physical_masses F ctx leaf zero sat
  have a : c.a=c.b := by change c.b+c.Q=c.b; rw [qz,AddCommMonoid.add_zero]
  have wc : c.w_c=x.w-c.δ := by have v := c.w_partition; change c.wM=x.w at w; grind only
  have cash := c.high_cash hip
  have refl := Leaf4MiddleShortAll41.reflectedSpread c hip qa tp sep gp
  have bud := (c.reflected_budget hip qa tp).2
  have cost := Leaf4MiddleShortRemainder.reflected_degree_cost c
  have δn := c.δ_nonneg; have wn := c.w_c_nonneg
  have f := Std.le_trans (maxR_ge_right 0 c.gB_phys) (maxR_ge_left (maxR 0 c.gB_phys) c.e_π)
  have paid := OrderedRing.mul_le_mul_of_nonneg_right f wn
  have cp : c.C_phys=x.m-x.c := by change c.m-c.c=_; rw [m,cc]
  have T : c.T=x.T := rfl
  have A : c.A=x.A := rfl
  have M : c.D-c.m=x.M := by rw [D,m]; rfl
  have k : c.D-c.t=x.k := by rw [D,t]; rfl
  have costlow := OrderedRing.mul_le_mul_of_nonneg_left
    (posR_ge_self ((c.D-c.m)*c.w_c-c.P_W)) c.T_nonneg
  have ca : 0<c.b+c.w_c := by have := c.b_pos; grind only
  have c2 : 2*c.w_c≤c.b+c.w_c := by have := c.w_partition; grind only
  have one : maxR 1 (2*c.w_c/(c.b+c.w_c))=1 := by
    have h := div_le_one ca c2; unfold maxR; split <;> grind only
  have rho := c.w_partition
  have kr : 0≤c.A*c.eLam/c.T := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt c.A_pos) c.eLam_nonneg)
      (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr tp))
  have extra := OrderedRing.mul_nonneg δn kr
  let L := x.T*(x.s+x.b-c.δ)/x.A
  have Lc : (c.T/c.A)*(c.b+c.Q+c.b+c.w_c)=L := by
    have add : c.b+c.Q+c.b+c.w_c=c.b+(c.b+c.w_c) := by rw [qz]; grind only
    dsimp only [L]; rw [add,center,b]; simp only [Field.div_eq_mul_inv]; grind only
  have Lnon : 0≤L := by
    rw [←Lc]
    exact OrderedRing.mul_nonneg (nonnegDiv c.T_nonneg c.A_pos)
      (by have := c.b_nonneg; have := c.Q_nonneg; grind only)
  refine ⟨⟨δn,by grind only⟩,?_,?_,?_,?_⟩
  · change c.b*c.δ+c.bridgeFloor*c.w_c+c.Q*c.topFloor≤c.b*(c.C_phys-c.b-c.e_π) at cash
    change c.gB_phys*c.w_c≤c.bridgeFloor*c.w_c at paid
    rw [qz,cp,e,b,wc] at cash
    rw [gb,wc] at paid
    dsimp only [jWing]; grind only
  · change c.δ*(L+x.Z-x.N)≤L*unseen x/x.T
    have out : c.T*c.δ*(L+x.Z-x.N)≤L*c.eLam := by
      by_cases good : 0<L+x.Z-x.N
      · have row := Leaf4MiddleShortRemainder.high_rlo c F.hdens (physical_filling F ctx leaf zero sat) 0 0 0
        let R₀ := (c.T/c.A)*(c.b+c.Q+c.b+c.w_c)
        change c.β<3*c.t → c.Q<c.α_phys → 0<c.T → 2*c.A*c.eLam<c.T*(c.b+c.Q) →
          0<R₀+c.Z_phys-c.F_phys → c.T*c.δ*(R₀+c.Z_phys-c.F_phys)≤R₀*c.eLam at row
        have eq : R₀=L := Lc
        have nf : c.F_phys=x.N := rfl
        rw [eq,Z,nf] at row; exact row hip qa tp sep good
      · have nn := OrderedRing.mul_nonneg Lnon c.eLam_nonneg
        have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos
          (OrderedRing.mul_nonneg c.T_nonneg δn) (Std.not_lt.mp good)
        grind only
    rw [K,T,Semiring.mul_assoc] at out
    exact leOver (show 0<x.T from tp) out
  · rw [one,Semiring.one_mul,qz,Semiring.mul_zero] at refl
    have upper : c.P_W≤c.b*c.C_phys-c.b*c.α_phys-c.gB_phys*(c.b+c.w_c)+
        c.w_c*(c.A*c.eLam/c.T+3*c.δ) := by
      rw [qz,a] at bud; rw [a] at refl; grind only
    rw [b,cp,α,gb,wc,A,K,T] at upper
    rw [A,K,T] at extra
    have sq := OrderedRing.sq_nonneg (a:=c.δ)
    dsimp only [spreadCap,jWing,gWing] at upper ⊢
    simp only [Field.div_eq_mul_inv] at upper extra ⊢
    grind only
  · rw [M,k,V] at cost
    rw [M] at costlow
    rw [center,wc,T,A] at cost
    rw [wc,T] at costlow
    simp only [Field.div_eq_mul_inv] at cost ⊢
    grind only

end Face
namespace WingPrice
open StepKKTMiddleShortContext
open SupportIndexedMarkLawsAndMoments (PosSupp posSuppMoment posSuppIntegral_lift)

variable {n : Nat} (C : StepKKTMiddleShortContext n)
private abbrev av := KKTToSection.vertexMoment C.μ C.hp
private abbrev ti (f : Triple n → R) := tripleIntegral C.wt f

private theorem monoT {f g : Triple n → R} (point : ∀ τ, 0<C.wt τ → f τ≤g τ) : ti C f≤ti C g := by
  unfold ti
  rw [←(posSuppIntegral_lift C.wt_nonneg f).1,←(posSuppIntegral_lift C.wt_nonneg g).1]
  exact (posSuppMoment C.w).mono (fun z => point z.val z.property)

private theorem addT (f g : Triple n → R) : ti C (fun z => f z+g z)=ti C f+ti C g := by
  simp only [ti,tripleIntegral,←fsum_add]
  exact fsum_congr fun i => fsum_congr fun j => fsum_congr fun l => by grind only

private theorem scaleT (a : R) (f : Triple n → R) : ti C (fun z => a*f z)=a*ti C f := by
  simp only [ti,tripleIntegral,←fsum_scale]
  exact fsum_congr fun i => fsum_congr fun j => fsum_congr fun l => by grind only

private theorem mulDiv' {u : R} (pos : 0<u) (v : R) : u*(v/u)=v := by
  rw [CommSemiring.mul_comm,Field.div_mul_cancel (Ne.symm (Std.ne_of_lt pos))]

private def G (i : Fin n) := posR (C.p i-C.A)/C.p i
private def g (i : Fin n) := (C.q-C.p i)/C.p i
private def O (i : Fin n) := if C.isL i then 0 else G C i
private def cost (i : Fin n) := g C i*(C.D-C.d i)
private def surplus (i : Fin n) := O C i*(C.d i-C.m)
def exterior := C.E_phys-(C.T/C.q)*C.b

private theorem facts {i : Fin n} (hp : 0<C.p i) :
    0≤G C i ∧ G C i≤C.T/C.q ∧ 0≤g C i ∧ 0≤O C i ∧ 0≤cost C i ∧ 0≤surplus C i := by
  have f := nonnegDiv (posR_nonneg (C.p i-C.A)) hp
  have b : 0≤g C i := nonnegDiv (by have := C.hp_le i; grind only) hp
  have o : 0≤O C i := by unfold O; split <;> first | exact f | exact Std.le_refl _
  exact ⟨f,G_le_T_div_q C.hq_bounds.1 C.hq_bounds.2 hp (C.hp_le i),b,o,
    OrderedRing.mul_nonneg b (by have := C.hD_ge i; grind only),
    OrderedRing.mul_nonneg o (by have := C.hm_le i; grind only)⟩

private theorem exterior_paid : ti C (fun τ => slots τ (O C))=exterior C := by
  unfold ti; rw [←C.pi_integral]
  have eq (i) : C.p i*O C i=posR (C.p i-C.A)-(C.T/C.q)*(C.p i*C.indV C.isL i) := by
    by_cases b : C.isL i
    · have pd := C.hL_sat i b
      simp only [O,b,indV,ite_true,Semiring.mul_zero,Semiring.mul_one,pd]
      have T : C.q-C.A=C.T := by dsimp only [A,T]; grind only
      rw [T,posR_of_nonneg C.T_nonneg,Field.div_mul_cancel (Ne.symm (Std.ne_of_lt C.q_pos))]
      grind only
    · simp only [O,b,indV,ite_false,Semiring.mul_zero]
      by_cases hp : 0<C.p i
      · have val : C.p i*G C i=posR (C.p i-C.A) := mulDiv' hp _
        grind only
      · have z := Std.le_antisymm (Std.not_lt.mp hp) (C.p_nonneg i)
        rw [z,Semiring.zero_mul,posR_of_nonpos (by have := C.A_pos; grind only)]; grind only
  change (av C).val (fun i => C.p i*O C i)=exterior C
  rw [funext eq,(av C).sub,(av C).scale]
  change C.E_phys-(C.T/C.q)*mean C.μ (fun i => C.p i*C.indV C.isL i)=_
  rw [C.pi_L_eq]
  rfl

private theorem cost_paid : ti C (fun τ => slots τ (cost C))≤C.V_0 := by
  unfold ti; rw [←C.pi_integral]
  apply (av C).mono
  intro i
  change C.p i*cost C i≤(C.q-C.p i)*(C.D-C.d i)
  by_cases hp : 0<C.p i
  · unfold cost g; rw [←Semiring.mul_assoc,mulDiv' hp]; exact Std.le_refl _
  · have z := Std.le_antisymm (Std.not_lt.mp hp) (C.p_nonneg i)
    rw [z,Semiring.zero_mul]
    exact OrderedRing.mul_nonneg (by have := C.q_pos; grind only) (by have := C.hD_ge i; grind only)

private theorem bridge_cost {v : Fin n} (hv : C.isB v) (hp : 0<C.p v) :
    C.T*(C.D-C.t)≤C.A*cost C v := by
  have cheap := Leaf4MiddleShortRemainder.bridgeCheap C hv
  have eq := mulDiv' hp (C.q-C.p v)
  change C.p v*g C v=C.q-C.p v at eq
  have le := OrderedRing.mul_le_mul_of_nonneg_right cheap (facts C hp).2.2.1
  have ed : C.T≤C.A*g C v := by
    have a : C.T=C.q-C.A := by dsimp only [T,A]; grind only
    grind only
  have k : 0≤C.D-C.t := by have := C.t_lt_D; grind only
  have := OrderedRing.mul_le_mul_of_nonneg_right ed k
  dsimp only [cost]; rw [hv.1]; grind only

private theorem centeredPair {x y : Fin n} (px : 0<C.p x) (py : 0<C.p y)
    (nx : ¬C.isL x) (ny : ¬C.isL y) (sum : C.d x+C.d y=C.D+C.m) :
    2*C.T*(C.D-C.m)-C.T*absR (C.d x-C.d y) ≤
      2*C.A*(cost C x+cost C y)+C.q*(C.D-C.m)*(O C x+O C y) := by
  have h := paired_twoA_g_plus_q_G_ge C.hq_bounds.1 C.hq_bounds.2 px py (C.hp_le x) (C.hp_le y)
    (show 0≤C.D-C.d x by have := C.hD_ge x; grind only)
    (show 0≤C.D-C.d y by have := C.hD_ge y; grind only)
  have sw : absR (C.D-C.d x-(C.D-C.d y))=absR (C.d x-C.d y) := by
    rw [show C.D-C.d x-(C.D-C.d y)= -(C.d x-C.d y) by grind only,absR_symm]
  rw [show C.D-C.d x+(C.D-C.d y)=C.D-C.m by grind only,sw] at h
  simpa only [O,nx,ny,ite_false,G,g,cost,T,A] using h

/-- Sum of the deficit and the exterior price payment on the same pair of
    wings. The third bill does not require the separate uncentered price estimate. -/
theorem joint : C.T*(C.D-C.t)*(C.b+C.w_c)+C.T*(C.D-C.m)*C.w_c-
    C.q*(C.D-C.m)*exterior C/2-C.T*C.P_W/2≤C.A*C.V_0 := by
  let k := C.D-C.t
  let M := C.D-C.m
  have Mnn : 0≤M := by have := C.m_lt_t; have := C.t_lt_D; dsimp only [M]; grind only
  have qM := OrderedRing.mul_nonneg (Std.le_of_lt C.q_pos) Mnn
  have an := Std.le_of_lt C.A_pos
  have pay (τ : Triple n) (hp : 0<C.wt τ) :
      2*C.T*k*C.indT C.isU τ+(2*C.T*k+2*C.T*M)*C.indT C.isW_cen τ+
      (-C.T)*(C.indT C.isW_cen τ*C.wWingDiff τ)≤
      2*C.A*slots τ (cost C)+C.q*M*slots τ (O C) := by
    rcases τ with ⟨i,j,l⟩
    obtain ⟨pi,pj,pl⟩ := C.wt_pos_price_pos hp
    have paid {i} (p : 0<C.p i) : 0≤C.A*cost C i ∧ 0≤C.q*M*O C i :=
      ⟨OrderedRing.mul_nonneg an (facts C p).2.2.2.2.1,
       OrderedRing.mul_nonneg qM (facts C p).2.2.2.1⟩
    obtain ⟨ni,oi⟩ := paid pi; obtain ⟨nj,oj⟩ := paid pj; obtain ⟨nl,ol⟩ := paid pl
    by_cases mix : C.isU (i,j,l)
    · have nc : ¬C.isW_cen (i,j,l) := fun h => h.1.1 mix
      simp only [indT,mix,nc,ite_true,ite_false,slots,Semiring.mul_one,Semiring.mul_zero,Semiring.zero_mul]
      rcases C.isU_slots hp mix with ⟨_,⟨_,b⟩|⟨b,_⟩⟩|⟨_,⟨_,b⟩|⟨b,_⟩⟩|⟨_,⟨_,b⟩|⟨b,_⟩⟩
      all_goals have paid := bridge_cost C b (by assumption); dsimp only [k]; grind only
    · by_cases cen : C.isW_cen (i,j,l)
      · have nz := cen.1.1
        have niL : ¬C.isL i := fun h => nz (.inl h)
        have njL : ¬C.isL j := fun h => nz (.inr (.inl h))
        have nlL : ¬C.isL l := fun h => nz (.inr (.inr h))
        have su := C.wt_pos_sum hp; dsimp only [slots] at su
        have ord := C.Dtm_eq_β
        simp only [indT,mix,cen,ite_true,ite_false,slots,wWingDiff,Semiring.mul_one,Semiring.mul_zero,Semiring.one_mul]
        dsimp only [M,k] at *
        by_cases bi : C.isB i
        · rw [ite_eq_left bi]
          have b := bi.1; have e := bridge_cost C bi pi
          have w := centeredPair C pj pl njL nlL (by grind only)
          grind only
        · rw [ite_eq_right bi]
          by_cases bj : C.isB j
          · rw [ite_eq_left bj]
            have b := bj.1; have e := bridge_cost C bj pj
            have w := centeredPair C pl pi nlL niL (by grind only)
            grind only
          · rw [ite_eq_right bj]
            have bl : C.isB l := (cen.2.resolve_left bi).resolve_left bj
            have b := bl.1; have e := bridge_cost C bl pl
            have w := centeredPair C pi pj niL njL (by grind only)
            grind only
      · simp only [indT,mix,cen,ite_false,slots,Semiring.mul_zero,Semiring.zero_mul]; grind only
  have all := monoT C pay
  rw [addT,addT,scaleT,scaleT,scaleT,addT,scaleT,scaleT,exterior_paid] at all
  change 2*C.T*k*C.b+(2*C.T*k+2*C.T*M)*C.w_c+(-C.T)*C.P_W≤
    2*C.A*ti C (fun τ => slots τ (cost C))+C.q*M*exterior C at all
  have cap := OrderedRing.mul_le_mul_of_nonneg_left (cost_paid C) an
  dsimp only [k,M] at all; grind only

private def holes (h j i : Fin n) := (C.q-C.p i)*(1-C.W h i-C.W j i)/C.p i

private theorem hole_paid {h j : Fin n} (hh : C.isH h) (dj : C.d j=C.t) (edge : 0<C.W h j) :
    ti C (fun τ => slots τ (holes C h j))≤C.eLam := by
  unfold ti; rw [←C.pi_integral,←C.HB_probe_lambda_mean h j hh dj]
  apply (av C).mono
  intro i
  by_cases hp : 0<C.p i
  · exact Std.le_of_eq (mulDiv' hp _)
  · have z := Std.le_antisymm (Std.not_lt.mp hp) (C.p_nonneg i)
    have nn := C.HB_probe_term_nonneg hh dj edge i
    change C.p i*holes C h j i≤_; rw [z,Semiring.zero_mul] at *; exact nn

private theorem adjacent {x y : Fin n} (px : 0<C.p x) (py : 0<C.p y) (sign : C.p x+C.p y≤1) :
    C.A*G C y≤C.q*g C x := by
  have gx := (facts C px).2.2.1
  have gy := (facts C py).1
  have ey : C.p y*G C y=posR (C.p y-C.A) := mulDiv' py _
  have ex : C.p x*g C x=C.q-C.p x := mulDiv' px _
  have xx := OrderedRing.mul_le_mul_of_nonneg_right (C.hp_le x) gx
  by_cases small : C.p y≤C.A
  · have z : G C y=0 := by unfold G; rw [posR_of_nonpos (by grind only),Field.div_eq_mul_inv,Semiring.zero_mul]
    rw [z,Semiring.mul_zero]; exact OrderedRing.mul_nonneg (Std.le_of_lt C.q_pos) gx
  · have a := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt (Std.not_le.mp small)) gy
    rw [posR_of_nonneg (by grind only)] at ey
    have aa : C.A=1-C.q := rfl
    grind only

private theorem weighted_three {S t r a b c i j k : R} (ni : 0≤i) (nj : 0≤j) (nk : 0≤k)
    (sum : 1≤i+j+k) (as : S-t≤r*a) (bs : S-t≤r*b) (cs : S-t≤r*c)
    (na : 0≤r*a) (nb : 0≤r*b) (nc : 0≤r*c) : S-t≤r*(a*i+b*j+c*k) := by
  by_cases v : 0≤S-t
  · have tot := OrderedRing.mul_le_mul_of_nonneg_left sum v
    have ai := OrderedRing.mul_le_mul_of_nonneg_right as ni
    have bj := OrderedRing.mul_le_mul_of_nonneg_right bs nj
    have ck := OrderedRing.mul_le_mul_of_nonneg_right cs nk
    grind only
  · have := OrderedRing.mul_nonneg na ni; have := OrderedRing.mul_nonneg nb nj
    have := OrderedRing.mul_nonneg nc nk; grind only

private theorem uncenteredExcess {h j i v l : Fin n} (hi : C.β<3*C.t) (hh : C.isH h)
    (dj : C.d j=C.t) (edge : 0<C.W h j) (wt : 0<C.wt (i,v,l)) (unc : C.isW_unc (i,v,l)) :
    C.A*slots (i,v,l) (G C)-C.A*(2*C.T)≤C.q*slots (i,v,l) (holes C h j) ∧
    C.A*slots (i,v,l) (G C)-C.A*(C.T/C.q)≤(2*C.q)*slots (i,v,l) (holes C h j) := by
  let xi (u : Fin n) := 1-C.W h u-C.W j u
  have db := C.isW_bounds wt unc.1
  have xiNN {u} (e : C.m<C.d u) : 0≤xi u := by have := C.HB_probe_non_bottom_le_one hh dj edge e; unfold xi; grind only
  have total := C.uncentered_probe_xi_ge_one hi hh dj edge wt unc
  change 1≤xi i+xi v+xi l at total
  obtain ⟨pi,pv,pl⟩ := C.wt_pos_price_pos wt
  obtain ⟨iv,vl,li⟩ := C.wt_pos_occ wt
  have a := C.face.signs.occupied _ _ iv
  have b := C.face.signs.occupied _ _ vl
  have c := C.face.signs.occupied _ _ li
  change C.p i+C.p v≤1 at a; change C.p v+C.p l≤1 at b; change C.p l+C.p i≤1 at c
  have localBound {x y z : Fin n} (px : 0<C.p x) (py : 0<C.p y) (pz : 0<C.p z)
      (xy : C.p x+C.p y≤1) (xz : C.p x+C.p z≤1) :
      C.A*(G C x+G C y+G C z)-C.A*(2*C.T)≤C.q*g C x ∧
      C.A*(G C x+G C y+G C z)-C.A*(C.T/C.q)≤(2*C.q)*g C x := by
    have yz := adjacent C px py xy
    have zz := adjacent C px pz xz
    have pair : G C x+G C y≤2*C.T :=
      paired_G_sum_le C.hq_bounds.1 C.hq_bounds.2 px py (C.hp_le x) (C.hp_le y) xy
    have s := OrderedRing.mul_le_mul_of_nonneg_left pair (Std.le_of_lt C.A_pos)
    have mx := OrderedRing.mul_le_mul_of_nonneg_left (facts C px).2.1 (Std.le_of_lt C.A_pos)
    constructor <;> grind only
  have x := localBound pi pv pl a (by grind only)
  have y := localBound pv pl pi b (by grind only)
  have z := localBound pl pi pv c (by grind only)
  have gnn {u} (pu : 0<C.p u) : 0≤C.q*g C u := OrderedRing.mul_nonneg (Std.le_of_lt C.q_pos) (facts C pu).2.2.1
  have gi := gnn pi; have gv := gnn pv; have gl := gnn pl
  have eq (u) : holes C h j u=g C u*xi u := by
    dsimp only [holes,g,xi]; simp only [Field.div_eq_mul_inv]; grind only
  dsimp only [slots]; rw [eq,eq,eq]
  constructor <;> apply weighted_three (xiNN db.1) (xiNN db.2.2.1) (xiNN db.2.2.2.2.1) total
  all_goals first | assumption | (obtain ⟨_,_⟩ := x; obtain ⟨_,_⟩ := y; obtain ⟨_,_⟩ := z; grind only)

def centerEx := ti C (fun τ => C.indT C.isW_cen τ*slots τ (O C))

private theorem cheapO {i : Fin n} (cheap : C.p i≤C.A) : O C i=0 := by
  unfold O G; split
  · rfl
  · rw [posR_of_nonpos (by grind only),Field.div_eq_mul_inv,Semiring.zero_mul]

/-- Two estimates of the same exterior excess: one bounds all neither-triangles,
    the other keeps the exact centered excess and bounds only the remainder. -/
theorem exterior_bounds (hi : C.β<3*C.t) (qa : C.Q<C.α_phys) (qz : C.Q=0) :
    0≤exterior C ∧ exterior C≤2*C.T*C.wM+C.q*C.eLam/C.A ∧
      exterior C≤centerEx C+(C.T/C.q)*C.δ+2*C.q*C.eLam/C.A := by
  obtain ⟨h,j,edge,hh,dj⟩ := C.exists_HB_pair
  have charge := hole_paid C hh dj edge
  let r := C.T/C.q
  let xH := holes C h j
  have pay (on : Bool) (τ : Triple n) (hp : 0<C.wt τ) :
      C.A*slots τ (O C)≤C.A*(3*r)*C.indT C.isQ τ+
      (if on then C.A*(C.indT C.isW_cen τ*slots τ (O C)) else C.A*(2*C.T)*C.indT C.isW_cen τ)+
      (if on then C.A*r else C.A*(2*C.T))*C.indT C.isW_unc τ+
      (if on then 2*C.q else C.q)*slots τ xH := by
    rcases τ with ⟨u,v,l⟩
    obtain ⟨pu,pv,pl⟩ := C.wt_pos_price_pos hp
    have hn (i) (pp : 0<C.p i) : 0≤xH i := nonnegDiv (C.HB_probe_term_nonneg hh dj edge i) pp
    have sH : 0≤slots (u,v,l) xH := by have := hn _ pu; have := hn _ pv; have := hn _ pl; dsimp only [slots]; grind only
    have qH := OrderedRing.mul_nonneg (Std.le_of_lt C.q_pos) sH
    have le {i} (pp : 0<C.p i) : O C i≤G C i := by
      unfold O; split <;> first | exact (facts C pp).1 | exact Std.le_refl _
    have os : slots (u,v,l) (O C)≤slots (u,v,l) (G C) := by
      have := le pu; have := le pv; have := le pl; dsimp only [slots]; grind only
    have as := OrderedRing.mul_le_mul_of_nonneg_left os (Std.le_of_lt C.A_pos)
    have oq {i} (pp : 0<C.p i) : C.A*O C i≤C.A*r :=
      OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans (le pp) (facts C pp).2.1) (Std.le_of_lt C.A_pos)
    have qc := OrderedRing.mul_nonneg (Std.le_of_lt C.A_pos) (nonnegDiv C.T_nonneg C.q_pos)
    by_cases mix : C.isU (u,v,l)
    · have nq : ¬C.isQ (u,v,l) := fun x => x.1 mix
      have nc : ¬C.isW_cen (u,v,l) := fun x => x.1.1 mix
      have nu : ¬C.isW_unc (u,v,l) := fun x => x.1.1 mix
      have hzero {i} (top : C.isH i) := cheapO C (C.top_price_le_A_of_Q_lt_alpha qa top)
      have bzero {i} (br : C.isB i) := cheapO C (Leaf4MiddleShortRemainder.bridgeCheap C br)
      have lzero {i} (lo : C.isL i) : O C i=0 := ite_eq_left lo
      rcases C.isU_slots hp mix with ⟨l₁,⟨t₁,b₁⟩|⟨b₁,t₁⟩⟩|⟨l₁,⟨t₁,b₁⟩|⟨b₁,t₁⟩⟩|⟨l₁,⟨t₁,b₁⟩|⟨b₁,t₁⟩⟩
      all_goals cases on <;> simp only [indT,nq,nc,nu,ite_false,ite_true,Bool.false_eq_true,slots,lzero l₁,hzero t₁,bzero b₁] at * <;> grind only
    · by_cases wing : C.isQ (u,v,l)
      · have nc : ¬C.isW_cen (u,v,l) := fun x => x.1.2 wing
        have nu : ¬C.isW_unc (u,v,l) := fun x => x.1.2 wing
        have := oq pu; have := oq pv; have := oq pl
        cases on <;> simp only [indT,wing,nc,nu,ite_false,ite_true,Bool.false_eq_true,slots] at * <;> grind only
      · by_cases cen : C.isW_cen (u,v,l)
        · have nu : ¬C.isW_unc (u,v,l) := fun x => x.2 cen
          have occ := C.wt_pos_occ hp
          have pair {x y} (px : 0<C.p x) (py : 0<C.p y) (edge : 0<C.W x y) :
              C.A*(O C x+O C y)≤C.A*(2*C.T) :=
            OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans (OrderedAdd.add_le_add (le px) (le py))
              (paired_G_sum_le C.hq_bounds.1 C.hq_bounds.2 px py (C.hp_le x) (C.hp_le y)
                (C.face.signs.occupied _ _ edge))) (Std.le_of_lt C.A_pos)
          have bound : C.A*slots (u,v,l) (O C)≤C.A*(2*C.T) := by
            dsimp only [slots]
            rcases cen.2 with z|z|z
            all_goals rw [cheapO C (Leaf4MiddleShortRemainder.bridgeCheap C z)]
            · have := pair pv pl occ.2.1; grind only
            · have := pair pl pu occ.2.2; grind only
            · have := pair pu pv occ.1; grind only
          cases on <;> simp only [indT,wing,cen,nu,ite_false,ite_true,Bool.false_eq_true] <;> grind only
        · have unc : C.isW_unc (u,v,l) := ⟨⟨mix,wing⟩,cen⟩
          obtain ⟨v₁,v₂⟩ := uncenteredExcess C hi hh dj edge hp unc
          change _≤C.q*slots (u,v,l) xH at v₁
          change _-C.A*r≤(2*C.q)*slots (u,v,l) xH at v₂
          cases on <;> simp only [indT,wing,cen,unc,ite_false,ite_true,Bool.false_eq_true] <;> grind only
  have full := monoT C (pay false); have keep := monoT C (pay true)
  simp only [Bool.false_eq_true,ite_true,ite_false,addT,scaleT] at full keep
  change C.A*ti C (fun τ => slots τ (O C))≤C.A*(3*r)*C.Q+C.A*(2*C.T)*C.w_c+
    C.A*(2*C.T)*C.δ+C.q*ti C (fun τ => slots τ xH) at full
  change C.A*ti C (fun τ => slots τ (O C))≤C.A*(3*r)*C.Q+C.A*centerEx C+
    C.A*r*C.δ+(2*C.q)*ti C (fun τ => slots τ xH) at keep
  rw [exterior_paid,qz] at full keep
  have pos := monoT C (f:=fun _ => 0) (g:=fun τ => slots τ (O C)) fun ⟨i,v,l⟩ hp => by
    obtain ⟨pi,pv,pl⟩ := C.wt_pos_price_pos hp
    have := (facts C pi).2.2.2.1; have := (facts C pv).2.2.2.1; have := (facts C pl).2.2.2.1
    dsimp only [slots]; grind only
  have zero : ti C (fun _ => 0)=0 := by unfold ti tripleIntegral; simp [Semiring.mul_zero,fsum_const]
  rw [zero,exterior_paid] at pos
  change ti C (fun τ => slots τ xH)≤C.eLam at charge
  have nc := OrderedRing.mul_le_mul_of_nonneg_left charge (Std.le_of_lt C.q_pos)
  have w := C.w_partition
  have l : C.A*(exterior C-2*C.T*C.wM)≤C.q*C.eLam := by rw [←w]; grind only
  have h : C.A*(exterior C-centerEx C-r*C.δ)≤2*C.q*C.eLam := by grind only
  have p := leOver C.A_pos l; have t := leOver C.A_pos h
  exact ⟨pos,by grind only,by change _≤centerEx C+r*C.δ+_; grind only⟩

private theorem surplus_paid : ti C (fun τ => slots τ (surplus C))≤Leaf4MiddleShortRemainder.momentS C := by
  have val (i) : C.p i*surplus C i=(C.d i-C.m)*posR (C.p i-C.A) := by
    by_cases b : C.isL i
    · have eq : C.d i=C.m := b
      dsimp only [surplus]; rw [eq]; grind only
    · dsimp only [surplus,O]; rw [ite_eq_right b]
      by_cases hp : 0<C.p i
      · have e : C.p i*G C i=posR (C.p i-C.A) := mulDiv' hp _
        rw [←Semiring.mul_assoc,e,CommSemiring.mul_comm]
      · have z := Std.le_antisymm (Std.not_lt.mp hp) (C.p_nonneg i)
        rw [z,Semiring.zero_mul,posR_of_nonpos (by have := C.A_pos; grind only),Semiring.mul_zero]
  have row := (av C).mono (f:=fun i => C.p i*surplus C i) (g:=fun i =>
    C.A*(C.D-C.d i)+(C.D-C.m)*posR (C.p i-C.A)-(C.D*C.p i-C.p i*C.d i)) (fun i => by
      rw [val]
      have gap := posR_sub_posR_neg (C.p i-C.A)
      have dn : 0≤C.D-C.d i := by have := C.hD_ge i; grind only
      have := OrderedRing.mul_nonneg dn (posR_nonneg (-(C.p i-C.A)))
      have := congrArg ((C.D-C.d i)*·) gap; grind only)
  rw [(av C).sub,(av C).add,(av C).scale,(av C).scale,(av C).sub,(av C).sub,(av C).scale] at row
  have dc : (av C).val (fun _ => C.D)=C.D := by
    rw [Moment.constVal,show (av C).mass=1 from KKTToSection.vertexMoment_mass C.μ C.hp C.one,
      Semiring.mul_one]
  rw [dc,show (av C).val C.p=3*C.s from C.mean_p_eq,
    show (av C).val (fun i => C.p i*C.d i)=C.β*C.s from C.mean_pd_eq] at row
  unfold ti; rw [←C.pi_integral]
  change mean C.μ (fun i => C.p i*surplus C i)≤C.A*(C.D-C.ρ)+(C.D-C.m)*C.E_phys-
    (C.D*(3*C.s)-C.β*C.s) at row
  unfold Leaf4MiddleShortRemainder.momentS; grind only

private theorem ordered_surplus {d e m D a b R₀ : R} (sum : d+e=D+m)
    (aa : 0≤a ∧ a≤R₀) (bb : 0≤b ∧ b≤R₀) :
    (D-m)*(a+b)-R₀*absR (d-e)≤2*(a*(d-m)+b*(e-m)) := by
  obtain ⟨an,ae⟩ := aa; obtain ⟨bn,be⟩ := bb
  have eq := congrArg ((a+b)*·) sum
  unfold absR; split
  · next le =>
    have := OrderedRing.mul_nonneg (show 0≤a-b+R₀ by grind only) le; grind only
  · next le =>
    have := OrderedRing.mul_nonneg (show 0≤b-a+R₀ by grind only) (show 0≤e-d by grind only); grind only

theorem excess_moment (hi : C.β<3*C.t) (qa : C.Q<C.α_phys) (qz : C.Q=0) :
    (C.D-C.m)*(exterior C-C.T*C.δ/C.q-2*C.q*C.eLam/C.A)/2-
      C.T*C.P_W/(2*C.q)≤Leaf4MiddleShortRemainder.momentS C := by
  let M := C.D-C.m
  let r := C.T/C.q
  have pay (τ : Triple n) (hp : 0<C.wt τ) :
    M*(C.indT C.isW_cen τ*slots τ (O C))+(-r)*(C.indT C.isW_cen τ*C.wWingDiff τ)≤
      2*slots τ (surplus C) := by
    rcases τ with ⟨i,j,l⟩
    obtain ⟨pi,pj,pl⟩ := C.wt_pos_price_pos hp
    have bounds {i} (p : 0<C.p i) : 0≤O C i ∧ O C i≤r := by
      refine ⟨(facts C p).2.2.2.1,?_⟩
      unfold O; split
      · exact nonnegDiv C.T_nonneg C.q_pos
      · exact (facts C p).2.1
    have nn {i} (p : 0<C.p i) := (facts C p).2.2.2.2.2
    have ni := nn pi; have nj := nn pj; have nl := nn pl
    by_cases cen : C.isW_cen (i,j,l)
    · have su := C.wt_pos_sum hp; dsimp only [slots] at su
      have t := C.Dtm_eq_β
      have zero {v} (b : C.isB v) := cheapO C (Leaf4MiddleShortRemainder.bridgeCheap C b)
      have w {x y : Fin n} (px : 0<C.p x) (py : 0<C.p y) (sm : C.d x+C.d y=C.D+C.m) :
          M*(O C x+O C y)-r*absR (C.d x-C.d y)≤2*(surplus C x+surplus C y) :=
        ordered_surplus sm (bounds px) (bounds py)
      simp only [indT,cen,ite_true,Semiring.one_mul,slots,wWingDiff]
      by_cases b : C.isB i
      · rw [ite_eq_left b,zero b]; have d := b.1; have e := w pj pl (by grind only); grind only
      · rw [ite_eq_right b]; by_cases b : C.isB j
        · rw [ite_eq_left b,zero b]; have d := b.1; have e := w pl pi (by grind only); grind only
        · rw [ite_eq_right b]
          have bl : C.isB l := (cen.2.resolve_left (by assumption)).resolve_left b
          rw [zero bl]; have d := bl.1; have e := w pi pj (by grind only); grind only
    · simp only [indT,cen,ite_false,slots,Semiring.zero_mul,Semiring.mul_zero]; grind only
  have budget := monoT C pay
  rw [addT,scaleT,scaleT,scaleT] at budget
  change M*centerEx C+(-r)*C.P_W≤2*ti C (fun τ => slots τ (surplus C)) at budget
  have s := surplus_paid C
  have cap := (exterior_bounds C hi qa qz).2.2
  have Mnn : 0≤M := by have := C.m_lt_t; have := C.t_lt_D; dsimp only [M]; grind only
  have m := OrderedRing.mul_le_mul_of_nonneg_left cap Mnn
  have qpos := C.q_pos
  have inv : (2*C.q)⁻¹=(1/2:R)*C.q⁻¹ := by
    apply Std.le_antisymm <;> apply Std.not_lt.mp <;> intro opp
    all_goals have prod := OrderedRing.mul_lt_mul_of_pos_right opp (show 0<2*C.q by grind only)
    all_goals rw [Field.inv_mul_cancel (a:=2*C.q) (by grind only : 2*C.q ≠ 0)] at prod
    all_goals have id := Field.inv_mul_cancel (a:=C.q) (Ne.symm (Std.ne_of_lt qpos)); grind only
  change M*(exterior C-C.T*C.δ/C.q-2*C.q*C.eLam/C.A)/2-C.T*C.P_W/(2*C.q)≤_
  dsimp only [r] at budget; simp only [Field.div_eq_mul_inv,inv] at budget m ⊢
  grind only
private def order (τ : Triple n) : Triple n :=
  let (i,j,k) := τ
  if C.p j≤C.p i ∧ C.p k≤C.p i then (i,j,k)
  else if C.p k≤C.p j then (j,k,i) else (k,i,j)

private theorem orderSlots (τ : Triple n) (f : Fin n → R) :
    slots (order C τ) f=slots τ f := by
  rcases τ with ⟨i,j,k⟩; dsimp only [order]; split <;> first | rfl | (split <;> dsimp only [slots] <;> grind only)

private theorem orderFacts {τ : Triple n} (hp : 0<C.wt τ) :
    let z := order C τ
    0<C.p z.1 ∧ 0<C.p z.2.1 ∧ 0<C.p z.2.2 ∧ C.p z.2.1≤C.p z.1 ∧ C.p z.2.2≤C.p z.1 ∧
      C.p z.1+C.p z.2.1≤1 ∧ C.p z.1+C.p z.2.2≤1 := by
  rcases τ with ⟨i,j,k⟩
  obtain ⟨pi,pj,pk⟩ := C.wt_pos_price_pos hp
  obtain ⟨ij,jk,ki⟩ := C.wt_pos_occ hp
  have a : C.p i+C.p j≤1 := C.face.signs.occupied _ _ ij
  have b : C.p j+C.p k≤1 := C.face.signs.occupied _ _ jk
  have c : C.p k+C.p i≤1 := C.face.signs.occupied _ _ ki
  dsimp only [order]; split <;> first | (dsimp only; grind only) | (split <;> dsimp only <;> grind only)

private def access (v : Fin n) := ti C (fun τ => C.indT C.isW_unc τ*C.W v (order C τ).1)
private def anchor (v : Fin n) := C.isH v ∨ C.isB v

private theorem pointAccess {τ : Triple n} {h j v : Fin n} (hi : C.β<3*C.t) (hh : C.isH h)
    (dj : C.d j=C.t) (edge : 0<C.W h j) (wt : 0<C.wt τ) (unc : C.isW_unc τ) :
    ((v=h ∨ v=j) → C.T*C.W v (order C τ).1≤slots τ (holes C h j)) ∧
    (C.isL v → C.T*C.W v (order C τ).1≤C.A*slots τ (holes C h j)) := by
  let z := order C τ
  let x := z.1; let y := z.2.1; let w := z.2.2
  let xi (i : Fin n) := 1-C.W h i-C.W j i
  have bounds := C.isW_bounds wt unc.1
  have nb : C.m<C.d x ∧ C.m<C.d y ∧ C.m<C.d w := by
    rcases τ with ⟨a,b,c⟩
    dsimp only at bounds
    dsimp only [x,y,w,z,order]; split
    · exact ⟨bounds.1,bounds.2.2.1,bounds.2.2.2.2.1⟩
    · split
      · exact ⟨bounds.2.2.1,bounds.2.2.2.2.1,bounds.1⟩
      · exact ⟨bounds.2.2.2.2.1,bounds.1,bounds.2.2.1⟩
  have nn {i} (b : C.m<C.d i) : 0≤xi i := by
    have := C.HB_probe_non_bottom_le_one hh dj edge b; dsimp only [xi]; grind only
  have nx := nn nb.1; have ny := nn nb.2.1; have nw := nn nb.2.2
  have sum := C.uncentered_probe_xi_ge_one hi hh dj edge wt unc
  change 1≤slots τ xi at sum; rw [←orderSlots C τ] at sum
  change 1≤xi x+xi y+xi w at sum
  obtain ⟨px,py,pw,yx,wx,xy,xw⟩ := orderFacts C wt
  change C.p y≤C.p x at yx; change C.p w≤C.p x at wx
  change C.p x+C.p y≤1 at xy; change C.p x+C.p w≤1 at xw
  have eq (i) : holes C h j i=g C i*xi i := by dsimp only [holes,g,xi]; simp only [Field.div_eq_mul_inv]; grind only
  rw [←orderSlots C τ]; change ((v=h ∨ v=j) → C.T*C.W v x≤holes C h j x+holes C h j y+holes C h j w) ∧ _
  simp only [slots,eq]
  change ((v=h ∨ v=j) → C.T*C.W v x≤g C x*xi x+g C y*xi y+g C w*xi w) ∧
    (C.isL v → C.T*C.W v x≤C.A*(g C x*xi x+g C y*xi y+g C w*xi w))
  have cheap {i} (p : 0<C.p i) (lo : C.p i≤1/2) : C.T≤g C i := by
    apply leOver p
    have := OrderedRing.mul_le_mul_of_nonneg_left lo (Std.le_of_lt C.q_pos)
    change C.p i*(2*C.q-1)≤C.q-C.p i; grind only
  have small {i} (p : 0<C.p i) (lo : C.p i≤C.A) : C.T≤C.A*g C i := by
    have eq : C.p i*g C i=C.q-C.p i := mulDiv' p _
    have := OrderedRing.mul_le_mul_of_nonneg_right lo (facts C p).2.2.1
    have t : C.T=C.q-C.A := by dsimp only [T,A]; grind only
    grind only
  have nnx := OrderedRing.mul_nonneg (facts C px).2.2.1 nx
  have nny := OrderedRing.mul_nonneg (facts C py).2.2.1 ny
  have nnw := OrderedRing.mul_nonneg (facts C pw).2.2.1 nw
  have visits := OrderedRing.mul_le_mul_of_nonneg_left (C.W_le_one v x) C.T_nonneg
  have tot := OrderedRing.mul_le_mul_of_nonneg_left sum C.T_nonneg
  constructor
  · intro side
    by_cases low : C.p x≤1/2
    · have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (cheap px low) nx
      have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (cheap py (Std.le_trans yx low)) ny
      have h₃ := OrderedRing.mul_le_mul_of_nonneg_right (cheap pw (Std.le_trans wx low)) nw
      grind only
    · have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (cheap py (by grind only)) ny
      have h₃ := OrderedRing.mul_le_mul_of_nonneg_right (cheap pw (by grind only)) nw
      have f : C.W v x≤xi y+xi w := by
        have := C.W_nonneg h x; have := C.W_nonneg j x; dsimp only [xi] at sum ⊢
        rcases side with rfl|rfl <;> grind only
      have := OrderedRing.mul_le_mul_of_nonneg_left f C.T_nonneg
      grind only
  · intro bv
    by_cases vis : 0<C.W v x
    · have sign := C.face.signs.occupied _ _ vis
      change C.p v+C.p x≤1 at sign
      rw [show C.p v=C.q from C.hL_sat v bv] at sign
      have xa : C.p x≤C.A := by change C.p x≤1-C.q; grind only
      have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (small px xa) nx
      have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (small py (Std.le_trans yx xa)) ny
      have h₃ := OrderedRing.mul_le_mul_of_nonneg_right (small pw (Std.le_trans wx xa)) nw
      grind only
    · have z : C.W v x=0 := Std.le_antisymm (Std.not_lt.mp vis) (C.W_nonneg _ _)
      rw [z,Semiring.mul_zero]
      exact OrderedRing.mul_nonneg (Std.le_of_lt C.A_pos) (by grind only)

private theorem access_budget (hi : C.β<3*C.t) (qa : C.Q<C.α_phys) (v : Fin n) :
    (anchor C v → C.T*access C v≤C.eLam) ∧ (C.isL v → C.T*access C v≤C.A*C.eLam) := by
  have bound {h j} (hh : C.isH h) (dj : C.d j=C.t) (edge : 0<C.W h j) (k : R) (kn : 0≤k)
      (row : ∀ τ, 0<C.wt τ → C.isW_unc τ → C.T*C.W v (order C τ).1≤k*slots τ (holes C h j)) :
      C.T*access C v≤k*C.eLam := by
    have p := monoT C (f:=fun τ => C.T*(C.indT C.isW_unc τ*C.W v (order C τ).1))
      (g:=fun τ => k*slots τ (holes C h j)) (fun τ wt => by
        by_cases u : C.isW_unc τ
        · rw [show C.indT C.isW_unc τ=1 from ite_eq_left u,Semiring.one_mul]; exact row τ wt u
        · rw [show C.indT C.isW_unc τ=0 from ite_eq_right u,Semiring.zero_mul,Semiring.mul_zero]
          obtain ⟨i,j',l⟩ := τ; obtain ⟨p₁,p₂,p₃⟩ := C.wt_pos_price_pos wt
          have nn {a} (p : 0<C.p a) : 0≤holes C h j a := nonnegDiv (C.HB_probe_term_nonneg hh dj edge a) p
          have := nn p₁; have := nn p₂; have := nn p₃
          exact OrderedRing.mul_nonneg kn (by dsimp only [slots]; grind only))
    rw [scaleT,scaleT] at p
    exact Std.le_trans p (OrderedRing.mul_le_mul_of_nonneg_left (hole_paid C hh dj edge) kn)
  constructor
  · intro av
    obtain ⟨h,j,hh,dj,edge,side⟩ : ∃ h j, C.isH h ∧ C.d j=C.t ∧ 0<C.W h j ∧ (v=h ∨ v=j) := by
      rcases av with hv|hv
      · obtain ⟨j,dj,edge⟩ := C.top_has_HB_partner_of_Q_lt_alpha qa hv
        exact ⟨v,j,hv,dj,edge,.inl rfl⟩
      · obtain ⟨h,hh,edge⟩ := hv.2; exact ⟨h,v,hh,hv.1,edge,.inr rfl⟩
    simpa only [Semiring.one_mul] using bound hh dj edge 1 (by grind only) (fun τ hp unc => by
      rw [Semiring.one_mul]; exact (pointAccess C hi hh dj edge hp unc).1 side)
  · intro bv; obtain ⟨h,j,edge,hh,dj⟩ := C.exists_HB_pair
    exact bound hh dj edge C.A (Std.le_of_lt C.A_pos) fun τ hp unc => (pointAccess C hi hh dj edge hp unc).2 bv
private theorem cross (f : Fin n → Triple n → R) :
    ti C (fun τ => (av C).val (fun i => f i τ))=(av C).val (fun i => ti C (f i)) := by
  have swap (g : Fin n → Triple n → R) :
      ti C (fun τ => fsum fun i => g i τ)=fsum fun i => ti C (g i) := by
    unfold ti tripleIntegral
    rw [fsum_congr (g:=fun i => fsum fun a => fsum fun j => fsum fun k => C.wt (i,j,k)*g a (i,j,k)) (fun i => by
      rw [fsum_congr (g:=fun j => fsum fun a => fsum fun k => C.wt (i,j,k)*g a (i,j,k)) (fun j => by
        rw [fsum_congr (g:=fun k => fsum fun a => C.wt (i,j,k)*g a (i,j,k)) (fun k => (fsum_scale ..).symm),
          fsum_swap]),fsum_swap]),fsum_swap]
  change ti C (fun τ => fsum fun i => C.μ i*f i τ)=fsum fun i => C.μ i*ti C (f i)
  rw [swap]; exact fsum_congr fun _ => scaleT .. 

def Buy (R₀ total D₀ l : R) :=
  C.δ≤C.eLam/C.T ∨ C.δ*(R₀+D₀+l-total)≤(R₀+C.A*l)*C.eLam/C.T

private theorem purchase (hi : C.β<3*C.t) (qa : C.Q<C.α_phys) (tp : 0<C.T)
    (f : Fin n → R) (fn : ∀ i, 0≤f i) (R₀ D₀ : R)
    (floor : R₀≤(av C).val (fun i => f i*C.indV (anchor C) i))
    (row : ∀ x, D₀≤(av C).val (fun i => f i*C.W i x)) :
    Buy C R₀ ((av C).val f) D₀ ((av C).val (fun i => f i*C.indV C.isL i)) := by
  let a i := f i*C.indV (anchor C) i
  let l i := f i*C.indV C.isL i
  let A₀ := (av C).val a
  let L₀ := (av C).val l
  let N := (av C).val f
  let cond := C.indT C.isW_unc
  let sel (τ : Triple n) := (order C τ).1
  have dis {i} (v : anchor C i) : ¬C.isL i := by
    rcases v with v|v
    · have h : C.d i=C.D := v; have := C.m_lt_t; have := C.t_lt_D; change ¬C.d i=C.m; grind only
    · have h := v.1; have := C.m_lt_t; change ¬C.d i=C.m; grind only
  have comp (i) : a i+l i≤f i := by
    have := fn i; by_cases h : anchor C i
    · simp [a,l,indV,h,dis h]; grind only
    · dsimp only [a,l,indV]; rw [ite_eq_right h]; split <;> grind only
  have low (x) : A₀+D₀+L₀-N≤(av C).val (fun i => (a i+l i)*C.W i x) := by
    have e := (av C).mono (f:=fun i => (a i+l i)-(a i+l i)*C.W i x)
      (g:=fun i => f i-f i*C.W i x) (fun i => by
        have := OrderedRing.mul_le_mul_of_nonneg_right (comp i) (show 0≤1-C.W i x by have := C.W_le_one i x; grind only)
        grind only)
    rw [(av C).sub,(av C).sub,(av C).add] at e
    have := row x; dsimp only [A₀,L₀,N]; grind only
  have below := monoT C (f:=fun τ => (A₀+D₀+L₀-N)*cond τ)
    (g:=fun τ => (av C).val (fun i => (a i+l i)*(cond τ*C.W i (sel τ)))) (fun τ _ => by
      rw [show (fun i => (a i+l i)*(cond τ*C.W i (sel τ)))=
        (fun i => cond τ*((a i+l i)*C.W i (sel τ))) from funext fun _ => by grind only,(av C).scale]
      have := OrderedRing.mul_le_mul_of_nonneg_left (low (sel τ)) (show 0≤cond τ by dsimp only [cond,indT]; split <;> grind only)
      grind only)
  rw [scaleT,cross] at below
  simp only [scaleT] at below
  change (A₀+D₀+L₀-N)*C.δ≤(av C).val (fun i => (a i+l i)*access C i) at below
  have above := (av C).mono (f:=fun i => C.T*((a i+l i)*access C i))
    (g:=fun i => C.eLam*(a i+C.A*l i)) (fun i => by
      have cap := access_budget C hi qa i
      have pay := fn i
      by_cases h : anchor C i
      · have := OrderedRing.mul_le_mul_of_nonneg_left (cap.1 h) pay
        simp only [a,l,indV,h,dis h,ite_true,ite_false]; grind only
      · by_cases bot : C.isL i
        · have := OrderedRing.mul_le_mul_of_nonneg_left (cap.2 bot) pay
          simp only [a,l,indV,h,bot,ite_true,ite_false]; grind only
        · simp only [a,l,indV,h,bot,ite_false]; grind only)
  rw [(av C).scale,(av C).scale,(av C).add,(av C).scale] at above
  have pay := Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left below C.T_nonneg) above
  change _≤C.eLam*(A₀+C.A*L₀) at pay
  by_cases small : C.δ≤C.eLam/C.T
  · exact .inl small
  · refine .inr (leOver tp ?_)
    have slope : 0≤C.T*C.δ-C.eLam := by
      apply Std.not_lt.mp; intro opp
      exact small (leOver tp (by grind only))
    have delta := OrderedRing.mul_nonneg slope (show 0≤A₀-R₀ by change R₀≤A₀ at floor; grind only)
    change C.T*(C.δ*(R₀+D₀+L₀-N))≤(R₀+C.A*L₀)*C.eLam
    grind only

private theorem anchor_paid :
    2*C.b+C.w_c≤(av C).val (fun i => C.p i*C.indV (anchor C) i) := by
  let χ := C.indV (anchor C)
  have hit {i} (h : anchor C i) : χ i=1 := ite_eq_left h
  have nn (i) : 0≤χ i := by dsimp only [χ,indV]; split <;> grind only
  have pay (τ) (hp : 0<C.wt τ) : 2*C.indT C.isU τ+C.indT C.isW_cen τ≤slots τ χ := by
    rcases τ with ⟨i,j,k⟩; have ni := nn i; have nj := nn j; have nk := nn k
    by_cases mix : C.isU (i,j,k)
    · have nc : ¬C.isW_cen (i,j,k) := fun h => h.1.1 mix
      simp only [indT,mix,nc,ite_true,ite_false,slots]
      rcases C.isU_slots hp mix with ⟨_,⟨t,b⟩|⟨b,t⟩⟩|⟨_,⟨t,b⟩|⟨b,t⟩⟩|⟨_,⟨t,b⟩|⟨b,t⟩⟩
      all_goals rw [hit (.inl t),hit (.inr b)]; grind only
    · by_cases cen : C.isW_cen (i,j,k)
      · simp only [indT,mix,cen,ite_true,ite_false,slots]
        rcases cen.2 with b|b|b
        all_goals rw [hit (.inr b)]; grind only
      · simp only [indT,mix,cen,ite_false,slots]; grind only
  have e := monoT C pay
  rw [addT,scaleT] at e
  exact Std.le_trans e (Std.le_of_eq (C.pi_integral χ).symm)

/-- Anchor purchases in paid, ordinary and unpaid vertex mass. All three
    count visits to the same largest-price slot of an uncentered triangle. -/
theorem three_purchases (hi : C.β<3*C.t) (qa : C.Q<C.α_phys) (tp : 0<C.T) :
    let U := 2*C.b+C.w_c
    Buy C U (3*C.s) (C.m-C.c) C.b ∧ Buy C (U/C.A) 1 C.m (C.b/C.q) ∧
      Buy C (C.q*U/C.A) (1-3*C.s) C.c (C.A*C.b/C.q) := by
  let U := 2*C.b+C.w_c
  let χ := C.indV (anchor C); let low := C.indV C.isL
  have cnt := anchor_paid C
  have ord (x) : (av C).val (fun i => 1*C.W i x)=C.d x := by
    simp only [Semiring.one_mul]; exact congrArg (mean C.μ) (funext fun i => C.feas.1 i x)
  have paid (x) : (av C).val (fun i => C.p i*C.W i x)=C.d x-C.c := by
    rw [←C.paid_row]; exact congrArg (mean C.μ) (funext fun i => by rw [C.feas.1 i x,CommSemiring.mul_comm])
  have unpaid (x) : (av C).val (fun i => (1-C.p i)*C.W i x)=C.c := by
    rw [show (fun i => (1-C.p i)*C.W i x)=(fun i => 1*C.W i x-C.p i*C.W i x) from funext fun _ => by grind only,
      (av C).sub,ord,paid]; grind only
  have o : (av C).val (fun _ => 1)=1 := by
    change fsum (fun i => C.μ i*1)=1; simpa only [Semiring.mul_one] using C.one
  have total : (av C).val (fun i => 1-C.p i)=1-3*C.s := by rw [(av C).sub,o]; exact congrArg _ C.mean_p_eq
  have qlow : C.q*(av C).val low=C.b := by
    rw [←(av C).scale,←C.pi_L_eq]; apply congrArg (mean C.μ); funext i
    by_cases b : C.isL i
    · rw [show C.p i=C.q from C.hL_sat i b]
    · simp only [low,indV,b,ite_false,Semiring.mul_zero]
  have dl : (av C).val low=C.b/C.q := by
    rw [←qlow,Field.div_eq_mul_inv]; have := Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt C.q_pos)); grind only
  have cheap := (av C).mono (f:=fun i => C.p i*χ i) (g:=fun i => C.A*χ i) (fun i => by
    by_cases h : anchor C i
    · have pay : C.p i≤C.A := h.elim (C.top_price_le_A_of_Q_lt_alpha qa) (Leaf4MiddleShortRemainder.bridgeCheap C)
      simp only [χ,indV,h,ite_true,Semiring.mul_one]; exact pay
    · simp only [χ,indV,h,ite_false,Semiring.mul_zero]; exact Std.le_refl _)
  rw [(av C).scale] at cheap
  have floor : U/C.A≤(av C).val χ := by
    apply Std.not_lt.mp; intro tr
    have := OrderedRing.mul_lt_mul_of_pos_left tr C.A_pos
    rw [mulDiv' C.A_pos] at this
    change U≤(av C).val (fun i => C.p i*χ i) at cnt; grind only
  have ufloor : C.q*U/C.A≤(av C).val (fun i => (1-C.p i)*χ i) := by
    rw [show (fun i => (1-C.p i)*χ i)=(fun i => χ i-C.p i*χ i) from funext fun _ => by grind only,(av C).sub]
    have qlo := OrderedRing.mul_le_mul_of_nonneg_left floor (Std.le_of_lt C.q_pos)
    have id : C.A+C.q=1 := by dsimp only [A]; grind only
    have sc := congrArg (fun z : R => z*(av C).val χ) id
    simp only [Field.div_eq_mul_inv] at qlo ⊢; grind only
  have ulow : (av C).val (fun i => (1-C.p i)*low i)=C.A*C.b/C.q := by
    rw [show (fun i => (1-C.p i)*low i)=(fun i => C.A*low i) from funext fun i => by
      by_cases b : C.isL i
      · rw [show C.p i=C.q from C.hL_sat i b]; rfl
      · simp only [low,indV,b,ite_false,Semiring.mul_zero],(av C).scale,dl]
    simp only [Field.div_eq_mul_inv]; grind only
  have p := purchase C hi qa tp C.p C.p_nonneg U (C.m-C.c) cnt (fun x => by rw [paid]; have := C.hm_le x; grind only)
  have a := purchase C hi qa tp (fun _ => 1) (fun _ => by grind only) (U/C.A) C.m
    (by simpa only [Semiring.one_mul] using floor) (fun x => by rw [ord]; exact C.hm_le x)
  have u := purchase C hi qa tp (fun i => 1-C.p i) (fun i => by have := C.hp_le i; have := C.hq_bounds.2; grind only)
    (C.q*U/C.A) C.c ufloor (fun x => Std.le_of_eq (unpaid x).symm)
  change Buy C U ((av C).val C.p) (C.m-C.c) ((av C).val (fun i => C.p i*C.indV C.isL i)) at p
  rw [show (av C).val C.p=3*C.s from C.mean_p_eq,show (av C).val (fun i => C.p i*C.indV C.isL i)=C.b from C.pi_L_eq] at p
  simp only [Semiring.one_mul] at a
  rw [o,dl] at a; rw [total,ulow] at u
  exact ⟨p,a,u⟩
end WingPrice
section Combined
variable (F : HalfSupportFace) (ctx : MasterContext F.profile realY0)
  (leaf : Leaf3 F.profile) (zero : F.profile.r=0) (sat : BottomPrice F)
local notation "C" => physical F ctx leaf zero sat
local notation "p" => MarkedToLP.state F.profile

theorem physical_exterior : WingPrice.exterior C=(p).E ∧
    Leaf4MiddleShortRemainder.momentS C=(p).A*(p).x+(p).M*(3*(p).s-(p).A+(p).Γ)-(3*(p).x+(p).d)*(p).s := by
  let c := C; let x := p
  have zeroBlk : c.blk=0 := by
    have cell (i) : blockedLow c.W c.A_mask c.p c.botAnchor i=0 := by
      unfold blockedLow; split
      · rfl
      · next no =>
        apply posR_of_nonpos
        have h := (extCore F ctx leaf zero sat).botBlockedCheap i no
        change 1≤c.p c.botAnchor+c.p i at h
        change 1-c.p c.botAnchor-c.p i≤0; grind only
    change mean c.μ (blockedLow c.W c.A_mask c.p c.botAnchor)=0
    rw [funext cell]; change fsum (fun i => c.μ i*0)=_
    simp only [Semiring.mul_zero,fsum_const]
  obtain ⟨D,t,m,cc,_⟩ := levels F ctx leaf zero sat
  have q : c.q=x.q := rfl; have T : c.T=x.T := rfl
  have A : c.A=x.A := rfl; have s : c.s=x.s := rfl
  have b : c.b=x.b := (physical_masses F ctx leaf zero sat).2.1
  have ex : c.E_phys=3*x.s-x.A+x.Γ := by
    rw [c.E_phys_eq,c.Γ_phys_eq,zeroBlk,cc,m,q,A,s]; dsimp only [State.Γ]; grind only
  have ee : WingPrice.exterior c=x.E := by
    change c.E_phys-(c.T/c.q)*c.b=(3*x.s-x.A+x.Γ)-x.T*(x.b/x.q)
    rw [ex,T,q,b]; simp only [Field.div_eq_mul_inv]; grind only
  refine ⟨ee,?_⟩
  have half : c.ρ=1/2 := F.hdens
  have d : 3/2-c.β=x.d := rfl
  have xx : c.D-1/2=x.x := rfl
  have mm : c.D-c.m=x.M := by rw [D,m]; rfl
  dsimp only [Leaf4MiddleShortRemainder.momentS]
  change c.A*(c.D-c.ρ)+(c.D-c.m)*c.E_phys-3*c.s*(c.D-c.ρ)-(3*c.ρ-c.β)*c.s=_
  rw [half,xx,mm,ex,A,s]; grind only

/-- The scalar cap and all three spread bills use one uncentered mass and
    the degree spread of the same centered pairs. -/
theorem physical_spread_bills (high : F.profile.β/3<F.profile.t) (price : 16/25<F.profile.star.q) :
    SpreadBills p (C).δ (C).P_W ∧ (C).P_W≤spreadCap p (C).δ ∧
    0≤(p).E ∧ (p).E≤2*(p).T*(p).w+(p).q*unseen p/(p).A := by
  let c := C; let x := p
  obtain ⟨hi,qa,_⟩ := physical_guards F ctx leaf zero sat high price
  obtain ⟨D,t,m,_,_,_,K,V,_⟩ := levels F ctx leaf zero sat
  obtain ⟨qz,b,w,center⟩ := physical_masses F ctx leaf zero sat
  obtain ⟨ex,moment⟩ := physical_exterior F ctx leaf zero sat
  have T : c.T=x.T := rfl; have q : c.q=x.q := rfl; have A : c.A=x.A := rfl
  have k : c.D-c.t=x.k := by rw [D,t]; rfl
  have M : c.D-c.m=x.M := by rw [D,m]; rfl
  have wc : c.w_c=x.w-c.δ := by have v := c.w_partition; change c.wM=x.w at w; grind only
  have one := scalarWingRows F ctx leaf zero sat high price
  have two := WingPrice.excess_moment c hi qa qz
  have three := WingPrice.joint c
  obtain ⟨pos,upper,_⟩ := WingPrice.exterior_bounds c hi qa qz
  rw [M,ex,T,q,A,K,moment] at two
  rw [k,M,center,wc,ex,T,q,A,V] at three
  rw [ex] at pos; rw [ex,T,w,q,K,A] at upper
  refine ⟨⟨one.deficit,two,?_⟩,one.cap,pos,upper⟩
  change x.k*(x.s-c.δ)*x.T+x.T*(x.M*(x.w-c.δ))-x.q*x.M*x.E/2-x.T*c.P_W/2≤x.A*x.V₀
  grind only

end Combined
open StepKKTToNonLeaf4Bills

section Box
variable (F : HalfSupportFace) (ctx : MasterContext F.profile realY0)
  (leaf : Leaf3 F.profile) (zero : F.profile.r=0) (sat : BottomPrice F)
local notation "C" => physical F ctx leaf zero sat
local notation "p" => MarkedToLP.state F.profile

private theorem overLe {u v t : R} (ht : 0<t) (h : u≤v*t) : u/t≤v := by
  apply Std.not_lt.mp; intro opp
  have lt := OrderedRing.mul_lt_mul_of_pos_right opp ht
  rw [Field.div_mul_cancel (Ne.symm (Std.ne_of_lt ht))] at lt; grind only

theorem physical_wing_other (high : F.profile.β/3<F.profile.t) (price : 16/25<F.profile.star.q) :
    WingOther p (C).δ := by
  let c := C; let x := p
  let h := extCore F ctx leaf zero sat
  obtain ⟨box,kn,α,_,v,_,pay,spoke⟩ := highBills F ctx leaf zero sat high
  have al : x.α≤x.b := by change x.α≤x.b+F.profile.r at α; rw [zero,AddCommMonoid.add_zero] at α; exact α
  change (x.e+(x.b+F.profile.r)-x.α)*x.w ≤ (x.b+F.profile.r)*(x.m-x.c-x.e-(x.b+F.profile.r)) at spoke
  rw [zero,AddCommMonoid.add_zero] at spoke
  have jq : 0≤jWing x := by dsimp only [jWing,gWing]; grind only
  have kp : 0≤unseen x := by change 2*x.d*x.s≤x.A*x.g at kn; unfold unseen; grind only
  have qlo : 16/25<x.q := price
  have qhi : x.q≤87/100 := by have lim := (box 2).2.2; change x.q*100≤87 at lim; grind only
  have dh : 9/250≤x.d ∧ x.d≤11/200 := by
    change 9/250≤3/2-F.β ∧ 3/2-F.β≤11/200
    have lo : 263/182<F.β := ctx.above; have hi := F.beta_le_masterHi; grind only
  have sp : 0<x.s := F.hs_pos
  have su : 6*x.s≤1 := by have z : x.s≤1/6 := F.hs_le; grind only
  obtain ⟨qz,b,w,center⟩ := physical_masses F ctx leaf zero sat
  have part : x.s=x.b+x.w := by
    have h := c.mass_partition; change c.b+c.Q+c.wM=x.s at h; rw [b,qz,w] at h; grind only
  have wn : 0≤x.w := w ▸ c.wM_nonneg
  have t : F.profile.t=F.β-F.profile.m-F.profile.D := rfl
  have g : x.g=F.β-F.profile.m-1 := by change F.profile.D+F.profile.t-1=_; grind only
  have xd : x.x=F.profile.D-1/2 := rfl
  have cost : F.profile.c=1/2-F.β*x.s := rfl
  have d : x.d=3/2-F.β := rfl
  have xp : 0≤x.x := by
    have h : 1/2<F.profile.D := (minDeg_lt_half_lt_maxDeg h.toStepKKTCore).2; grind only
  have gp : 0≤x.g := by
    have h : 1<F.β-F.profile.m := one_lt_D_add_t_of_half h F.hdens; grind only
  have charge := botPaid_add_e_le_m_sub_c h F.hdens leaf.1.1
  rw [botPaid_eq_u_add_r h.toStepKKTCore leaf.1.1] at charge
  change (x.b+F.profile.r)+(F.β-F.profile.m-1-2*x.d*x.s)≤F.profile.m-F.profile.c at charge
  rw [zero,AddCommMonoid.add_zero] at charge
  have pa : F.profile.D-F.profile.c-x.s≤x.b := by
    have e := (StepKKTToMasterSelectedBridge.faceKKT_topCount_bound F.hm F.hp F.one F.feas
      F.face F.hs_pos (Std.le_of_eq F.hdens.symm) h.hβ leaf.1.2).1
    have z : massQ F.hm F.μ F.W F.w=0 := leaf.2
    rw [h.equalRowCost,F.hdens,z] at e
    change F.profile.D-(1/2-F.β*x.s)≤x.s+x.b+0 at e; grind only
  have cap : x.x+x.d+2*x.g≤(1+2*x.d)*x.s := by grind only
  have ag : 2*x.d*x.s≤(1-x.q)*x.g := kn
  have hg := OrderedRing.mul_le_mul_of_nonneg_right (show 1-x.q≤1 by grind only) gp
  have ds := OrderedRing.mul_le_mul_of_nonneg_left su (show 0≤x.d by grind only)
  have dl := OrderedRing.mul_le_mul_of_nonneg_right dh.1 (Std.le_of_lt sp)
  have halfg : x.g≤x.s/2 := by grind only
  have kg := OrderedRing.mul_le_mul_of_nonneg_right (show 1-x.q≤9/25 by grind only) gp
  have small : unseen x≤(13/100)*x.s := by dsimp only [unseen,State.A]; grind only
  have sep : 0≤x.k := by
    have h := leaf.1.2
    dsimp only [State.k,State.D,State.t,MarkedToLP.state,x]; grind only
  have large := maxDeg_sub_c_le_two_s h; rw [F.hdens] at large
  change F.profile.D-(1/2-F.β*x.s)≤2*x.s at large
  have du := OrderedRing.mul_le_mul_of_nonneg_right dh.2 (Std.le_of_lt sp)
  have kcap : x.k≤111/100*x.s := by dsimp only [State.k,State.D,State.t]; grind only
  have kh : x.k≤x.g+2*x.d/3 := by
    dsimp only [State.k,State.D,State.t,MarkedToLP.state,x]
    have eq : F.profile.β=F.β := rfl; grind only
  have inv : x.s*(x.x/x.s)=x.x := WingPrice.mulDiv' sp _
  have vv : 0≤x.V := v
  have vform : (3*x.x-x.k*(x.β+x.A*(x.x/x.s)))*x.s≤x.q*x.g/2-x.d*x.s := by
    dsimp only [State.V,State.V₀,State.N,State.Z,State.c,State.β,State.A,State.D,State.k,State.t] at vv ⊢
    have sc := congrArg (fun z : R => (2*x.x-x.g)*(1-x.q)*z) inv
    change (2*x.x-x.g)*(1-x.q)*(x.s*(x.x/x.s))=(2*x.x-x.g)*(1-x.q)*x.x at sc
    grind only
  have base := scalarWingRows F ctx leaf zero sat high price
  obtain ⟨_,_,en,eu⟩ := physical_spread_bills F ctx leaf zero sat high price
  obtain ⟨hi,qa,tp,_⟩ := physical_guards F ctx leaf zero sat high price
  obtain ⟨_,_,m,cc,_,_,K,_⟩ := levels F ctx leaf zero sat
  have u : 2*c.b+c.w_c=x.s+x.b-c.δ := by change c.b+c.w_c=x.s-c.δ at center; change c.b=x.b at b; grind only
  have s : c.s=x.s := rfl; have T : c.T=x.T := rfl; have q : c.q=x.q := rfl
  have A : c.A=x.A := rfl
  obtain ⟨p₂,p₃,p₄⟩ := WingPrice.three_purchases c hi qa tp
  dsimp only [WingPrice.Buy] at p₂ p₃ p₄
  rw [u,s,m,cc,b,K,T,A] at p₂
  rw [u,A,m,b,q,K,T] at p₃
  rw [u,A,cc,b,q,s,K,T] at p₄
  have j := base.purchase
  change (3*x.x+x.d)*x.s≤x.A*x.x+x.M*(3*x.s-x.A+x.Γ) at pay
  refine ⟨⟨Std.le_of_lt qlo,by grind only⟩,⟨leOver sp (by grind only),overLe sp (by grind only)⟩,dh,
    ⟨leOver sp (by grind only),overLe sp small⟩,⟨leOver sp (by grind only),overLe sp kcap⟩,
    sp,su,part,al,wn,kh,v,by grind only,en,eu,vform,base.mass,jq,base.cash,.inr ?_,p₂,p₃,p₄⟩
  simpa only [Semiring.mul_zero,AddCommMonoid.add_zero] using j

include ctx leaf zero sat in
/-- This high-price Leaf 3 cannot occur with constant bottom price. -/
theorem no_physical_wings (high : F.profile.β/3<F.profile.t) (price : 16/25<F.profile.star.q) : False := by
  have other := physical_wing_other F ctx leaf zero sat high price
  obtain ⟨spread,cap,_⟩ := physical_spread_bills F ctx leaf zero sat high price
  exact NonStripWingCoverAndDispatch.wingBoxEmpty_real1033 p (C).δ other
    (spreadAtBudget (C).q_pos (C).T_nonneg cap spread)
end Box

theorem wings_of_bottomPrice (F : HalfSupportFace) (sat : BottomPrice F) :
    MasterContext F.profile realY0 → Leaf3 F.profile → F.profile.r=0 → F.profile.β/3<F.profile.t →
    16/25<F.profile.star.q → IndependentBridges F.profile →
    ∃ δ B, let p := MarkedToLP.state F.profile
      0≤δ ∧ WingOther p δ ∧ WingMeasures F.profile δ B ∧ SpreadBills p δ B :=
  fun ctx leaf zero high price _ => (no_physical_wings F ctx leaf zero sat high price).elim

/-- On an unselected face the only remaining case contains a minimum row
    with a different price and no fractional entry. -/
theorem unequal_binary_bottom (F : HalfSupportFace) (ctx : MasterContext F.profile realY0)
    (leaf : Leaf3 F.profile) (zero : F.profile.r=0) (high : F.profile.β/3<F.profile.t)
    (price : 16/25<F.profile.star.q) :
    ∃ i : Fin F.m, F.profile.degree i=F.profile.m ∧ F.profile.star.p i≠F.profile.star.q ∧
      ∀ j, F.W i j=0 ∨ F.W i j=1 := by
  have witness : ∃ i : Fin F.m, F.profile.degree i=F.profile.m ∧ F.profile.star.p i≠F.profile.star.q := by
    apply Classical.byContradiction; intro no
    exact no_physical_wings F ctx leaf zero (fun i bot => Classical.byContradiction fun ne => no ⟨i,bot,ne⟩) high price
  obtain ⟨i,bot,ne⟩ := witness
  refine ⟨i,bot,ne,fun j => ?_⟩
  by_cases lo : 0<F.W i j
  · right
    refine Std.le_antisymm (F.feas.2.1 i j).2 (Std.not_lt.mp (fun hi => ne ?_))
    exact HalfSupportToMarkedInputsBridge.bottom_price_of_fractional F.hm F.hp F.feas.2.1 F.face ctx F.hrows bot lo hi
  · exact .inl (Std.le_antisymm (Std.not_lt.mp lo) (F.feas.2.1 i j).1)

/-- In particular, uniqueness of the bottom suffices without lexicographic
    selection or an extra score assumption on the caller. -/
theorem freshWingsOnFace (F : HalfSupportFace) (uniq : UniqueBottom F) :
    EndToEndMasterAssembly.FreshWingsOnFace F :=
  ⟨HalfSupportToNonLeaf4VariationalComplete.fresh F,wings_of_bottomPrice F (bottomPrice_of_unique F uniq)⟩

/-- Both bridge fields on the selected faces of the end-to-end assembly;
    no residual assumption is used. -/
theorem freshWings : EndToEndMasterAssembly.FreshWingsResidual :=
  fun F uniq _ _ => freshWingsOnFace F uniq
end Erdos1033.HalfSupportToWingsVariational
