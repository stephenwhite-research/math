import Erdos1033.HalfSupportToBands1To8Complete

/-! A single neither triangle pays the high cheap window deficit. Integrate its
missing neighbors against `q-price`; on the paid marginal count each cheap top
twice and each cheap middle slot once. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
noncomputable section
namespace Erdos1033.Band0WindowGeometry
open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open SupportIndexedMarkLawsAndMoments
open HalfSupportToBands1To8 HalfSupportToBands1To8Complete
open Leaf4RawBills MarkedToLP MarkedBranch MainStripBandAssembler

local notation "R" => Real1033
variable {n : Nat} {μ : Fin n → R} {one : fsum μ=1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)} {A₀ : Mask n}
  (T : EqualRowCostFaceKKT μ one W β A₀ w (1/2-β*totalMarkedMass w))
local notation "k" => T.nonempty
local notation "dg" => degree μ W
local notation "pr" => price μ w
local notation "m₀" => minDeg k μ W
local notation "D₀" => maxDeg k μ W
local notation "t₀" => (β-m₀-D₀)
local notation "q₀" => pr (botAnchor k μ W)
local notation "S" => faceState k μ one W β w
local notation "Leaf" => EndToEndBridgeV2.Leaf4Top (faceBotProfile k μ one W β w)
  ExtremalPriceCeilingAndBottomLaws.realY0
local notation "Z" => mark5 (w := w) k μ W t₀
local notation "Vμ" => vertMoment T.pos
local notation "ν" => posSuppMoment w

include T in
private theorem pair_hit (x i j l : Fin n) (edge : 0<W i j)
    (sum : dg i+dg j+dg l=β) (hi : 0<W x i) (hj : 0<W x j) : dg x≤dg l := by
  have cap := T.cap (x,i,j) ⟨hi,edge,by rw [T.symm]; exact hj⟩
  change dg x+dg i+dg j≤β at cap
  grind only

private theorem slot_cap (u : PosSupp w) (noneTop : ¬hasTop k μ W u.val)
    (high : β<3*t₀) (x : Fin n) :
    slots u.val (W x)≤3 ∧ (dg x=D₀ → slots u.val (W x)≤1) ∧
      (dg x=t₀ → slots u.val (W x)≤2) := by
  let i := u.val.1; let j := u.val.2.1; let l := u.val.2.2
  obtain ⟨⟨ij,jl,li⟩,s⟩ := posSupp_tight T.face u
  change dg i+dg j+dg l=β at s
  have ci := pair_hit T x j l i jl (by grind only)
  have cj := pair_hit T x l i j li (by grind only)
  have cl := pair_hit T x i j l ij s
  have ii : dg i≤D₀ := le_argMax k dg i
  have jj : dg j≤D₀ := le_argMax k dg j
  have ll : dg l≤D₀ := le_argMax k dg l
  change ¬(dg i=D₀ ∨ dg j=D₀ ∨ dg l=D₀) at noneTop
  have bi := T.box x i; have bj := T.box x j; have bl := T.box x l
  change W x i+W x j+W x l≤3 ∧ (dg x=D₀ → W x i+W x j+W x l≤1) ∧
    (dg x=t₀ → W x i+W x j+W x l≤2)
  by_cases a : 0<W x i <;> by_cases b : 0<W x j <;> by_cases c : 0<W x l <;> grind only

theorem high_window (leaf : Leaf) (sat : BottomSaturated T) (half : 1/2<q₀)
    (wedge : HalfSupportToBand0.Slopes S) (ord : StrictOrder S .high)
    (cheap : (S).Q<(S).α+(S).b) :
    0≤Formula.r070 (S).N (S).c (S).A (S).β (H₀ S) (3-2) ((S).T*(S).b/(S).A) := by
  let h := topAnchor k μ W
  have hd : dg h=D₀ := rfl
  let g := finiteGraphonTests T leaf sat hd
  let M := finiteMarking T leaf sat hd
  obtain ⟨be,de,te,me,se,ce,qe,_,_⟩ := faceState_coords k μ one W β w
  have posS : 0<(S).s := by rw [se]; exact T.mass_pos
  have posW : 0<(S).w := by have a := wedge.1; grind only
  obtain ⟨u,wu⟩ := neither_exists g posW
  change (Z u).kind.w=(1:R) at wu
  have nt : ¬hasTop k μ W u.val := by
    intro top
    obtain ⟨mx,wi,_⟩ := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
    by_cases bot : hasBot k μ W u.val
    · rw [mx.mpr ⟨top,bot⟩] at wu; change (0:R)=1 at wu; grind only
    · rw [wi.mpr ⟨top,bot⟩] at wu; change (0:R)=1 at wu; grind only
  have hi : β<3*t₀ := by change (S).β<3*(S).t at ord; rwa [be,te] at ord
  let L := fun i => q₀-pr i
  let gap := fun i => 3-slots u.val (W i)
  let score (i : Fin n) : R := if dg i=D₀ then 2 else if dg i=t₀ ∧ pr i≤(S).A then 1 else 0
  have ap : 0<(S).A := g.vertex.interior.signs.1
  have tp : 0≤(S).T := g.vertex.interior.signs.2.2.1
  have ln (i) : 0≤L i := by have := (price_ceiling_and_bottom T leaf sat).1 i; dsimp [L]; grind only
  have pay (i : Fin n) (p : pr i≤(S).A) : (S).T*pr i≤(S).A*L i := by
    have qpos : 0≤q₀ := by grind only
    have h := OrderedRing.mul_le_mul_of_nonneg_left p qpos
    change q₀*pr i≤q₀*(1-q₀) at h
    change (2*q₀-1)*pr i≤(1-q₀)*(q₀-pr i); grind only
  have point (i) : (S).T*(pr i*score i)≤(S).A*(gap i*L i) := by
    obtain ⟨all,top,mid⟩ := slot_cap T u nt hi i
    have non := OrderedRing.mul_nonneg (Std.le_of_lt ap) (ln i)
    dsimp only [score,gap]; split
    · rename_i eq; have e := top eq; have p := pay i (HalfSupportToBand0.cheap_on_top T leaf sat cheap eq)
      have := OrderedRing.mul_le_mul_of_nonneg_right (show (2:R)≤3-slots u.val (W i) by grind only) non
      grind only
    · split
      · rename_i eq; have e := mid eq.1; have p := pay i eq.2
        have := OrderedRing.mul_le_mul_of_nonneg_right (show (1:R)≤3-slots u.val (W i) by grind only) non
        grind only
      · have := OrderedRing.mul_nonneg (show (0:R)≤3-slots u.val (W i) by grind only) non; grind only
  have sn (i) : 0≤score i := by dsimp [score]; repeat' split <;> grind only
  have cnt (v : PosSupp w) : 3*(Z v).kind.b+2*(Z v).kind.Q≤(Z v).total score := by
    let z := Z v
    have nz := sn z.l; have nj := sn z.j; have ni := sn z.i
    have top (i : Fin n) (eq : dg i=D₀) : score i=2 := ite_eq_left eq
    cases e : (Z v).kind with
    | mixed =>
      have sup := (finiteMarkLaws T leaf sat hd v).support
      rw [e] at sup
      have di : dg z.i=(S).D := sup.1
      have ti := top z.i (di.trans de)
      obtain ⟨dj,pj⟩ := mixedBridgeCheap T leaf sat hd v e
      rw [te] at dj
      have td : t₀<D₀ := leaf.2.1.interior.2
      have mj : score z.j=1 := by
        change (if dg z.j=D₀ then _ else if dg z.j=t₀ ∧ pr z.j≤(S).A then _ else _)=_
        rw [ite_eq_right (by change dg (Z v).j≠D₀; grind only),ite_eq_left ⟨dj,pj⟩]
      change (3:R)*1+2*0≤score z.i+score z.j+score z.l; grind only
    | wing =>
      have sup := (finiteMarkLaws T leaf sat hd v).support
      rw [e] at sup
      have su : dg z.j+dg z.l=(S).m+(S).t := sup.1
      have eq := ((mark5_perm k μ W t₀ v).total_eq dg).trans (posSupp_tight T.face v).2
      change dg z.i+dg z.j+dg z.l=β at eq
      have ti := top z.i (by rw [me,te] at su; grind only)
      change (3:R)*0+2*1≤score z.i+score z.j+score z.l; grind only
    | center | ordinary | flat =>
      change (3:R)*0+2*0≤score z.i+score z.j+score z.l; grind only
  have count := (ν).mono cnt
  have pm := finitePaidMarginal T h score _ rfl
  change (ν).val (fun v => (Z v).total score)=(Vμ).val (fun i => pr i*score i) at pm
  have mxM : (ν).val (fun v => (Z v).kind.b)=(S).b := M.mixed
  have wgM : (ν).val (fun v => (Z v).kind.Q)=(S).Q := wingMass M
  rw [(ν).add,(ν).scale,(ν).scale,mxM,wgM,pm] at count
  have lower := OrderedRing.mul_le_mul_of_nonneg_left count tp
  have cmp := (Vμ).mono point
  rw [(Vμ).scale,(Vμ).scale] at cmp
  have total : (Vμ).val L=(S).N := by
    change (Vμ).val (fun i => q₀-pr i)=_
    have mass : (Vμ).mass=1 := KKTToSection.vertexMoment_mass μ T.pos one
    rw [(Vμ).sub,(Vμ).constVal,mass]
    change _-mean μ pr=q₀-3*totalMarkedMass w; rw [T.face.balance]; grind only
  have row (i : Fin n) : (Vμ).val (fun x => W x i*L x)=(S).c-(S).A*dg i := by
    have p : (Vμ).val (fun x => pr x*W i x)=dg i-(1/2-β*totalMarkedMass w) := by
      change mean μ _=_
      rw [KKTToSection.paidRow_eq_deg_sub_rowCost,T.equal_row_cost]
    have eq (x) : W x i*L x=q₀*W i x-pr x*W i x := by rw [T.symm x i]; dsimp [L]; grind only
    rw [funext eq,(Vμ).sub,(Vμ).scale,p,ce]
    change q₀*dg i-(dg i-(1/2-β*totalMarkedMass w))=(1/2-β*totalMarkedMass w)-(1-q₀)*dg i
    grind only
  let i := u.val.1; let j := u.val.2.1; let l := u.val.2.2
  have sum : dg i+dg j+dg l=β := (posSupp_tight T.face u).2
  have eq (x) : gap x*L x=3*L x-((W x i*L x+W x j*L x)+W x l*L x) := by
    dsimp only [gap,slots,i,j,l]; grind only
  rw [funext eq,(Vμ).sub,(Vμ).scale,(Vμ).add,(Vμ).add,total,row,row,row] at cmp
  have part : (S).a=(S).b+(S).Q := by dsimp only [State.a,State.Q]; grind only
  have fin : (S).T*(2*(S).a+(S).b)≤(S).A*(3*(S).N-3*(S).c+(S).A*(S).β) := calc
    _ = (S).T*(3*(S).b+2*(S).Q) := by rw [part]; grind only
    _ ≤ _ := Std.le_trans lower cmp
    _ = _ := by rw [show (S).β=dg i+dg j+dg l from be.trans sum.symm]; grind only
  have ha : ((S).T*(S).a/(S).A)*(S).A=(S).T*(S).a := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt ap))
  have hb : ((S).T*(S).b/(S).A)*(S).A=(S).T*(S).b := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt ap))
  unfold Formula.r070 H₀
  apply Std.not_lt.mp; intro bad
  have violate := OrderedRing.mul_lt_mul_of_pos_right bad ap
  exact (by
    intro a b c h j den hq jq lo fail
    grind only :
    ∀ a b c h j den : R, h*den=a → j*den=b → 2*a+b≤den*c →
      (c-2*h-(3-2)*j)*den<0 → False) _ _ _ _ _ _ ha hb (by
      change 2*((S).T*(S).a)+(S).T*(S).b≤_
      rw [show 2*((S).T*(S).a)+(S).T*(S).b=(S).T*(2*(S).a+(S).b) by grind only]
      exact fin) (by simpa only [Semiring.zero_mul] using violate)

end Erdos1033.Band0WindowGeometry
