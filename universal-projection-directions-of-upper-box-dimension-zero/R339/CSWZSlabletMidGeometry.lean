module

public import R339.CSWZUniformBranchGainAllB
public import R339.CSWZFurstRegularGeometry
public import R339.CSWZProjectionFromFurst
public import R339.CSWZBSGChainReceiver
public import Mathlib
public import R339.CSWZStickyScale
public import R339.CSWZGaussianQuadratic

/-! ## R339.CSWZUniformSparseGainAllB -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology NNReal
noncomputable section
set_option maxHeartbeats 6000000

theorem actual_uniform_sparse_gain_allB {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η t:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hη:0 < η)(ht:0 < t)(htk:t < (k:ℝ))
    (hKT:PositiveKTFurst 1 k m s η):
    ∃ε ρ:ℝ,0 < ε∧0 < ρ∧∀B:ℕ,0 < B→∃J:ℕ,∀j ≥ J,
      ∀U:Finset (Param (k+m)),GridPoints (baseScale B j) U→CubeUniform B j U→
        (∀p∈U,∀i,0 ≤ p i∧p i < 1)→
        (∀i ≤ j,cubeBranchLog B U j-cubeBranchLog B U i ≤ (k:ℝ)*((j:ℝ)-(i:ℝ))+ε*(j:ℝ))→
        cubeBranchLog B U j ≤ t*(j:ℝ)→
      DenseFurstGain B k m j U s ((baseScale B j)^(-ε)) (cubeBranchLog B U j-(η-ρ)*(j:ℝ)):=by
  let D:ℝ≥0:=(k+m:ℕ)
  let θ:=t/(k:ℝ)
  have hkR:0 < (k:ℝ):=by exact_mod_cast hk
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hD:0 < (D:ℝ)-(k:ℝ):=by unfold D;push_cast;linarith only [hmR]
  have hθ:θ < 1:=(div_lt_one hkR).mpr htk
  let G:=η*(1-θ)
  have hG:0 < G:=mul_pos hη (sub_pos.mpr hθ)
  let r:=G/16
  have hr:0 < r:=by unfold r;positivity
  obtain ⟨A,ξ,hA,hAr,hξ,hξr,hLocalAll⟩:=actual_uniform_local_branch_gains_allB hk hm hs hs1 hr hKT
  obtain ⟨e0,τ,he0,hτ,JD,hDec⟩:=actual_sparse_branch_decomposition D ht htk (by linarith only [hD]) hξ
  obtain ⟨Jmax,hJmax⟩:=exists_nat_gt (2/τ+1)
  let ε:=min e0 (A*τ/2)
  have hε:0 < ε:=lt_min he0 (by positivity)
  refine ⟨ε,G/2,hε,by positivity,?_⟩
  intro B hB
  obtain ⟨Jlocal,hLocal⟩:=hLocalAll B hB
  obtain ⟨JB,hBud⟩:=actual_branch_schedule_budget hB k m Jmax Jlocal hA hτ hr
  refine ⟨max JD JB,?_⟩
  intro j hj U hUg hU hHalf hLow hSize
  let f:=branchLine (clampBranch j (cubeBranchLog B U))
  have Hf:=actual_cube_branch_profile hB hUg hU hHalf
  have hf:∀i ≤ j,f (i:ℝ)=cubeBranchLog B U i:=Hf.2.2.2.1
  have hMon:Monotone f:=Hf.1
  have hL:LipschitzWith D f:=Hf.2.1
  have hf0:f 0=0:=Hf.2.2.1
  have hF:∀x∈Icc (0:ℝ) (j:ℝ),f j-f x ≤ (k:ℝ)*((j:ℝ)-x)+e0*(j:ℝ):=
    finite_branchLine_terminal_upper (D:=D)
      (fun i hi=>by simpa only [D,NNReal.coe_natCast] using cubeBranchLog_step hB hUg hU hHalf hi)
      (k:ℝ) (e0*(j:ℝ))
      (fun i hi=>by have H:=hLow i hi;have HE:=mul_le_mul_of_nonneg_right (show ε ≤ e0 from min_le_left _ _) (Nat.cast_nonneg (α:=ℝ) j);linarith only [H,HE])
  have hFj:f j ≤ t*(j:ℝ):=by rw [hf j le_rfl];exact hSize
  obtain ⟨hj0,hDecJ⟩:=hDec j ((le_max_left _ _).trans hj)
  obtain ⟨L,S,hS,hRep,hDis,hW,hLen,hSL,hSuper,hNear⟩:=hDecJ f hMon hL hf0 hF hFj
  have hJR:0 < (j:ℝ):=by exact_mod_cast hj0
  have hBounds:∀p∈L,0 ≤ p.1∧p.1 ≤ p.2∧p.2 ≤ (j:ℝ):=by
    intro p hp
    obtain ⟨a,b,hab,hb,rfl⟩:=hRep p hp
    exact ⟨by positivity,by change (a:ℝ)≤(b:ℝ);exact_mod_cast hab.le,by change (b:ℝ)≤(j:ℝ);exact_mod_cast hb⟩
  have hCount:2*L.card+1 ≤ Jmax:=by
    have H:=branch_block_count hJR hτ L hBounds hDis hW
    have H0:2/τ=2*(1/τ):=by ring
    rw [H0] at hJmax
    have HR:2*(L.card:ℝ)+1≤(Jmax:ℝ):=by linarith only [H,hJmax]
    exact_mod_cast HR

  let C:=(baseScale B j)^(-(A*τ/2))
  let Cmax:=(baseScale B j)^(-(A*τ))
  have HB:=hBud j ((le_max_right _ _).trans hj)
  let e:=ξ+A+r
  let g:=fun p:ℝ×ℝ=>if p∈S then f p.2-f p.1-(e+η)*(p.2-p.1) else f p.2-f p.1-e*(p.2-p.1)
  have hLG:∀a b:ℕ,realBranchCell (a,b)∈L→∀q∈cubeParent B a U,
      DenseFurstGain B k m (b-a) (uniformZoomLevel B a (b-a) U q) s Cmax (g (realBranchCell (a,b))):=by
    intro a b hp q hq
    let p:=realBranchCell (a,b)
    have hRep':a < b ∧ b ≤ j:=by
      obtain ⟨a',b',ha',hb',hEq⟩:=hRep p hp
      have HA:(a:ℝ)=a':=congrArg Prod.fst hEq
      have HB:(b:ℝ)=b':=congrArg Prod.snd hEq
      have ea:a=a':=by exact_mod_cast HA
      have eb:b=b':=by exact_mod_cast HB
      simpa only [ea,eb] using And.intro ha' hb'
    have hWidth:((b-a:ℕ):ℝ)=(b:ℝ)-(a:ℝ):=Nat.cast_sub hRep'.1.le
    have hWide:τ*(j:ℝ) ≤ ((b-a:ℕ):ℝ):=by rw [hWidth];exact hW p hp
    obtain ⟨hJ,hCA⟩:=HB.2.2.2 (b-a) hWide
    have HR:=actual_zoom_local_branch_gains hB hRep'.1 hRep'.2 hUg hU f hf hLocal hJ (Real.rpow_pos_of_pos (baseScale_pos B j) _) hCA hq
    by_cases hs:p∈S
    · have HF:=hSuper p hs
      have HG:=HR.1 HF.2
      apply denseGain_mono_exponent hB _ HG
      change (if p∈S then _ else _) ≤ _
      rw [if_pos hs]
      unfold e realBranchCell
      nlinarith only [mul_nonneg hξ.le (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast hRep'.1.le))]
    · have H:=hNear p (Finset.mem_sdiff.mpr ⟨hp,hs⟩)
      let t0:=branchSlope f (a:ℝ) (b:ℝ)
      have ht0:t0∈Icc (0:ℝ) ((k+m:ℕ):ℝ):=branchSlope_mem_range hMon hL (show (a:ℝ)<(b:ℝ) by exact_mod_cast hRep'.1)
      have hTup:t0≤(k:ℝ)+ξ:=H.2.1
      have H1:t0-ξ ≤ min t0 (k:ℝ):=le_min (by linarith only [hξ]) (by linarith only [hTup])
      have HG:=HR.2 t0 ht0 H.2.2
      apply denseGain_mono_exponent hB _ HG
      change (if p∈S then _ else _) ≤ _
      rw [if_neg hs]
      have hChord:f b-f a=t0*((b:ℝ)-(a:ℝ)):=by unfold t0 branchSlope;symm;exact div_mul_cancel₀ _ (sub_pos.mpr (show (a:ℝ) < b by exact_mod_cast hRep'.1)).ne'
      change f b-f a-e*((b:ℝ)-(a:ℝ)) ≤ _
      rw [hChord,←sub_mul]
      have H2:t0-e ≤ min t0 (k:ℝ)-r:=by unfold e;linarith only [H1,hA]
      exact mul_le_mul_of_nonneg_right H2 (sub_nonneg.mpr (show (a:ℝ)≤(b:ℝ) by exact_mod_cast hRep'.1.le))
  have hBox:∀p∈U,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  have HG:=actual_denseGain_interval_family hB U hUg hU hBox s C Cmax HB.1 L g hRep hDis hCount HB.2.1 hLG
  have Hsum:=actual_sparse_gain_sum (e:=e) (η:=η) (θ:=θ) (ξ:=ξ) hL hJR.le (by unfold e;positivity) hη.le
    L S hS g hBounds hDis hLen hSL
    (fun p hp=>by simp [g,hp])
    (fun p hp=>by simp [g,(Finset.mem_sdiff.mp hp).2])
  have hSlack:e+(D:ℝ)*ξ+r ≤ G/2:=by
    have H1:ξ+(D:ℝ)*ξ ≤ r:=by
      have H:=mul_nonneg hξ.le (show 0 ≤ (k:ℝ) by positivity)
      change ξ+((k+m:ℕ):ℝ)*ξ ≤ r
      nlinarith only [hξr,H]
    unfold e r at *
    linarith only [H1,hAr,hG]
  have hE:cubeBranchLog B U j-(η-G/2)*(j:ℝ) ≤ (∑p∈L,g p)-(Jmax:ℝ)*(Real.log (furstProductLoss k m ((B*j+2)*(k+m+k*m)))/macroLog B):=by
    have H:=HB.2.2.1
    have H1: e+η*θ+(D:ℝ)*ξ+r ≤ η-G/2:=by unfold G at hSlack ⊢;nlinarith only [hSlack]
    have H2:=mul_le_mul_of_nonneg_right H1 hJR.le
    rw [hf j le_rfl,hf0,sub_zero] at Hsum
    calc
      _≤cubeBranchLog B U j-(e+η*θ+(D:ℝ)*ξ+r)*(j:ℝ):=sub_le_sub_left H2 _
      _=cubeBranchLog B U j-(e+η*θ+(D:ℝ)*ξ)*(j:ℝ)-r*(j:ℝ):=by ring
      _≤(∑p∈L,g p)-r*(j:ℝ):=sub_le_sub_right Hsum _
      _≤_:=sub_le_sub_left H _
  have HH:=denseGain_mono_exponent hB hE HG
  exact denseGain_mono_constant (Real.rpow_le_rpow_of_exponent_ge (baseScale_pos B j) (dyScale_le_one _) (by unfold ε;linarith only [min_le_right e0 (A*τ/2)])) HH
end
end R339.CSWZ

end

/-! ## R339.CSWZMacroExtractionBudget -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4500000

/-- The exact loss of uniform extraction is arbitrarily subpower when the
macro block can be fixed after the desired error margin. -/
theorem actual_macro_extract_budget (d:ℕ){a:ℝ}(ha:0 < a):
    ∃B:ℕ,0 < B∧∀n:ℕ,((2*(B*d+1):ℕ):ℝ)^n ≤ (baseScale B n)^(-a):=by
  have H:= (dyScale_linear_decay d ha).eventually (gt_mem_nhds (by norm_num:0<(1:ℝ)))
  obtain ⟨J,hJ⟩:=eventually_atTop.mp H
  let B:=J+1
  have hB:0<B:=by unfold B;omega
  have hK:=hJ B (by unfold B;omega)
  have hL:(((2*(B*d+1):ℕ):ℝ))*dyScale B^a≤1:=by
    push_cast
    have hh:(2*((B:ℝ)*(d:ℝ)+1))*dyScale B^a ≤
        2*(2*((d:ℝ)+1)*(B:ℝ)+1)*dyScale B^a:=by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (dyScale_pos B).le _)
      nlinarith only [Nat.cast_nonneg (α:=ℝ) B,Nat.cast_nonneg (α:=ℝ) d,mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (Nat.cast_nonneg (α:=ℝ) d)]
    exact hh.trans hK.le
  have hBpow:(((2*(B*d+1):ℕ):ℝ)) ≤ dyScale B^(-a):=by
    rw [Real.rpow_neg (dyScale_pos B).le,←one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (dyScale_pos B) a)).mpr hL
  refine ⟨B,hB,fun n=>?_⟩
  have HH:=pow_le_pow_left₀ (show 0≤(((2*(B*d+1):ℕ):ℝ)) by positivity) hBpow n
  refine HH.trans_eq ?_
  unfold baseScale
  rw [Nat.mul_comm B n,dyScale_mul_nat,←Real.rpow_natCast,←Real.rpow_mul (dyScale_pos B).le]
  rw [show -a*(n:ℝ)=(n:ℝ)*(-a) by ring,Real.rpow_mul (dyScale_pos B).le,Real.rpow_natCast]

lemma macro_depth_decomp {B j:ℕ}(hB:0 < B):
    let n:=j/B
    let N:=B*n
    N≤j ∧ j-N<B∧dyScale j=baseScale B n*dyScale (j-N):=by
  dsimp only
  have hN:B*(j/B)≤j:=Nat.mul_div_le j B
  have hGap:j-B*(j/B)=j%B:=by have H:=Nat.mod_add_div j B;omega
  refine ⟨hN,by rw [hGap];exact Nat.mod_lt _ hB,?_⟩
  calc
    dyScale j=dyScale (B*(j/B)+(j-B*(j/B))):=congrArg dyScale (by omega)
    _=_:=dyScale_add_nat _ _

lemma macro_depth_negPower {B j:ℕ}(hB:0 < B){a:ℝ}(ha:0≤a):
    dyScale j^(-a) ≤ (dyScale B)^(-a)*(baseScale B (j/B))^(-a):=by
  obtain ⟨hn,hgap,hEq⟩:=macro_depth_decomp (j:=j) hB
  rw [hEq,Real.mul_rpow (baseScale_pos B _).le (dyScale_pos _).le,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (dyScale_pos B) (dyScale_le _ _ hgap.le) (by linarith)) (Real.rpow_nonneg (baseScale_pos B _).le _)

lemma macro_depth_ratio {B j:ℕ}(hB:0 < B):
    baseScale B (j/B)/dyScale j ≤ (dyScale B)⁻¹:=by
  obtain ⟨hn,hgap,hEq⟩:=macro_depth_decomp (j:=j) hB
  have H:baseScale B (j/B)/dyScale j=(dyScale (j-B*(j/B)))⁻¹:=by rw [hEq];field_simp [(baseScale_pos B _).ne',(dyScale_pos _).ne']
  rw [H]
  exact inv_le_inv₀ (dyScale_pos _) (dyScale_pos B) |>.mpr (dyScale_le _ _ hgap.le)

lemma macro_depth_eventually {B:ℕ}(hB:0<B){f:ℕ→Prop}(hf:∀ᶠ n:ℕ in atTop,f n):
    ∀ᶠ j:ℕ in atTop,f (j/B):=by
  obtain ⟨N,hN⟩:=eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop (N*B)] with j hj
  exact hN _ ((Nat.le_div_iff_mul_le hB).mpr hj)

lemma baseScale_fixed_budget {B:ℕ}(hB:0<B){C:ℝ}(hC:0≤C){a:ℝ}(ha:0<a):
    ∀ᶠ n:ℕ in atTop,C ≤ (baseScale B n)^(-a):=
  baseScale_subexpBudget hB (subexpBudget_const hC) ha

lemma baseScale_mul_negPower_le {B n:ℕ}{C a b:ℝ}(hC:C≤(baseScale B n)^(-b)):
    C*(baseScale B n)^(-a) ≤ (baseScale B n)^(-(a+b)):=by
  calc
    _≤(baseScale B n)^(-b)*(baseScale B n)^(-a):=mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (baseScale_pos B n).le _)
    _=_:=by rw [←Real.rpow_add (baseScale_pos B n)];congr 1;ring

lemma actual_snap_half {d n:ℕ}{p:Param d}(hp:∀i,0≤p i∧p i<1):
    ∀i,0≤ snap (dyScale n) p i∧snap (dyScale n) p i<1:=by
  intro i
  have hG:=((gridCell_iff (dyScale_pos n) p (gridIndex (dyScale n) p)).mpr rfl i).1
  exact ⟨(snap_unit (dyScale_pos n) (fun i=>⟨(hp i).1,(hp i).2.le⟩) i).1,hG.trans_lt (hp i).2⟩

lemma actual_gridKT_subset_const {d J:ℕ}{δ t C C':ℝ}{P Q:Finset (Param d)}
    (hδ:0<δ)(hP:GridPoints δ P)(hQ:Q⊆P)(hC:C≤C')
    (H:LiteralGridKatzTao δ t C J P):
    LiteralGridKatzTao δ t C' J Q:=by
  intro i hi v
  have HS:Q.filter (fun x=>x∈gridCell (dyScale i) v)⊆P.filter (fun x=>x∈gridCell (dyScale i) v):=by
    intro x hx
    obtain ⟨hx,hc⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hQ hx,hc⟩
  have HH:=H i hi v
  rw [gridPoint_card hδ (gridPoint_subset hP (Finset.filter_subset _ _))] at HH
  rw [gridPoint_card hδ (gridPoint_subset hP ((Finset.filter_subset _ _).trans hQ))]
  exact (show ((Q.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ)≤((P.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ) by exact_mod_cast Finset.card_le_card HS).trans
    (HH.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (div_nonneg (dyScale_pos i).le hδ.le) _)))

lemma baseScale_card_branch_upper {d B n:ℕ}{U:Finset (Param d)}(hB:0<B)
    (hG:GridPoints (baseScale B n) U)(hUn:U.Nonempty){t:ℝ}
    (H:(U.card:ℝ) ≤ (baseScale B n)^(-t)):
    cubeBranchLog B U n ≤ t*(n:ℝ):=by
  rw [cubeBranchLog_cardExp hB hG hUn,baseScale_macroExp] at H
  have H0:=Real.exp_le_exp.mp H
  apply (le_of_mul_le_mul_left ?_ (macroLog_pos hB))
  nlinarith only [H0]

lemma baseScale_KT_tail_small {d B n:ℕ}{U:Finset (Param d)}(hB:0<B)
    (hG:GridPoints (baseScale B n) U)(hU:CubeUniform B n U){t a:ℝ}
    (H:LiteralGridKatzTao (baseScale B n) t ((baseScale B n)^(-a)) (B*n) U):
    ∀i≤n,cubeBranchLog B U n-cubeBranchLog B U i≤t*((n:ℝ)-(i:ℝ))+a*(n:ℝ):=by
  intro i hi
  have H0:=cubeBranchLog_KT_tail hB hG hU (Real.rpow_pos_of_pos (baseScale_pos B n) _) H i hi
  rw [Real.log_rpow (baseScale_pos B n),baseScale_log,show (-a)*(-(macroLog B)*(n:ℝ))=a*(n:ℝ)*macroLog B by ring,
    mul_div_cancel_right₀ _ (macroLog_pos hB).ne'] at H0
  exact H0
end
end R339.CSWZ

end

/-! ## R339.CSWZDepthCoarsen -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def depthFiberBound (d j n:ℕ):ℕ:=2^((j-n+2)*d)

lemma depthFiberBound_pos (d j n:ℕ):0 < depthFiberBound d j n:=by unfold depthFiberBound;positivity

/-- Actual occupancy in a coarse point cell is bounded by the
dyadic refinement depth, uniformly for arbitrary finite subsets of
the physical fine grid. No global positioning assumption. -/
theorem point_depth_fiber_bound {d j n:ℕ}(hn:n ≤ j)
    (P:Finset (Param d))(hPg:GridPoints (dyScale j) P)(q:Param d):
    ((P.filter fun p=>snap (dyScale n) p=q).card) ≤ depthFiberBound d j n:=by
  let W:=P.filter fun p=>snap (dyScale n) p=q
  let V:=zoomPoints n q W
  have hG:GridPoints (dyScale (j-n)) V:=zoomPoints_grid hn W (gridPoint_subset hPg (Finset.filter_subset _ _)) q (fun p hp=>(Finset.mem_filter.mp hp).2)
  have hBox:∀p∈V,p∈unitCube d:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    have H:=zoom_point_unit (j:=j) (n:=n) x
    change zoomMap n q x∈unitCube d
    rw [←(Finset.mem_filter.mp hx).2]
    exact H
  rw [←zoomPoints_card n q W]
  exact unit_grid_card_closed V hG hBox

/-- Actual coarse direction fibers have the same geometric
finite-cardinality bound. -/
theorem direction_depth_fiber_bound {d j n:ℕ}(hn:n ≤ j)(S:Finset (Lattice d))(u:Lattice d):
    (S.filter fun g=>directionParent j n g=u).card ≤ depthFiberBound d j n:=by
  let P:=S.image (gridCenter (dyScale j))
  let W:=S.filter fun g=>directionParent j n g=u
  have hPg:GridPoints (dyScale j) P:=by
    intro p hp
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hp
    exact ⟨g,rfl⟩
  have HE:W.image (gridCenter (dyScale j))=P.filter fun p=>snap (dyScale n) p=gridCenter (dyScale n) u:=by
    ext p
    constructor
    · intro hp
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hg).1,?_⟩
      exact congrArg (gridCenter (dyScale n)) (Finset.mem_filter.mp hg).2
    · intro hp
      obtain ⟨hpP,hpU⟩:=Finset.mem_filter.mp hp
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hpP
      exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,gridCenter_injective (dyScale_pos n) hpU⟩,rfl⟩
  rw [←Finset.card_image_of_injective _ (gridCenter_injective (dyScale_pos j)),HE]
  exact point_depth_fiber_bound hn P hPg _

lemma point_depth_parent_card {d j n:ℕ}(hn:n ≤ j)(P:Finset (Param d))
    (hPg:GridPoints (dyScale j) P):
    P.card ≤ depthFiberBound d j n*(P.image (snap (dyScale n))).card:=by
  rw [Finset.card_eq_sum_card_fiberwise (fun p hp=>Finset.mem_image_of_mem (snap (dyScale n)) hp)]
  calc
    _ ≤ ∑_q∈P.image (snap (dyScale n)),depthFiberBound d j n:=Finset.sum_le_sum fun q _=>point_depth_fiber_bound hn P hPg q
    _=_:=by simp;ring

lemma direction_depth_parent_card {d j n:ℕ}(hn:n ≤ j)(S:Finset (Lattice d)):
    S.card ≤ depthFiberBound d j n*(S.image (directionParent j n)).card:=by
  rw [Finset.card_eq_sum_card_fiberwise (fun g hg=>Finset.mem_image_of_mem (directionParent j n) hg)]
  calc
    _ ≤ ∑_q∈S.image (directionParent j n),depthFiberBound d j n:=Finset.sum_le_sum fun q _=>direction_depth_fiber_bound hn S q
    _=_:=by simp;ring

/-- Exact coarse Frostman point transfer. The dependence on the
last (possibly non-macro) depth gap is explicit and dimensional. -/
theorem actual_depth_frostman {d j n:ℕ}(hn:n ≤ j){P:Finset (Param d)}(hG:GridPoints (dyScale j) P)
    {t C:ℝ}(hC:0 ≤ C)(H:LiteralGridFrostman (dyScale j) t C j P):
    LiteralGridFrostman (dyScale n) t ((depthFiberBound d j n:ℝ)*C) n (P.image (snap (dyScale n))):=by
  let Q:=P.image (snap (dyScale n))
  have hQG:GridPoints (dyScale n) Q:=by intro q hq;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq;exact ⟨gridIndex _ p,rfl⟩
  intro i hi v
  have hSub:Q.filter (fun q=>q∈gridCell (dyScale i) v)⊆
      (P.filter (fun p=>p∈gridCell (dyScale i) v)).image (snap (dyScale n)):=by
    intro q hq
    obtain ⟨hqQ,hqC⟩:=Finset.mem_filter.mp hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hqQ
    have HC:=congrArg (gridCenter (dyScale i)) ((gridCell_iff (dyScale_pos i) _ _).mp hqC)
    change snap (dyScale i) (snap (dyScale n) p)=gridCenter (dyScale i) v at HC
    rw [snap_nested hi] at HC
    have hpC: p∈gridCell (dyScale i) v:=(gridCell_iff (dyScale_pos i) _ _).mpr (gridCenter_injective (dyScale_pos i) HC)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hpC⟩,rfl⟩
  have hCard:((Q.filter fun q=>q∈gridCell (dyScale i) v).card:ℝ) ≤ ((P.filter fun p=>p∈gridCell (dyScale i) v).card:ℝ):=by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
  have hPCard:(P.card:ℝ) ≤ (depthFiberBound d j n:ℝ)*Q.card:=by exact_mod_cast point_depth_parent_card hn P hG
  have H0:=H i (hi.trans hn) v
  rw [gridPoint_card (dyScale_pos j) (gridPoint_subset hG (Finset.filter_subset _ _)),gridPoint_card (dyScale_pos j) hG] at H0
  rw [gridPoint_card (dyScale_pos n) (gridPoint_subset hQG (Finset.filter_subset _ _)),gridPoint_card (dyScale_pos n) hQG]
  exact hCard.trans (H0.trans ((mul_le_mul_of_nonneg_left hPCard (mul_nonneg hC (Real.rpow_nonneg (dyScale_pos i).le _))).trans_eq (by ring)))

/-- Exact all-coarse-cell KT transfer, with the last-depth ratio explicit. -/
theorem actual_depth_KT {d j n:ℕ}(hn:n ≤ j){P:Finset (Param d)}(hG:GridPoints (dyScale j) P)
    {t C:ℝ}(hC:0 ≤ C)(H:LiteralGridKatzTao (dyScale j) t C j P):
    LiteralGridKatzTao (dyScale n) t (C*(dyScale n/dyScale j)^t) n (P.image (snap (dyScale n))):=by
  let Q:=P.image (snap (dyScale n))
  have hQG:GridPoints (dyScale n) Q:=by intro q hq;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq;exact ⟨gridIndex _ p,rfl⟩
  intro i hi v
  have hSub:Q.filter (fun q=>q∈gridCell (dyScale i) v)⊆
      (P.filter (fun p=>p∈gridCell (dyScale i) v)).image (snap (dyScale n)):=by
    intro q hq
    obtain ⟨hqQ,hqC⟩:=Finset.mem_filter.mp hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hqQ
    have HC:=congrArg (gridCenter (dyScale i)) ((gridCell_iff (dyScale_pos i) _ _).mp hqC)
    change snap (dyScale i) (snap (dyScale n) p)=gridCenter (dyScale i) v at HC
    rw [snap_nested hi] at HC
    have hpC: p∈gridCell (dyScale i) v:=(gridCell_iff (dyScale_pos i) _ _).mpr (gridCenter_injective (dyScale_pos i) HC)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hpC⟩,rfl⟩
  have hCard:((Q.filter fun q=>q∈gridCell (dyScale i) v).card:ℝ) ≤ ((P.filter fun p=>p∈gridCell (dyScale i) v).card:ℝ):=by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
  have H0:=H i (hi.trans hn) v
  rw [gridPoint_card (dyScale_pos j) (gridPoint_subset hG (Finset.filter_subset _ _))] at H0
  rw [gridPoint_card (dyScale_pos n) (gridPoint_subset hQG (Finset.filter_subset _ _))]
  refine hCard.trans (H0.trans_eq ?_)
  rw [mul_assoc,←Real.mul_rpow (div_nonneg (dyScale_pos n).le (dyScale_pos j).le)
    (div_nonneg (dyScale_pos i).le (dyScale_pos n).le)]
  congr 2
  field_simp [(dyScale_pos n).ne',(dyScale_pos j).ne'] <;> ring

/-- Coarse direction spread, without any uniformity of child counts:
every selected parent has at least one child and at most the true
depth fiber bound. -/
theorem actual_depth_direction_spread {k m j n:ℕ}(hn:n ≤ j)(S:Finset (Lattice (k*m)))
    {γ C:ℝ}(hC:0 ≤ C)(H:directionGridSpread j S γ C):
    directionGridSpread n (S.image (directionParent j n)) γ ((depthFiberBound (k*m) j n:ℝ)*C):=by
  let P:Finset Unit:={()}
  let K:ℝ:=depthFiberBound (k*m) j n
  have hK:0 < K:=by unfold K;exact_mod_cast depthFiberBound_pos (k*m) j n
  have hMass:(K⁻¹)*(∑p∈P,S.card:ℝ) ≤ (1:ℕ)*(S.image (directionParent j n)).card:=by
    simp only [P,Finset.sum_singleton,Nat.cast_one,one_mul]
    rw [mul_comm,←div_eq_mul_inv]
    apply (div_le_iff₀ hK).mpr
    have H:=direction_depth_parent_card hn S
    unfold K
    exact_mod_cast (show S.card ≤ (S.image (directionParent j n)).card*depthFiberBound (k*m) j n by simpa only [mul_comm] using H)
  have H0:=direction_almost_cover_spread hn P (fun _=>S) (S.image (directionParent j n)) 1 (by norm_num)
    γ C K⁻¹ (inv_pos.mpr hK) hC (fun _ _=>H)
    (fun g hg=>by
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hg
      simp only [P,Finset.sum_singleton,Nat.one_le_iff_ne_zero]
      exact (Finset.card_pos.mpr (show (S.filter fun u=>directionParent j n u=directionParent j n v).Nonempty from ⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩)).ne') hMass
  simpa only [div_inv_eq_mul,mul_comm] using H0
end
end R339.CSWZ

end

/-! ## R339.CSWZDepthShadingCoarsen -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Coarsen an arbitrary finite actual point/shading configuration
through the last finitely many dyadic levels. Point, direction and
affine-cell losses are all explicit; no balancing premise is
imposed on the original fine direction fibers. -/
theorem actual_depth_shading_coarsen {k m j n:ℕ}(hn:n ≤ j)
    (P:Finset (Param (k+m)))(hP:P.Nonempty)(hBox:∀p∈P,p∈unitCube (k+m))
    (M:ℕ)(hM:0 < M)(S:Param (k+m)→Finset (Lattice (k*m)))
    (γ C:ℝ)(hC:0 ≤ C)(hS:∀p∈P,(S p).card=M)
    (hDir:∀p∈P,∀g∈S p,StrictGridDirection j g)
    (hSp:∀p∈P,directionGridSpread j (S p) γ C):
    let Q:=P.image (snap (dyScale n))
    let K:ℝ:=depthFiberBound (k*m) j n
    ∃M':ℕ,0 < M'∧(M:ℝ) ≤ K*M'∧∃T:Param (k+m)→Finset (Lattice (k*m)),
      (∀q∈Q,(T q).card=M')∧(∀q∈Q,∀g∈T q,StrictGridDirection n g)∧
      (∀q∈Q,directionGridSpread n (T q) γ (K^2*C))∧
      (affineGridFamily n Q T).card ≤ (4*m+5)^k*(affineGridFamily j P S).card:=by
  let Q:=P.image (snap (dyScale n))
  let K:ℝ:=depthFiberBound (k*m) j n
  have hK:0 < K:=by unfold K;exact_mod_cast depthFiberBound_pos (k*m) j n
  let M':ℕ:=⌈(M:ℝ)/K⌉₊
  have hM0:0 < (M:ℝ):=by exact_mod_cast hM
  have hM'0:0 < M':=by exact_mod_cast (div_pos hM0 hK).trans_le (Nat.le_ceil _)
  have hMass:(M:ℝ) ≤ K*M':=by
    have H:=(div_le_iff₀ hK).mp (Nat.le_ceil ((M:ℝ)/K))
    simpa only [mul_comm] using H
  have hRep:∀q:Param (k+m),∃p,q∈Q→p∈P∧snap (dyScale n) p=q:=by
    intro q
    by_cases hq:q∈Q
    · obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hq
      exact ⟨p,fun _=>⟨hp,he⟩⟩
    · exact ⟨0,fun H=>(hq H).elim⟩
  choose p0 hRep using hRep
  let V:=fun q=>(S (p0 q)).image (directionParent j n)
  have hChoose:∀q:Param (k+m),∃Tq:Finset (Lattice (k*m)),q∈Q→Tq⊆V q∧Tq.card=M':=by
    intro q
    by_cases hq:q∈Q
    · have H:=direction_depth_parent_card hn (S (p0 q))
      rw [hS _ (hRep q hq).1] at H
      have H1:(M:ℝ) ≤ K*(V q).card:=by unfold V K;exact_mod_cast H
      have H2:M' ≤ (V q).card:=Nat.ceil_le.mpr ((div_le_iff₀ hK).mpr (by simpa only [mul_comm] using H1))
      obtain ⟨Tq,hTq,hCard⟩:=Finset.exists_subset_card_eq H2
      exact ⟨Tq,fun _=>⟨hTq,hCard⟩⟩
    · exact ⟨∅,fun H=>(hq H).elim⟩
  choose T hT using hChoose
  have hTV:∀q∈Q,T q⊆V q:=fun q hq=>(hT q hq).1
  have hTcard:∀q∈Q,(T q).card=M':=fun q hq=>(hT q hq).2
  have hTdir:∀q∈Q,∀g∈T q,StrictGridDirection n g:=by
    intro q hq g hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (hTV q hq hg)
    exact strictGridDirection_parent v (hDir _ (hRep q hq).1 v hv)
  have hTsp:∀q∈Q,directionGridSpread n (T q) γ (K^2*C):=by
    intro q hq
    have H:=actual_depth_direction_spread hn (S (p0 q)) hC (hSp _ (hRep q hq).1)
    have hVM:((V q).card:ℝ) ≤ M:=by
      unfold V
      rw [←hS _ (hRep q hq).1]
      exact_mod_cast Finset.card_image_le
    have hVCount:((V q).card:ℝ) ≤ K*(T q).card:=by rw [hTcard q hq];exact hVM.trans hMass
    have HH:=directionGridSpread_restrict (mul_nonneg hK.le hC) (hTV q hq) K hK.le hVCount H
    simpa only [pow_two,mul_assoc] using HH
  refine ⟨M',hM'0,hMass,T,hTcard,hTdir,hTsp,?_⟩
  let A:=affineGridFamily j P S
  let U:=fun c:AffineGridCode k m=>affineCoarseNeighbors (2*m+2:ℕ) (affineCodeParent j n c)
  have hSub:affineGridFamily n Q T⊆A.biUnion U:=by
    intro c hc
    obtain ⟨q,hq,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (hTV q hq hg)
    let c:=affinePairCode j (p0 q) v
    have hc:c∈A:=affineGridFamily_mem.mpr ⟨p0 q,(hRep q hq).1,v,hv,rfl⟩
    have hθ:∀a,|gridCenter (dyScale j) v a| ≤ 1:=fun a=>by
      have H:=hDir _ (hRep q hq).1 v hv a
      exact abs_le.mpr ⟨by linarith only [H.1],H.2.le⟩
    have H:=affine_parent_near hn (p0 q) (hBox _ (hRep q hq).1) v hθ
    rw [(hRep q hq).2] at H
    exact Finset.mem_biUnion.mpr ⟨c,hc,affineCoarseNeighbors_symm H⟩
  have hCard:∀c∈A,(U c).card=(4*m+5)^k:=by
    intro c hc
    unfold U
    rw [affineCoarseNeighbors_card (by positivity)]
    have HE:(2*((2*m+2:ℕ):ℤ)+1).toNat=4*m+5:=by omega
    rw [HE]
  calc
    _ ≤ ∑c∈A,(U c).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
    _=∑_c∈A,(4*m+5)^k:=Finset.sum_congr rfl hCard
    _=_:=by simp;ring
end
end R339.CSWZ

end

/-! ## R339.CSWZBranchHighDecomposition -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

/-- In a superlinear block of chord slope approximately k, the
actual endpoint-to-interior tail increment is controlled. -/
lemma superlinear_tail_bound {f:ℝ→ℝ}{s eps a b:ℝ}(hab:a < b)
    (h:branchAlmostSuperlinear f s eps a b):
    (s-eps)*(b-a) ≤ f b-f a∧∀x∈Icc a b,f b-f x ≤ s*(b-x)+2*eps*(b-a):=by
  have hE:=abs_le.mp h.1
  have h1:(s-eps)*(b-a) ≤ f b-f a:=(le_div_iff₀ (sub_pos.mpr hab)).mp (by unfold branchSlope at hE;linarith only [hE.1])
  have h2:f b-f a ≤ (s+eps)*(b-a):=(div_le_iff₀ (sub_pos.mpr hab)).mp (by unfold branchSlope at hE;linarith only [hE.2])
  exact ⟨h1,fun x hx=>by nlinarith only [h2,h.2 x hx]⟩

/-- Actual high-size branching decomposition, with fixed positive
saving in the proportion of critical superlinear blocks. This is a
quantified analytic receiver for the high side of CSWZ II Lemma 3.5,
not a Furstenberg count or a conditional proof of that count. -/
theorem actual_high_branch_decomposition (D:ℝ≥0){k t ξ:ℝ}(hk:0 < k)(hkt:k < t)(htD:t ≤ (D:ℝ))(hξ:0 < ξ):
    let θ:=1-(t-k)/(2*((D:ℝ)-k))
    0 ≤ θ∧θ < 1∧∃e0 τ:ℝ,0 < e0∧0 < τ∧∃J:ℕ,∀n≥J,0 < n∧
      ∀f:ℝ→ℝ,LipschitzWith D f→f 0=0→
        (∀x∈Icc (0:ℝ) (n:ℝ),k*x-e0*(n:ℝ) ≤ f x)→(t-e0)*(n:ℝ) ≤ f n→
        ∃L S:Finset (ℝ×ℝ),S⊆L∧
          (∀p∈L,∃a b:ℕ,a < b∧b ≤ n∧p=((a:ℝ),(b:ℝ)))∧
          (L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
          (∀p∈L,τ*(n:ℝ) ≤ p.2-p.1)∧
          (1-ξ)*(n:ℝ) ≤ (∑p∈L,(p.2-p.1))∧
          (∑p∈S,(p.2-p.1)) ≤ θ*(n:ℝ)∧
          (∀p∈S,(k-ξ)*(p.2-p.1) ≤ f p.2-f p.1∧∀x∈Icc p.1 p.2,f p.2-f x ≤ k*(p.2-x)+ξ*(p.2-p.1))∧
          (∀p∈L\S,branchAlmostLinear f k ξ p.1 p.2):=by
  let Z:= (D:ℝ)-k
  have hZ:0 < Z:=sub_pos.mpr (hkt.trans_le htD)
  let θ:=1-(t-k)/(2*Z)
  have hθ0:0 ≤ θ:=by
    unfold θ
    have H:(t-k)/(2*Z) ≤ 1:=(div_le_iff₀ (by positivity)).mpr (by unfold Z;nlinarith only [htD,hkt])
    linarith
  have hθ1:θ < 1:=by unfold θ;linarith only [div_pos (sub_pos.mpr hkt) (show 0 < 2*Z by positivity)]
  let ζ:=min (k/4) (ξ/4)
  have hζ:0 < ζ:=lt_min (by positivity) (by positivity)
  let s:=k-ζ
  let eps:=ζ/4
  let e0:=min ((t-k)/4) (ζ*ξ/4)
  let ω:=ξ/12
  have hs:s < k:=by unfold s;linarith
  have he:0 < eps:=by unfold eps;positivity
  have he0:0 < e0:=lt_min (by linarith) (by positivity)
  have hω:0 < ω:=by unfold ω;positivity
  have hD:s+eps < (D:ℝ):=by unfold s eps;linarith only [hζ,hkt,htD]
  have hMiss:e0/(k-s)+3*ω ≤ ξ:=by
    have H:e0 ≤ ζ*ξ/4:=min_le_right _ _
    have HE:k-s=ζ:=by unfold s;ring
    rw [HE]
    have H1:e0/ζ ≤ ξ/4:=(div_le_iff₀ hζ).mpr (by nlinarith only [H])
    unfold ω
    linarith only [H1,hξ]
  have hθRatio:((D:ℝ)-t+e0)/((D:ℝ)-s-eps) ≤ θ:=by
    have hDen:Z ≤ (D:ℝ)-s-eps:=by unfold Z s eps;linarith only [hζ]
    have hNum:0 ≤ (D:ℝ)-t+e0:=by linarith only [htD,he0]
    have he1:e0 ≤ (t-k)/4:=min_le_left _ _
    calc
      _ ≤ ((D:ℝ)-t+e0)/Z:=div_le_div_of_nonneg_left hNum hZ hDen
      _ ≤ ((D:ℝ)-t+(t-k)/2)/Z:=div_le_div_of_nonneg_right (by linarith only [he1,hkt]) hZ.le
      _=_:=by unfold θ Z;field_simp [show (D:ℝ)-k≠0 from hZ.ne'] <;> ring
  obtain ⟨τ,hτ,J,hDec⟩:=actual_branch_decomposition_integer D hs he hω (e0:=e0)
  refine ⟨hθ0,hθ1,e0,τ,he0,hτ,J,?_⟩
  intro n hn
  obtain ⟨hn0,hDecN⟩:=hDec n hn
  refine ⟨hn0,?_⟩
  intro f hf hf0 hfLow hfN
  obtain ⟨L,hRep,hDisj,hW,hAlt,hLen⟩:=hDecN f hf hf0 hfLow
  let S:=L.filter fun p=>branchAlmostSuperlinear f s eps p.1 p.2
  have hB:∀p∈L,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ (n:ℝ):=by
    intro p hp
    obtain ⟨a,b,hab,hb,rfl⟩:=hRep p hp
    exact ⟨by positivity,by change (a:ℝ)<(b:ℝ);exact_mod_cast hab,by change (b:ℝ)≤(n:ℝ);exact_mod_cast hb⟩
  have hnR:0 ≤ (n:ℝ):=Nat.cast_nonneg _
  have hSlen:=high_branch_superlinear_length hf hnR hD hf0 hfN L hB hDisj
  refine ⟨L,S,Finset.filter_subset _ _,hRep,hDisj,hW,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hMiss]) hnR).trans hLen
  · change (∑p∈S,(p.2-p.1)) ≤ ((D:ℝ)-t+e0)*(n:ℝ)/((D:ℝ)-s-eps) at hSlen
    rw [show ((D:ℝ)-t+e0)*(n:ℝ)/((D:ℝ)-s-eps)=(((D:ℝ)-t+e0)/((D:ℝ)-s-eps))*(n:ℝ) by ring] at hSlen
    exact hSlen.trans (mul_le_mul_of_nonneg_right hθRatio hnR)
  · intro p hp
    have hpS:branchAlmostSuperlinear f s eps p.1 p.2:=(Finset.mem_filter.mp hp).2
    have hP: p.1 < p.2:=(hB p (Finset.mem_filter.mp hp).1).2.1
    obtain ⟨hSize,hTail⟩:=superlinear_tail_bound hP hpS
    have hζξ:ζ ≤ ξ/4:=min_le_right _ _
    have hSlo:k-ξ ≤ s-eps:=by unfold s eps;linarith only [hζξ,hξ]
    refine ⟨(mul_le_mul_of_nonneg_right hSlo (sub_nonneg.mpr hP.le)).trans hSize,?_⟩
    intro x hx
    have H:=hTail x hx
    have H1:s*(p.2-x) ≤ k*(p.2-x):=mul_le_mul_of_nonneg_right hs.le (sub_nonneg.mpr hx.2)
    have H2:2*eps*(p.2-p.1) ≤ ξ*(p.2-p.1):=mul_le_mul_of_nonneg_right (by unfold eps;linarith only [hζξ,hξ]) (sub_nonneg.mpr hP.le)
    linarith only [H,H1,H2]
  · intro p hp
    have hpL:= (Finset.mem_sdiff.mp hp).1
    have hNot:¬branchAlmostSuperlinear f s eps p.1 p.2:=fun H=>(Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpL,H⟩)
    have hLin:=(hAlt p hpL).resolve_right hNot
    have hζξ:ζ ≤ ξ/4:=min_le_right _ _
    refine ⟨by unfold s eps at hLin;linarith only [hLin.1,hζξ,hξ],?_⟩
    intro x hx
    have H:=hLin.2 x hx
    exact H.trans (mul_le_mul_of_nonneg_right (by unfold eps;linarith only [hζξ,hξ]) (sub_nonneg.mpr (hB p hpL).2.1.le))

end
end R339.CSWZ

end

/-! ## R339.CSWZUniformHighGain -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology NNReal
noncomputable section
set_option maxHeartbeats 6000000

/-- CSWZ II Lemma 3.5(i), on genuine uniform reference trees, in
the positive chart. The density and direction constants are
uniform powers of the fine resolution. The explicit KT premise
is the previous current exponent, not the claimed improvement. -/
theorem actual_uniform_high_gain {B k m:ℕ}(hB:0 < B)(hk:0 < k)(hm:0 < m)
    {s η t:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hη:0 < η)(ht:k < t)(htD:t ≤ ((k+m:ℕ):ℝ))
    (hKT:PositiveKTFurst B k m s η):
    ∃ε ρ:ℝ,0 < ε∧0 < ρ∧∃J:ℕ,∀j ≥ J,
      ∀U:Finset (Param (k+m)),GridPoints (baseScale B j) U→CubeUniform B j U→
        (∀p∈U,∀i,0 ≤ p i∧p i < 1)→
        (∀i ≤ j,(k:ℝ)*(i:ℝ)-ε*(j:ℝ) ≤ cubeBranchLog B U i)→
        (t-ε)*(j:ℝ) ≤ cubeBranchLog B U j→
      DenseFurstGain B k m j U s ((baseScale B j)^(-ε)) (((k:ℝ)-η+ρ)*(j:ℝ)):=by
  let D:ℝ≥0:=(k+m:ℕ)
  let θ:=1-(t-k)/(2*((D:ℝ)-k))
  have hkR:0 < (k:ℝ):=by exact_mod_cast hk
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hD:0 < (D:ℝ)-(k:ℝ):=by unfold D;push_cast;linarith only [hmR]
  have hθ:θ < 1:=by unfold θ;linarith only [div_pos (sub_pos.mpr ht) (show 0 < 2*((D:ℝ)-k) by positivity)]
  let G:=η*(1-θ)
  have hG:0 < G:=mul_pos hη (sub_pos.mpr hθ)
  let r:=G/16
  have hr:0 < r:=by unfold r;positivity
  obtain ⟨A,ξ,hA,hAr,hξ,hξr,Jlocal,hLocal⟩:=actual_uniform_local_branch_gains hB hk hm hs hs1 hr hKT
  obtain ⟨hθ0,hθ1,e0,τ,he0,hτ,JD,hDec⟩:=
    actual_high_branch_decomposition D hkR ht (by simpa [D] using htD) hξ
  obtain ⟨Jmax,hJmax⟩:=exists_nat_gt (2/τ+1)
  obtain ⟨JB,hBud⟩:=actual_branch_schedule_budget hB k m Jmax Jlocal hA hτ hr
  let ε:=min e0 (A*τ/2)
  have hε:0 < ε:=lt_min he0 (by positivity)
  refine ⟨ε,G/2,hε,by positivity,max JD JB,?_⟩
  intro j hj U hUg hU hHalf hLow hSize
  let f:=branchLine (clampBranch j (cubeBranchLog B U))
  have Hf:=actual_cube_branch_profile hB hUg hU hHalf
  have hf:∀i ≤ j,f (i:ℝ)=cubeBranchLog B U i:=Hf.2.2.2.1
  have hMon:Monotone f:=Hf.1
  have hL:LipschitzWith D f:=Hf.2.1
  have hf0:f 0=0:=Hf.2.2.1
  have hF:∀x∈Icc (0:ℝ) (j:ℝ),(k:ℝ)*x-e0*(j:ℝ) ≤ f x:=by
    simpa only [f,sub_eq_add_neg,neg_mul] using finite_branchLine_affine_lower j (cubeBranchLog B U) (k:ℝ) (-e0*(j:ℝ))
      (fun i hi=>by have H:=hLow i hi;have HE:=mul_le_mul_of_nonneg_right (show ε ≤ e0 from min_le_left _ _) (Nat.cast_nonneg (α:=ℝ) j);linarith only [H,HE])
  have hFj:(t-e0)*(j:ℝ) ≤ f j:=by
    rw [hf j le_rfl]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (show ε ≤ e0 from min_le_left _ _) t) (Nat.cast_nonneg _)).trans hSize
  obtain ⟨hj0,hDecJ⟩:=hDec j ((le_max_left _ _).trans hj)
  obtain ⟨L,S,hS,hRep,hDis,hW,hLen,hSL,hSuper,hNear⟩:=hDecJ f hL hf0 hF hFj
  have hJR:0 < (j:ℝ):=by exact_mod_cast hj0
  have hBounds:∀p∈L,0 ≤ p.1∧p.1 ≤ p.2∧p.2 ≤ (j:ℝ):=by
    intro p hp
    obtain ⟨a,b,hab,hb,rfl⟩:=hRep p hp
    exact ⟨by positivity,by change (a:ℝ)≤(b:ℝ);exact_mod_cast hab.le,by change (b:ℝ)≤(j:ℝ);exact_mod_cast hb⟩
  have hCount:2*L.card+1 ≤ Jmax:=by
    have H:=branch_block_count hJR hτ L hBounds hDis hW
    have H0:2/τ=2*(1/τ):=by ring
    rw [H0] at hJmax
    have HR:2*(L.card:ℝ)+1≤(Jmax:ℝ):=by linarith only [H,hJmax]
    exact_mod_cast HR

  let C:=(baseScale B j)^(-(A*τ/2))
  let Cmax:=(baseScale B j)^(-(A*τ))
  have HB:=hBud j ((le_max_right _ _).trans hj)
  let e:=ξ+A+r
  let g:=fun p:ℝ×ℝ=>if p∈S then ((k:ℝ)-e-η)*(p.2-p.1) else ((k:ℝ)-e)*(p.2-p.1)
  have hLG:∀a b:ℕ,realBranchCell (a,b)∈L→∀q∈cubeParent B a U,
      DenseFurstGain B k m (b-a) (uniformZoomLevel B a (b-a) U q) s Cmax (g (realBranchCell (a,b))):=by
    intro a b hp q hq
    let p:=realBranchCell (a,b)
    have hRep':a < b ∧ b ≤ j:=by
      obtain ⟨a',b',ha',hb',hEq⟩:=hRep p hp
      have HA:(a:ℝ)=a':=congrArg Prod.fst hEq
      have HB:(b:ℝ)=b':=congrArg Prod.snd hEq
      have ea:a=a':=by exact_mod_cast HA
      have eb:b=b':=by exact_mod_cast HB
      simpa only [ea,eb] using And.intro ha' hb'
    have hWidth:((b-a:ℕ):ℝ)=(b:ℝ)-(a:ℝ):=Nat.cast_sub hRep'.1.le
    have hWide:τ*(j:ℝ) ≤ ((b-a:ℕ):ℝ):=by rw [hWidth];exact hW p hp
    obtain ⟨hJ,hCA⟩:=HB.2.2.2 (b-a) hWide
    have HR:=actual_zoom_local_branch_gains hB hRep'.1 hRep'.2 hUg hU f hf hLocal hJ (Real.rpow_pos_of_pos (baseScale_pos B j) _) hCA hq
    by_cases hs:p∈S
    · have HF:=hSuper p hs
      have HG:=HR.1 HF.2
      apply denseGain_mono_exponent hB _ HG
      change (if p∈S then _ else _) ≤ _
      rw [if_pos hs]
      have H:((k:ℝ)-ξ)*((b:ℝ)-(a:ℝ)) ≤ f b-f a:=HF.1
      unfold e realBranchCell
      nlinarith only [H]
    · have H:=hNear p (Finset.mem_sdiff.mpr ⟨hp,hs⟩)
      let t0:=branchSlope f (a:ℝ) (b:ℝ)
      have ht0:t0∈Icc (0:ℝ) ((k+m:ℕ):ℝ):=branchSlope_mem_range hMon hL (show (a:ℝ)<(b:ℝ) by exact_mod_cast hRep'.1)
      have H1: (k:ℝ)-ξ ≤ min t0 (k:ℝ):=le_min H.1 (by linarith only [hξ])
      have HG:=HR.2 t0 ht0 H.2
      apply denseGain_mono_exponent hB _ HG
      change (if p∈S then _ else _) ≤ _
      rw [if_neg hs]
      have H2:(k:ℝ)-e ≤ min t0 (k:ℝ)-r:=by unfold e;linarith only [H1,hA]
      exact mul_le_mul_of_nonneg_right H2 (sub_nonneg.mpr (show (a:ℝ)≤(b:ℝ) by exact_mod_cast hRep'.1.le))
  have hBox:∀p∈U,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  have HG:=actual_denseGain_interval_family hB U hUg hU hBox s C Cmax HB.1 L g hRep hDis hCount HB.2.1 hLG
  have Hsum:=actual_high_gain_sum (e:=e) (η:=η) (θ:=θ) (ξ:=ξ) hJR.le hkR.le (by unfold e;positivity) hη.le
    L S hS g hBounds hDis hLen hSL
    (fun p hp=>by simp [g,hp])
    (fun p hp=>by simp [g,(Finset.mem_sdiff.mp hp).2])
  have hSlack:e+(k:ℝ)*ξ+r ≤ G/2:=by
    have H1:ξ+(k:ℝ)*ξ ≤ r:=by
      have H:=mul_nonneg hξ.le (show 0 ≤ ((k+m:ℕ):ℝ) by positivity)
      nlinarith only [hξr,H]
    unfold e r at *
    linarith only [H1,hAr,hG]
  have hE:((k:ℝ)-η+G/2)*(j:ℝ) ≤ (∑p∈L,g p)-(Jmax:ℝ)*(Real.log (furstProductLoss k m ((B*j+2)*(k+m+k*m)))/macroLog B):=by
    have H:=HB.2.2.1
    have H1:((k:ℝ)-η+G/2) ≤ (k:ℝ)-e-η*θ-(k:ℝ)*ξ-r:=by unfold G at hSlack ⊢;nlinarith only [hSlack]
    have H2:=mul_le_mul_of_nonneg_right H1 hJR.le
    calc
      _≤((k:ℝ)-e-η*θ-(k:ℝ)*ξ-r)*(j:ℝ):=H2
      _=((k:ℝ)-e-η*θ-(k:ℝ)*ξ)*(j:ℝ)-r*(j:ℝ):=by ring
      _≤(∑p∈L,g p)-r*(j:ℝ):=sub_le_sub_right Hsum _
      _≤_:=sub_le_sub_left H _
  have HH:=denseGain_mono_exponent hB hE HG
  exact denseGain_mono_constant (Real.rpow_le_rpow_of_exponent_ge (baseScale_pos B j) (dyScale_le_one _) (by unfold ε;linarith only [min_le_right e0 (A*τ/2)])) HH
end
end R339.CSWZ

end

/-! ## R339.CSWZUniformHighGainAllB -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology NNReal
noncomputable section
set_option maxHeartbeats 6000000

theorem actual_uniform_high_gain_allB {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η t:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hη:0 < η)(ht:k < t)(htD:t ≤ ((k+m:ℕ):ℝ))
    (hKT:PositiveKTFurst 1 k m s η):
    ∃ε ρ:ℝ,0 < ε∧0 < ρ∧∀B:ℕ,0 < B→∃J:ℕ,∀j ≥ J,
      ∀U:Finset (Param (k+m)),GridPoints (baseScale B j) U→CubeUniform B j U→
        (∀p∈U,∀i,0 ≤ p i∧p i < 1)→
        (∀i ≤ j,(k:ℝ)*(i:ℝ)-ε*(j:ℝ) ≤ cubeBranchLog B U i)→
        (t-ε)*(j:ℝ) ≤ cubeBranchLog B U j→
      DenseFurstGain B k m j U s ((baseScale B j)^(-ε)) (((k:ℝ)-η+ρ)*(j:ℝ)):=by
  let D:ℝ≥0:=(k+m:ℕ)
  let θ:=1-(t-k)/(2*((D:ℝ)-k))
  have hkR:0 < (k:ℝ):=by exact_mod_cast hk
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hD:0 < (D:ℝ)-(k:ℝ):=by unfold D;push_cast;linarith only [hmR]
  have hθ:θ < 1:=by unfold θ;linarith only [div_pos (sub_pos.mpr ht) (show 0 < 2*((D:ℝ)-k) by positivity)]
  let G:=η*(1-θ)
  have hG:0 < G:=mul_pos hη (sub_pos.mpr hθ)
  let r:=G/16
  have hr:0 < r:=by unfold r;positivity
  obtain ⟨A,ξ,hA,hAr,hξ,hξr,hLocalAll⟩:=actual_uniform_local_branch_gains_allB hk hm hs hs1 hr hKT
  obtain ⟨hθ0,hθ1,e0,τ,he0,hτ,JD,hDec⟩:=
    actual_high_branch_decomposition D hkR ht (by simpa [D] using htD) hξ
  obtain ⟨Jmax,hJmax⟩:=exists_nat_gt (2/τ+1)
  let ε:=min e0 (A*τ/2)
  have hε:0 < ε:=lt_min he0 (by positivity)
  refine ⟨ε,G/2,hε,by positivity,?_⟩
  intro B hB
  obtain ⟨Jlocal,hLocal⟩:=hLocalAll B hB
  obtain ⟨JB,hBud⟩:=actual_branch_schedule_budget hB k m Jmax Jlocal hA hτ hr
  refine ⟨max JD JB,?_⟩
  intro j hj U hUg hU hHalf hLow hSize
  let f:=branchLine (clampBranch j (cubeBranchLog B U))
  have Hf:=actual_cube_branch_profile hB hUg hU hHalf
  have hf:∀i ≤ j,f (i:ℝ)=cubeBranchLog B U i:=Hf.2.2.2.1
  have hMon:Monotone f:=Hf.1
  have hL:LipschitzWith D f:=Hf.2.1
  have hf0:f 0=0:=Hf.2.2.1
  have hF:∀x∈Icc (0:ℝ) (j:ℝ),(k:ℝ)*x-e0*(j:ℝ) ≤ f x:=by
    simpa only [f,sub_eq_add_neg,neg_mul] using finite_branchLine_affine_lower j (cubeBranchLog B U) (k:ℝ) (-e0*(j:ℝ))
      (fun i hi=>by have H:=hLow i hi;have HE:=mul_le_mul_of_nonneg_right (show ε ≤ e0 from min_le_left _ _) (Nat.cast_nonneg (α:=ℝ) j);linarith only [H,HE])
  have hFj:(t-e0)*(j:ℝ) ≤ f j:=by
    rw [hf j le_rfl]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (show ε ≤ e0 from min_le_left _ _) t) (Nat.cast_nonneg _)).trans hSize
  obtain ⟨hj0,hDecJ⟩:=hDec j ((le_max_left _ _).trans hj)
  obtain ⟨L,S,hS,hRep,hDis,hW,hLen,hSL,hSuper,hNear⟩:=hDecJ f hL hf0 hF hFj
  have hJR:0 < (j:ℝ):=by exact_mod_cast hj0
  have hBounds:∀p∈L,0 ≤ p.1∧p.1 ≤ p.2∧p.2 ≤ (j:ℝ):=by
    intro p hp
    obtain ⟨a,b,hab,hb,rfl⟩:=hRep p hp
    exact ⟨by positivity,by change (a:ℝ)≤(b:ℝ);exact_mod_cast hab.le,by change (b:ℝ)≤(j:ℝ);exact_mod_cast hb⟩
  have hCount:2*L.card+1 ≤ Jmax:=by
    have H:=branch_block_count hJR hτ L hBounds hDis hW
    have H0:2/τ=2*(1/τ):=by ring
    rw [H0] at hJmax
    have HR:2*(L.card:ℝ)+1≤(Jmax:ℝ):=by linarith only [H,hJmax]
    exact_mod_cast HR

  let C:=(baseScale B j)^(-(A*τ/2))
  let Cmax:=(baseScale B j)^(-(A*τ))
  have HB:=hBud j ((le_max_right _ _).trans hj)
  let e:=ξ+A+r
  let g:=fun p:ℝ×ℝ=>if p∈S then ((k:ℝ)-e-η)*(p.2-p.1) else ((k:ℝ)-e)*(p.2-p.1)
  have hLG:∀a b:ℕ,realBranchCell (a,b)∈L→∀q∈cubeParent B a U,
      DenseFurstGain B k m (b-a) (uniformZoomLevel B a (b-a) U q) s Cmax (g (realBranchCell (a,b))):=by
    intro a b hp q hq
    let p:=realBranchCell (a,b)
    have hRep':a < b ∧ b ≤ j:=by
      obtain ⟨a',b',ha',hb',hEq⟩:=hRep p hp
      have HA:(a:ℝ)=a':=congrArg Prod.fst hEq
      have HB:(b:ℝ)=b':=congrArg Prod.snd hEq
      have ea:a=a':=by exact_mod_cast HA
      have eb:b=b':=by exact_mod_cast HB
      simpa only [ea,eb] using And.intro ha' hb'
    have hWidth:((b-a:ℕ):ℝ)=(b:ℝ)-(a:ℝ):=Nat.cast_sub hRep'.1.le
    have hWide:τ*(j:ℝ) ≤ ((b-a:ℕ):ℝ):=by rw [hWidth];exact hW p hp
    obtain ⟨hJ,hCA⟩:=HB.2.2.2 (b-a) hWide
    have HR:=actual_zoom_local_branch_gains hB hRep'.1 hRep'.2 hUg hU f hf hLocal hJ (Real.rpow_pos_of_pos (baseScale_pos B j) _) hCA hq
    by_cases hs:p∈S
    · have HF:=hSuper p hs
      have HG:=HR.1 HF.2
      apply denseGain_mono_exponent hB _ HG
      change (if p∈S then _ else _) ≤ _
      rw [if_pos hs]
      have H:((k:ℝ)-ξ)*((b:ℝ)-(a:ℝ)) ≤ f b-f a:=HF.1
      unfold e realBranchCell
      nlinarith only [H]
    · have H:=hNear p (Finset.mem_sdiff.mpr ⟨hp,hs⟩)
      let t0:=branchSlope f (a:ℝ) (b:ℝ)
      have ht0:t0∈Icc (0:ℝ) ((k+m:ℕ):ℝ):=branchSlope_mem_range hMon hL (show (a:ℝ)<(b:ℝ) by exact_mod_cast hRep'.1)
      have H1: (k:ℝ)-ξ ≤ min t0 (k:ℝ):=le_min H.1 (by linarith only [hξ])
      have HG:=HR.2 t0 ht0 H.2
      apply denseGain_mono_exponent hB _ HG
      change (if p∈S then _ else _) ≤ _
      rw [if_neg hs]
      have H2:(k:ℝ)-e ≤ min t0 (k:ℝ)-r:=by unfold e;linarith only [H1,hA]
      exact mul_le_mul_of_nonneg_right H2 (sub_nonneg.mpr (show (a:ℝ)≤(b:ℝ) by exact_mod_cast hRep'.1.le))
  have hBox:∀p∈U,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  have HG:=actual_denseGain_interval_family hB U hUg hU hBox s C Cmax HB.1 L g hRep hDis hCount HB.2.1 hLG
  have Hsum:=actual_high_gain_sum (e:=e) (η:=η) (θ:=θ) (ξ:=ξ) hJR.le hkR.le (by unfold e;positivity) hη.le
    L S hS g hBounds hDis hLen hSL
    (fun p hp=>by simp [g,hp])
    (fun p hp=>by simp [g,(Finset.mem_sdiff.mp hp).2])
  have hSlack:e+(k:ℝ)*ξ+r ≤ G/2:=by
    have H1:ξ+(k:ℝ)*ξ ≤ r:=by
      have H:=mul_nonneg hξ.le (show 0 ≤ ((k+m:ℕ):ℝ) by positivity)
      nlinarith only [hξr,H]
    unfold e r at *
    linarith only [H1,hAr,hG]
  have hE:((k:ℝ)-η+G/2)*(j:ℝ) ≤ (∑p∈L,g p)-(Jmax:ℝ)*(Real.log (furstProductLoss k m ((B*j+2)*(k+m+k*m)))/macroLog B):=by
    have H:=HB.2.2.1
    have H1:((k:ℝ)-η+G/2) ≤ (k:ℝ)-e-η*θ-(k:ℝ)*ξ-r:=by unfold G at hSlack ⊢;nlinarith only [hSlack]
    have H2:=mul_le_mul_of_nonneg_right H1 hJR.le
    calc
      _≤((k:ℝ)-e-η*θ-(k:ℝ)*ξ-r)*(j:ℝ):=H2
      _=((k:ℝ)-e-η*θ-(k:ℝ)*ξ)*(j:ℝ)-r*(j:ℝ):=by ring
      _≤(∑p∈L,g p)-r*(j:ℝ):=sub_le_sub_right Hsum _
      _≤_:=sub_le_sub_left H _
  have HH:=denseGain_mono_exponent hB hE HG
  exact denseGain_mono_constant (Real.rpow_le_rpow_of_exponent_ge (baseScale_pos B j) (dyScale_le_one _) (by unfold ε;linarith only [min_le_right e0 (A*τ/2)])) HH
end
end R339.CSWZ

end

/-! ## R339.CSWZTreeDescendantUniform -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def NestedMaps {I A:Type*}(Z:ℕ→I→A):Prop:=
  ∀h j:ℕ,h≤j→∀x y:I,Z j x=Z j y→Z h x=Z h y

def descSet {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(h j:ℕ)(y:A):Finset A:=
  (fiberSet J (Z h) y).image (Z j)

lemma descSet_subset {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(h j:ℕ)(y:A):
    descSet J Z h j y⊆J.image (Z j):=Finset.image_subset_image (Finset.filter_subset _ _)

lemma descSet_nonempty {I A:Type*}{J:Finset I}{Z:ℕ→I→A}{h j:ℕ}{y:A}(hy:y∈J.image (Z h)):
    (descSet J Z h j y).Nonempty:=Finset.Nonempty.image (Finset.card_pos.mp (fiberSet_pos J (Z h) hy)) (Z j)

lemma nested_fiber_subset {I A:Type*}{J:Finset I}{Z:ℕ→I→A}(hZ:NestedMaps Z){h j:ℕ}(hij:h≤j){y z:A}
    (hz:z∈descSet J Z h j y):fiberSet J (Z j) z⊆fiberSet J (Z h) y:=by
  obtain ⟨x,hx,hxz⟩:=Finset.mem_image.mp hz
  obtain ⟨hxJ,hxy⟩:=Finset.mem_filter.mp hx
  intro a ha
  obtain ⟨haJ,haz⟩:=Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨haJ,(hZ h j hij a x (haz.trans hxz.symm)).trans hxy⟩

lemma nested_fiber_card_sum {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(hZ:NestedMaps Z){h j:ℕ}(hij:h≤j)(y:A):
    (fiberSet J (Z h) y).card=∑z∈descSet J Z h j y,(fiberSet J (Z j) z).card:=by
  rw [Finset.card_eq_sum_card_fiberwise (f:=Z j) (t:=descSet J Z h j y) (fun x hx=>Finset.mem_image_of_mem _ hx)]
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  apply Finset.Subset.antisymm
  · intro a ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,(Finset.mem_filter.mp ha).2⟩
  · intro a ha
    exact Finset.mem_filter.mpr ⟨nested_fiber_subset hZ hij hz ha,(Finset.mem_filter.mp ha).2⟩

lemma nested_descendant_disjoint {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(hZ:NestedMaps Z){j n:ℕ}(hjn:j≤n)
    {z z':A}(hne:z≠z'):Disjoint (descSet J Z j n z) (descSet J Z j n z'):=by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨x,hx,hxa⟩:=Finset.mem_image.mp ha
  obtain ⟨y,hy,hya⟩:=Finset.mem_image.mp hb
  exact hne ((Finset.mem_filter.mp hx).2.symm.trans ((hZ j n hjn x y (hxa.trans hya.symm)).trans (Finset.mem_filter.mp hy).2))

lemma nested_descendant_partition {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(hZ:NestedMaps Z){h j n:ℕ}(hij:h≤j)(hjn:j≤n)
    (y:A):descSet J Z h n y=(descSet J Z h j y).biUnion (descSet J Z j n):=by
  ext a
  constructor
  · intro ha
    obtain ⟨x,hx,hxa⟩:=Finset.mem_image.mp ha
    exact Finset.mem_biUnion.mpr ⟨Z j x,Finset.mem_image_of_mem _ hx,Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,rfl⟩,hxa⟩⟩
  · intro ha
    obtain ⟨z,hz,ha⟩:=Finset.mem_biUnion.mp ha
    obtain ⟨x,hx,hxa⟩:=Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨x,nested_fiber_subset hZ hij hz hx,hxa⟩

lemma nested_descendant_sum {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(hZ:NestedMaps Z){h j n:ℕ}(hij:h≤j)(hjn:j≤n)(y:A):
    (descSet J Z h n y).card=∑z∈descSet J Z h j y,(descSet J Z j n z).card:=by
  rw [nested_descendant_partition J Z hZ hij hjn,Finset.card_biUnion]
  intro a ha b hb hne
  exact nested_descendant_disjoint J Z hZ hjn hne

/-- Actual nested descendant counts become comparable when all
occupied fibers at the two ends are comparable. The factor is K²,
with no assumed uniform tree or abstract descendant number. -/
theorem nested_descendants_comparable {I A:Type*}(J:Finset I)(hJ:J.Nonempty)(Z:ℕ→I→A)(hZ:NestedMaps Z)
    {h j:ℕ}(hij:h≤j){K:ℝ}(hK:1≤K)
    (hh:∀a∈J.image (Z h),∀b∈J.image (Z h),(fiberSet J (Z h) a).card≤K*(fiberSet J (Z h) b).card)
    (hj:∀a∈J.image (Z j),∀b∈J.image (Z j),(fiberSet J (Z j) a).card≤K*(fiberSet J (Z j) b).card)
    {y z:A}(hy:y∈J.image (Z h))(hz:z∈J.image (Z h)):
    (descSet J Z h j y).card≤K^2*(descSet J Z h j z).card:=by
  obtain ⟨b,hb,hMin⟩:=Finset.exists_min_image (J.image (Z j)) (fun b=>(fiberSet J (Z j) b).card) (hJ.image _)
  let c:ℝ:=(fiberSet J (Z j) b).card
  have hc:0<c:=by unfold c;exact_mod_cast fiberSet_pos J (Z j) hb
  have hLow:∀a:A,(descSet J Z h j a).card*c≤(fiberSet J (Z h) a).card:=by
    intro a
    rw [nested_fiber_card_sum J Z hZ hij,Nat.cast_sum]
    calc
      _=∑v∈descSet J Z h j a,c:=by simp
      _≤_:=Finset.sum_le_sum fun v hv=>by unfold c;exact_mod_cast hMin v (descSet_subset J Z h j a hv)
  have hUp:∀a:A,(fiberSet J (Z h) a).card≤K*c*(descSet J Z h j a).card:=by
    intro a
    rw [nested_fiber_card_sum J Z hZ hij,Nat.cast_sum]
    calc
      _≤∑v∈descSet J Z h j a,K*c:=Finset.sum_le_sum fun v hv=>hj v (descSet_subset J Z h j a hv) b hb
      _=_:=by simp;ring
  apply le_of_mul_le_mul_right _ hc
  calc
    _≤_:=hLow y
    _≤K*(fiberSet J (Z h) z).card:=hh y hy z hz
    _≤K*(K*c*(descSet J Z h j z).card):=mul_le_mul_of_nonneg_left (hUp z) (by linarith)
    _=_:=by ring

end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual anisotropic graph-chart change of variables: the tangential
coordinates are unchanged; only the output graph offset is expanded. -/
def slabletMap {k m:ℕ}(Δ:ℝ)(θ0:Param (k*m))(b0:Param k)(p:Param (k+m)):Param (k+m):=
  Fin.addCases (fun i=>Δ⁻¹*(coordinateProjection θ0 p i-b0 i)) (fun j=>p (Fin.natAdd k j))

lemma slabletMap_left {k m:ℕ}(Δ:ℝ)(θ0:Param (k*m))(b0:Param k)(p:Param (k+m))(i:Fin k):
    slabletMap Δ θ0 b0 p (Fin.castAdd m i)=Δ⁻¹*(coordinateProjection θ0 p i-b0 i):=by simp [slabletMap]
lemma slabletMap_right {k m:ℕ}(Δ:ℝ)(θ0:Param (k*m))(b0:Param k)(p:Param (k+m))(j:Fin m):
    slabletMap Δ θ0 b0 p (Fin.natAdd k j)=p (Fin.natAdd k j):=by simp [slabletMap]

/-- Exact induced affine map on slope/intercept parameters, source
CSWZ II §3.8, expressed in our plus graph-offset convention. -/
theorem slabletProjection_exact {k m:ℕ}(Δ:ℝ)(θ θ0:Param (k*m))(b0:Param k)(p:Param (k+m)):
    coordinateProjection (Δ⁻¹ • (θ-θ0)) (slabletMap Δ θ0 b0 p)
      = Δ⁻¹ • (coordinateProjection θ p-b0):=by
  funext i
  unfold coordinateProjection
  rw [slabletMap_left]
  simp only [slabletMap_right,coordinateProjection,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,paramEntry]
  have H:(∑j:Fin m,Δ⁻¹*(θ (finProdFinEquiv (i,j))-θ0 (finProdFinEquiv (i,j)))*p (Fin.natAdd k j))=
      Δ⁻¹*((∑j:Fin m,θ (finProdFinEquiv (i,j))*p (Fin.natAdd k j))-
        (∑j:Fin m,θ0 (finProdFinEquiv (i,j))*p (Fin.natAdd k j))):=by
    rw [mul_sub,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- Normalize the slope multiplication only inside the sum.
  rw [H]
  ring

lemma slabletMap_injective {k m:ℕ}{Δ:ℝ}(hΔ:0<Δ)(θ:Param (k*m))(b:Param k):
    Function.Injective (slabletMap Δ θ b):=by
  intro p q he
  have hRight:∀j:Fin m,p (Fin.natAdd k j)=q (Fin.natAdd k j):=by
    intro j
    simpa only [slabletMap_right] using congrFun he (Fin.natAdd k j)
  funext i
  refine Fin.addCases (fun a=>?_) (fun a=>hRight a) i
  have H:=congrFun he (Fin.castAdd m a)
  rw [slabletMap_left,slabletMap_left] at H
  have H':coordinateProjection θ p a-b a=coordinateProjection θ q a-b a:=(mul_left_cancel₀ (inv_ne_zero hΔ.ne')) H
  unfold coordinateProjection at H'
  simp_rw [hRight] at H'
  linarith only [H']

/-- Exact fine lattice translation and magnification. Both scale and
cell labels are actual integers, not an approximate overlap model. -/
def slabletGridShift {d:ℕ}(j n:ℕ)(g u:Lattice d):Lattice d:=
  fun i=>g i-(2:ℤ)^(j-n)*u i

lemma gridCenter_slabletShift {d j n:ℕ}(hn:n≤j)(g u:Lattice d):
    gridCenter (dyScale (j-n)) (slabletGridShift j n g u)=
      (dyScale n)⁻¹ • (gridCenter (dyScale j) g-gridCenter (dyScale n) u):=by
  have hΔ:=dyScale_pos n
  have hScale:dyScale j=dyScale n*dyScale (j-n):=by rw [←dyScale_mul,Nat.add_sub_of_le hn]
  have hK:(2:ℝ)^(j-n)*dyScale (j-n)=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  funext i
  unfold slabletGridShift gridCenter
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  push_cast
  rw [hScale,show ((g i:ℝ)-(2:ℝ)^(j-n)*(u i:ℝ))*dyScale (j-n)=(g i:ℝ)*dyScale (j-n)-(u i:ℝ)*((2:ℝ)^(j-n)*dyScale (j-n)) by ring,hK,mul_one]
  field_simp [hΔ.ne'] <;> ring

lemma gridIndex_slabletShift {d j n:ℕ}(hn:n≤j)(x:Param d)(u:Lattice d):
    gridIndex (dyScale (j-n)) ((dyScale n)⁻¹ • (x-gridCenter (dyScale n) u))=
      slabletGridShift j n (gridIndex (dyScale j) x) u:=by
  have hΔ:=dyScale_pos n
  have hs:=dyScale_pos (j-n)
  have hδ:=dyScale_pos j
  have hScale:dyScale j=dyScale n*dyScale (j-n):=by rw [←dyScale_mul,Nat.add_sub_of_le hn]
  have hK:(2:ℝ)^(j-n)*dyScale (j-n)=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  funext i
  unfold gridIndex slabletGridShift gridCenter
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  have hI:((u i:ℝ)/dyScale (j-n))=(2:ℝ)^(j-n)*(u i:ℝ):=by
    apply (div_eq_iff hs.ne').mpr
    rw [show (2:ℝ)^(j-n)*(u i:ℝ)*dyScale (j-n)=(u i:ℝ)*((2:ℝ)^(j-n)*dyScale (j-n)) by ring,hK,mul_one]
  have hEq:(dyScale n)⁻¹*(x i-(u i:ℝ)*dyScale n)/dyScale (j-n)=x i/dyScale j-((2:ℤ)^(j-n)*u i:ℤ):=by
    calc
      _=x i/(dyScale n*dyScale (j-n))-(u i:ℝ)/dyScale (j-n):=by field_simp [hΔ.ne',hs.ne'] <;> ring
      _=_:=by rw [←hScale,hI];push_cast;rfl
  rw [hEq]
  exact Int.floor_sub_intCast _ _

/-- Every original fine incident affine-cell label transforms
exactly under the physical slablet coordinate map, with no added
neighbor multiplicity. -/
theorem slablet_affine_code_exact {k m j n:ℕ}(hn:n≤j)
    (p:Param (k+m))(g:Lattice (k*m))(F:AffineGridCode k m):
    affinePairCode (j-n) (slabletMap (dyScale n) (gridCenter (dyScale n) F.1) (gridCenter (dyScale n) F.2) p)
      (slabletGridShift j n g F.1)=
    (slabletGridShift j n g F.1,slabletGridShift j n (affinePairCode j p g).2 F.2):=by
  apply Prod.ext
  · rfl
  · change gridIndex (dyScale (j-n)) (coordinateProjection (gridCenter (dyScale (j-n)) (slabletGridShift j n g F.1))
      (slabletMap (dyScale n) (gridCenter (dyScale n) F.1) (gridCenter (dyScale n) F.2) p))=_
    rw [gridCenter_slabletShift hn,slabletProjection_exact,gridIndex_slabletShift hn]
    rfl

def coarseAffineForPair {k m:ℕ}(j n:ℕ)(z:Param (k+m)×Lattice (k*m)):AffineGridCode k m:=
  affineCodeParent j n (affinePairCode j z.1 z.2)

def slabletLocalPoint {k m:ℕ}(j n:ℕ)(z:Param (k+m)×Lattice (k*m)):Param (k+m):=
  let F:=coarseAffineForPair j n z
  slabletMap (dyScale n) (gridCenter (dyScale n) F.1) (gridCenter (dyScale n) F.2) z.1

/-- The level-zero label is the full slab. Positive levels use actual
dyadic cells of the anisotropically transformed original points. -/
def slabletTreeCode {k m:ℕ}(j n h:ℕ)(z:Param (k+m)×Lattice (k*m)):AffineGridCode k m×Lattice (k+m):=
  (coarseAffineForPair j n z,if h=0 then 0 else gridIndex (dyScale h) (slabletLocalPoint j n z))

lemma slabletTreeCode_nested {k m:ℕ}(j n:ℕ):
    NestedMaps (fun h=>slabletTreeCode (k:=k) (m:=m) j n h):=by
  intro h h' hh' z z' he
  have hF:coarseAffineForPair j n z=coarseAffineForPair j n z' :=congrArg (fun p:AffineGridCode k m×Lattice (k+m)=>p.1) he
  apply Prod.ext hF
  by_cases hh:h=0
  · simp [slabletTreeCode,hh]
  · have hh0:h'≠0:=by omega
    have hD:=congrArg Prod.snd he
    change (if h'=0 then 0 else gridIndex (dyScale h') (slabletLocalPoint j n z))=
      (if h'=0 then 0 else gridIndex (dyScale h') (slabletLocalPoint j n z')) at hD
    simp only [if_neg hh0] at hD
    change (if h=0 then 0 else gridIndex (dyScale h) (slabletLocalPoint j n z))=
      (if h=0 then 0 else gridIndex (dyScale h) (slabletLocalPoint j n z'))
    simp only [if_neg hh]
    apply gridCenter_injective (dyScale_pos h)
    change snap (dyScale h) (slabletLocalPoint j n z)=snap (dyScale h) (slabletLocalPoint j n z')
    rw [←snap_nested hh' (slabletLocalPoint j n z),←snap_nested hh' (slabletLocalPoint j n z')]
    have Hfine:snap (dyScale h') (slabletLocalPoint j n z)=snap (dyScale h') (slabletLocalPoint j n z'):=congrArg (gridCenter _) hD
    rw [Hfine]

end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletDoubleCount -/

@[expose] public section
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Image of the actual restricted incidence fiber. -/
def actualFiberImage {I A B:Type*}[DecidableEq A][DecidableEq B]
    (T:Finset I)(X:I→A)(Y:I→B)(a:A):Finset B:=
  (T.filter fun z=>X z=a).image Y

lemma actualFiberImage_mem {I A B:Type*}[DecidableEq A][DecidableEq B]
    {T:Finset I}{X:I→A}{Y:I→B}{a:A}{b:B}:
    b∈actualFiberImage T X Y a↔∃z∈T,X z=a∧Y z=b:=by
  simp only [actualFiberImage,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨x,⟨hx,hX⟩,hY⟩
    exact ⟨x,hx,hX,hY⟩
  · rintro ⟨x,hx,hX,hY⟩
    exact ⟨x,⟨hx,hX⟩,hY⟩

lemma actualFiberImage_nonempty {I A B:Type*}[DecidableEq A][DecidableEq B]
    {T:Finset I}{X:I→A}{Y:I→B}{a:A}(ha:a∈T.image X):
    (actualFiberImage T X Y a).Nonempty:=by
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
  exact ⟨Y z,actualFiberImage_mem.mpr ⟨z,hz,rfl,rfl⟩⟩

/-- Exact number of occupied pairs is a sum of actual restricted
image counts, rather than a count with incidence multiplicities. -/
lemma actual_pair_card_sum {I A B:Type*}[DecidableEq A][DecidableEq B]
    (T:Finset I)(X:I→A)(Y:I→B):
    (T.image fun z=>(X z,Y z)).card=∑a∈T.image X,(actualFiberImage T X Y a).card:=by
  let R:=T.image fun z=>(X z,Y z)
  let A0:=T.image X
  have hR:∀z∈R,z.1∈A0:=by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem _ hx
  have hEq:R.card=∑a∈A0,(R.filter fun z=>z.1=a).card:=Finset.card_eq_sum_card_fiberwise hR
  rw [hEq]
  apply Finset.sum_congr rfl
  intro a ha
  have H:R.filter (fun z=>z.1=a)=(actualFiberImage T X Y a).image (fun b=>(a,b)):=by
    ext z
    constructor
    · intro hz
      obtain ⟨hzR,hza⟩:=Finset.mem_filter.mp hz
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hzR
      exact Finset.mem_image.mpr ⟨Y x,actualFiberImage_mem.mpr ⟨x,hx,hza,rfl⟩,Prod.ext hza.symm rfl⟩
    · intro hz
      obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨x,hx,hxa,hxb⟩:=actualFiberImage_mem.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,hx,Prod.ext hxa hxb⟩,rfl⟩
  rw [H,Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)]

lemma actual_pair_card_swap {I A B:Type*}[DecidableEq A][DecidableEq B]
    (T:Finset I)(X:I→A)(Y:I→B):
    (T.image fun z=>(X z,Y z)).card=(T.image fun z=>(Y z,X z)).card:=by
  have H:(T.image fun z=>(Y z,X z))=(T.image fun z=>(X z,Y z)).image Prod.swap:=by
    rw [Finset.image_image]
    rfl
  rw [H,Finset.card_image_of_injective _ Prod.swap_injective]

lemma actualFiberImage_union_bound {I A B C:Type*}[DecidableEq A][DecidableEq B][DecidableEq C]
    (T:Finset I)(X:I→A)(D:I→B)(F:I→C)(a:A)
    {H:ℝ}(hH:∀d∈actualFiberImage T X D a,
      ((actualFiberImage T (fun z=>(X z,D z)) F (a,d)).card:ℝ)≤H):
    ((actualFiberImage T X F a).card:ℝ)≤H*(actualFiberImage T X D a).card:=by
  let S:=actualFiberImage T X D a
  let R:=fun d=>actualFiberImage T (fun z=>(X z,D z)) F (a,d)
  have hSub:actualFiberImage T X F a⊆S.biUnion R:=by
    intro c hc
    obtain ⟨z,hz,hxa,hfc⟩:=actualFiberImage_mem.mp hc
    exact Finset.mem_biUnion.mpr ⟨D z,actualFiberImage_mem.mpr ⟨z,hz,hxa,rfl⟩,
      actualFiberImage_mem.mpr ⟨z,hz,Prod.ext hxa rfl,hfc⟩⟩
  calc
    _≤((S.biUnion R).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    _≤∑d∈S,((R d).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
    _≤∑_d∈S,H:=Finset.sum_le_sum hH
    _=_:=by simp [nsmul_eq_mul,mul_comm,S]

/-- Actual popular fine affine cell estimate, after joint fiber
regularization. The only geometric input is the finite multiplicity
of affine cells for a slablet-direction pair; the actual scalar
gain is supplied independently by the sparse-size theorem. -/
theorem actual_popular_slablet_bound {I A B C:Type*}[DecidableEq A][DecidableEq B][DecidableEq C]
    (T:Finset I)(hT:T.Nonempty)(X:I→A)(D:I→B)(F:I→C)
    {M K H L g:ℝ}(hM:0<M)(hK:0≤K)(hH:0≤H)(hL:0≤L)(hg:0<g)
    (hD:∀a∈T.image X,((actualFiberImage T X D a).card:ℝ)≤K*M)
    (hGeom:∀a∈T.image X,∀d∈actualFiberImage T X D a,
      ((actualFiberImage T (fun z=>(X z,D z)) F (a,d)).card:ℝ)≤H)
    (hGain:g*(T.image X).card*M≤(T.image F).card)
    (hComp:∀b∈T.image F,∀c∈T.image F,
      ((actualFiberImage T F X b).card:ℝ)≤L*(actualFiberImage T F X c).card):
    ∀b∈T.image F,((actualFiberImage T F X b).card:ℝ)≤L*H*K/g:=by
  have hTot:∑b∈T.image F,((actualFiberImage T F X b).card:ℝ)≤H*K*M*(T.image X).card:=by
    have hEq:(∑b∈T.image F,((actualFiberImage T F X b).card:ℝ))=∑a∈T.image X,((actualFiberImage T X F a).card:ℝ):=by
      exact_mod_cast ((actual_pair_card_sum T F X).symm.trans ((actual_pair_card_swap T F X).trans (actual_pair_card_sum T X F)))
    rw [hEq]
    calc
      _≤∑a∈T.image X,H*(actualFiberImage T X D a).card:=Finset.sum_le_sum (fun a ha=>actualFiberImage_union_bound T X D F a (hGeom a ha))
      _≤∑_a∈T.image X,H*(K*M):=Finset.sum_le_sum (fun a ha=>mul_le_mul_of_nonneg_left (hD a ha) hH)
      _=_:=by simp [nsmul_eq_mul];ring
  intro b hb
  let W:ℝ:=(actualFiberImage T F X b).card
  have hSum:((T.image F).card:ℝ)*W≤L*(∑c∈T.image F,((actualFiberImage T F X c).card:ℝ)):=by
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum fun c hc=>hComp b hb c hc)
  have hTop:((T.image F).card:ℝ)*W≤L*(H*K*M*(T.image X).card):=
    hSum.trans (mul_le_mul_of_nonneg_left hTot hL)
  have hW:0≤W:=by positivity
  have hX:0<((T.image X).card:ℝ):=by exact_mod_cast (hT.image X).card_pos
  have H2:=mul_le_mul_of_nonneg_right hGain hW
  have H3:(g*W)*(M*(T.image X).card)≤(L*H*K)*(M*(T.image X).card):=by
    calc
      _=(g*(T.image X).card*M)*W:=by ring
      _≤_:=H2.trans hTop
      _=_:=by ring
  exact (le_div_iff₀ hg).mpr (by have H4:=le_of_mul_le_mul_right H3 (mul_pos hM hX);nlinarith only [H4])

/-- A separate exact final incidence budget: no local affine cells
are counted as distinct merely because they arise from different
point buckets. Every overlap is paid by an actual receiver count. -/
theorem actual_sum_fiber_upper {I A B:Type*}[DecidableEq A][DecidableEq B]
    (T:Finset I)(X:I→A)(F:I→B){K:ℝ}
    (hK:∀b∈T.image F,((actualFiberImage T F X b).card:ℝ)≤K):
    (∑a∈T.image X,((actualFiberImage T X F a).card:ℝ))≤K*(T.image F).card:=by
  have hEq:(∑a∈T.image X,((actualFiberImage T X F a).card:ℝ))=∑b∈T.image F,((actualFiberImage T F X b).card:ℝ):=by
    exact_mod_cast ((actual_pair_card_sum T X F).symm.trans ((actual_pair_card_swap T X F).trans (actual_pair_card_sum T F X)))
  rw [hEq]
  calc
    _≤∑_b∈T.image F,K:=Finset.sum_le_sum hK
    _=_:=by simp [nsmul_eq_mul,mul_comm]
end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletPhysicalRecovery -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

lemma directionParent_gridIndex_exact {d j n:ℕ}(hn:n ≤ j)(x:Param d):
    directionParent j n (gridIndex (dyScale j) x)=gridIndex (dyScale n) x:=
  gridCenter_injective (dyScale_pos n) (snap_nested hn x)

lemma slabletLocalPoint_left_box {k m j n:ℕ}(hn:n ≤ j)
    (z:Param (k+m)×Lattice (k*m))(hP:z.1∈unitCube (k+m))(i:Fin k):
    |slabletLocalPoint j n z (Fin.castAdd m i)| ≤ (m:ℝ)+1:=by
  let F:=coarseAffineForPair j n z
  let θ:=gridCenter (dyScale j) z.2
  let φ:=gridCenter (dyScale n) F.1
  let b:=gridCenter (dyScale n) F.2
  have hφ:φ=snap (dyScale n) θ:=rfl
  have hb:b=snap (dyScale n) (coordinateProjection θ z.1):=by
    unfold b F coarseAffineForPair affineCodeParent affinePairCode
    dsimp only
    rw [directionParent_gridIndex_exact hn]
    rfl
  have hδ:=dyScale_pos n
  have hD:dist (coordinateProjection φ z.1) b ≤ ((m:ℝ)+1)*dyScale n:=by
    have H1:=projection_parameter_dist_unit φ θ z.1 hP
    have H2:dist φ θ ≤ dyScale n:=by rw [hφ,dist_comm];exact snap_dist hδ θ
    have H3:dist (coordinateProjection θ z.1) b ≤ dyScale n:=by rw [hb];exact snap_dist hδ _
    have H4:=dist_triangle (coordinateProjection φ z.1) (coordinateProjection θ z.1) b
    linarith only [H4,H1,H3,mul_le_mul_of_nonneg_left H2 (Nat.cast_nonneg (α:=ℝ) m)]
  change |slabletMap (dyScale n) φ b z.1 (Fin.castAdd m i)| ≤ _
  rw [slabletMap_left,abs_mul,abs_of_nonneg (inv_nonneg.mpr hδ.le)]
  have H:|coordinateProjection φ z.1 i-b i| ≤ ((m:ℝ)+1)*dyScale n:=
    (dist_le_pi_dist (coordinateProjection φ z.1) b i).trans hD
  calc
    _ ≤ (dyScale n)⁻¹*(((m:ℝ)+1)*dyScale n):=mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hδ.le)
    _=_:=by field_simp [hδ.ne']

lemma slabletLocalPoint_right_half {k m j n:ℕ}
    (z:Param (k+m)×Lattice (k*m))(hP:∀i,0 ≤ z.1 i∧z.1 i < 1)(i:Fin m):
    0 ≤ slabletLocalPoint j n z (Fin.natAdd k i)∧slabletLocalPoint j n z (Fin.natAdd k i) < 1:=by
  unfold slabletLocalPoint
  simpa only [slabletMap_right] using hP (Fin.natAdd k i)

/-- Actual anisotropic inverse Lipschitz estimate. It has a
dimension-only constant, although the forward map has a large
normal magnification. This gives geometric recovery of physical
point cells from slablet cells even when the original points
occupy a nonrectangular subset. -/
theorem slabletMap_inverse_dist {k m:ℕ}{Δ:ℝ}(hΔ:0 < Δ)(hΔ1:Δ ≤ 1)
    (θ:Param (k*m))(hθ:θ∈unitCube (k*m))(b:Param k)(p q:Param (k+m)):
    dist p q ≤ ((m:ℝ)+1)*dist (slabletMap Δ θ b p) (slabletMap Δ θ b q):=by
  let u:=slabletMap Δ θ b p
  let v:=slabletMap Δ θ b q
  let R:=dist u v
  have hR:0 ≤ R:=dist_nonneg
  have hRight:∀i:Fin m,|p (Fin.natAdd k i)-q (Fin.natAdd k i)| ≤ R:=by
    intro i
    have H:=dist_le_pi_dist u v (Fin.natAdd k i)
    unfold u v at H
    rwa [slabletMap_right,slabletMap_right,Real.dist_eq] at H
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  refine Fin.addCases (fun a=>?_) (fun a=>?_ ) i
  · rw [Real.dist_eq]
    have HE:p (Fin.castAdd m a)-q (Fin.castAdd m a)=
        Δ*(u (Fin.castAdd m a)-v (Fin.castAdd m a))-
          ∑l:Fin m,paramEntry θ a l*(p (Fin.natAdd k l)-q (Fin.natAdd k l)):=by
      unfold u v
      rw [slabletMap_left,slabletMap_left]
      unfold coordinateProjection
      have H:(∑l:Fin m,paramEntry θ a l*(p (Fin.natAdd k l)-q (Fin.natAdd k l)))=
          (∑l:Fin m,paramEntry θ a l*p (Fin.natAdd k l))-(∑l:Fin m,paramEntry θ a l*q (Fin.natAdd k l)):=by
        rw [←Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun l _=>by ring)
      rw [H]
      field_simp [hΔ.ne']
      ring
    rw [HE]
    have hLeft:|u (Fin.castAdd m a)-v (Fin.castAdd m a)| ≤ R:=dist_le_pi_dist u v _
    have hSum:|∑l:Fin m,paramEntry θ a l*(p (Fin.natAdd k l)-q (Fin.natAdd k l))| ≤ (m:ℝ)*R:=by
      calc
        _ ≤ ∑l:Fin m,|paramEntry θ a l*(p (Fin.natAdd k l)-q (Fin.natAdd k l))|:=Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑_l:Fin m,R:=Finset.sum_le_sum fun l _=>by
          unfold paramEntry
          rw [abs_mul,abs_of_nonneg (hθ (finProdFinEquiv (a,l))).1]
          exact (mul_le_mul_of_nonneg_left (hRight l) (hθ _).1).trans (mul_le_of_le_one_left hR (hθ _).2)
        _=_:=by simp [nsmul_eq_mul]
    have H1:|Δ*(u (Fin.castAdd m a)-v (Fin.castAdd m a))| ≤ R:=by
      rw [abs_mul,abs_of_pos hΔ]
      exact (mul_le_mul_of_nonneg_left hLeft hΔ.le).trans (mul_le_of_le_one_left hR hΔ1)
    exact (abs_sub _ _).trans (by linarith only [hSum,H1])
  · rw [Real.dist_eq]
    exact (hRight a).trans (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hR])

/-- Actual geometric fiber recovery at a fixed coarse affine slab.
Every occupied local dyadic cell determines at most fixed many
physical point cells, uniformly in all resolutions. -/
theorem actual_slablet_physical_cell_count {k m j n h:ℕ}
    (T:Finset (Param (k+m)×Lattice (k*m)))(F:AffineGridCode k m)
    (hT:∀z∈T,coarseAffineForPair j n z=F)
    (hF:gridCenter (dyScale n) F.1∈unitCube (k*m)):
    let X:=fun z:Param (k+m)×Lattice (k*m)=>gridIndex (dyScale h) (slabletLocalPoint (k:=k) (m:=m) j n z)
    let Y:=fun z:Param (k+m)×Lattice (k*m)=>gridIndex (dyScale h) z.1
    (T.image Y).card ≤ (2*m+5)^(k+m)*(T.image X).card:=by
  let X:=fun z:Param (k+m)×Lattice (k*m)=>gridIndex (dyScale h) (slabletLocalPoint (k:=k) (m:=m) j n z)
  let Y:=fun z:Param (k+m)×Lattice (k*m)=>gridIndex (dyScale h) z.1
  have hBound:∀a∈T.image X,(actualFiberImage T X Y a).card ≤ (2*m+5)^(k+m):=by
    intro a ha
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
    have hSub:actualFiberImage T X Y (X z)⊆gridNeighbors (m+2:ℕ) (Y z):=by
      intro y hy
      obtain ⟨z',hz',hX,rfl⟩:=actualFiberImage_mem.mp hy
      have HD:dist (slabletLocalPoint j n z') (slabletLocalPoint j n z) ≤ dyScale h:=
        same_gridIndex_dist_sharp (dyScale_pos h) hX
      have HF:dist (slabletLocalPoint j n z') (slabletLocalPoint j n z)=
          dist (slabletMap (dyScale n) (gridCenter (dyScale n) F.1) (gridCenter (dyScale n) F.2) z'.1)
            (slabletMap (dyScale n) (gridCenter (dyScale n) F.1) (gridCenter (dyScale n) F.2) z.1):=by
        unfold slabletLocalPoint
        rw [hT z' hz',hT z hz]
      rw [HF] at HD
      have H:dist z'.1 z.1 ≤ ((m+1:ℕ):ℝ)*dyScale h:=
        (slabletMap_inverse_dist (dyScale_pos n) (dyScale_le_one n) _ hF _ _ _).trans
          (by push_cast;exact mul_le_mul_of_nonneg_left HD (by positivity))
      exact gridNeighbors_mem (fun i=>by exact_mod_cast gridIndex_near (dyScale_pos h) _ _ (m+1) H i)
    have H:=Finset.card_le_card hSub
    rw [gridNeighbors_card (by positivity)] at H
    have HE:(2*((m+2:ℕ):ℤ)+1).toNat=2*m+5:=by omega
    rwa [HE] at H
  have hSub:T.image Y⊆(T.image X).biUnion (actualFiberImage T X Y):=by
    intro b hb
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hb
    exact Finset.mem_biUnion.mpr ⟨X z,Finset.mem_image_of_mem _ hz,actualFiberImage_mem.mpr ⟨z,hz,rfl,rfl⟩⟩
  calc
    _ ≤ ((T.image X).biUnion (actualFiberImage T X Y)).card:=Finset.card_le_card hSub
    _ ≤ ∑a∈T.image X,(actualFiberImage T X Y a).card:=Finset.card_biUnion_le
    _ ≤ ∑_a∈T.image X,(2*m+5)^(k+m):=Finset.sum_le_sum hBound
    _=_:=by simp [mul_comm,X]
end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletAffineNeighborhood -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Coarse parent labels commute with the exact slablet lattice
translation and dilation, even when some coefficients are negative. -/
lemma slabletShift_parent {d j n h:ℕ}(hn:n ≤ j)(hh:h ≤ j-n)(g u:Lattice d):
    directionParent (j-n) h (slabletGridShift j n g u)=
      slabletGridShift (n+h) n (directionParent j (n+h) g) u:=by
  unfold directionParent
  rw [gridCenter_slabletShift hn,←show n+h-n=h by omega,gridIndex_slabletShift (show n ≤ n+h by omega)]
  simp

lemma slabletShift_parent_strict {d j n:ℕ}(hn:n ≤ j)(g:Lattice d):
    StrictGridDirection (j-n) (slabletGridShift j n g (directionParent j n g)):=by
  intro i
  -- A normalized fine slope lies in the half-open unit cube.
  have hG:gridCenter (dyScale (j-n)) (slabletGridShift j n g (directionParent j n g)) i=
      (dyScale n)⁻¹*(gridCenter (dyScale j) g i-gridCenter (dyScale n) (directionParent j n g) i):=
    congrFun (gridCenter_slabletShift hn g (directionParent j n g)) i
  have hp:gridCenter (dyScale j) g∈gridCell (dyScale n) (directionParent j n g):=
    (gridCell_iff (dyScale_pos n) _ _).mpr rfl
  have hLo:0 ≤ gridCenter (dyScale j) g i-gridCenter (dyScale n) (directionParent j n g) i:=sub_nonneg.mpr (hp i).1
  have hHi:gridCenter (dyScale j) g i-gridCenter (dyScale n) (directionParent j n g) i < dyScale n:=by
    have H: gridCenter (dyScale j) g i < (((directionParent j n g i:ℤ):ℝ)+1)*dyScale n:=(hp i).2
    change gridCenter (dyScale j) g i-((directionParent j n g i:ℤ):ℝ)*dyScale n < dyScale n
    nlinarith only [H]
  rw [hG]
  exact ⟨mul_nonneg (inv_nonneg.mpr (dyScale_pos n).le) hLo,by
    have H:=mul_lt_mul_of_pos_left hHi (inv_pos.mpr (dyScale_pos n))
    rwa [inv_mul_cancel₀ (dyScale_pos n).ne'] at H⟩

/-- The affine-parent estimate needs only bounds on the tangential
coordinates (the normal/slablet coordinates need not be in [0,1]).
This is the exact geometric reason a fixed bounded anisotropic box
is permitted. -/
theorem affine_parent_near_right_unit {k m j n:ℕ}(hn:n ≤ j)(p:Param (k+m))
    (hp:∀i:Fin m,0 ≤ p (Fin.natAdd k i)∧p (Fin.natAdd k i) ≤ 1)
    (g:Lattice (k*m))(hg:StrictGridDirection j g):
    affineCodeParent j n (affinePairCode j p g)∈
      affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode n (snap (dyScale n) p) (directionParent j n g)):=by
  let θ:=gridCenter (dyScale j) g
  let φ:=gridCenter (dyScale n) (directionParent j n g)
  let q:=snap (dyScale n) p
  have hΔ:=dyScale_pos n
  have hθ:dist θ φ ≤ dyScale n:=snap_dist hΔ θ
  have hpq:dist p q ≤ dyScale n:=snap_dist hΔ p
  have hφ:φ∈unitCube (k*m):=strictGridDirection_unit (strictGridDirection_parent g hg)
  have H1:dist (coordinateProjection θ p) (coordinateProjection φ p) ≤ (m:ℝ)*dist θ φ:=by
    rw [projection_parts,projection_parts,dist_add_left]
    have H:normalL1 (rightCoord p:Param m) ≤ (m:ℝ):=by
      unfold normalL1 rightCoord
      calc
        _ ≤ ∑_i:Fin m,(1:ℝ):=Finset.sum_le_sum fun i _=>abs_le.mpr ⟨by linarith only [(hp i).1],(hp i).2⟩
        _=_:=by simp
    exact (slopeApply_dist θ φ (rightCoord p)).trans (mul_le_mul_of_nonneg_right H dist_nonneg)
  have H2:=coordinateProjection_dist_input hφ p q
  have hD:dist (coordinateProjection θ p) (coordinateProjection φ q) ≤ ((2*m+1:ℕ):ℝ)*dyScale n:=by
    have H:=dist_triangle (coordinateProjection θ p) (coordinateProjection φ p) (coordinateProjection φ q)
    have H1':=H1.trans (mul_le_mul_of_nonneg_left hθ (by positivity))
    have H2':=H2.trans (mul_le_mul_of_nonneg_left hpq (by positivity))
    push_cast
    linarith only [H,H1',H2']
  have hCode:=gridIndex_near hΔ _ _ (2*m+1) hD
  unfold affineCoarseNeighbors
  refine Finset.mem_image.mpr ⟨gridIndex (dyScale n) (coordinateProjection θ p),gridNeighbors_mem ?_,?_⟩
  · intro a
    exact_mod_cast hCode a
  · exact Prod.ext rfl (directionParent_gridIndex_exact hn _).symm

/-- Genuine positive normalized affine code for the original
incidence after anisotropic rescaling, before snapping its point. -/
def slabletFineAffine {k m:ℕ}(j n:ℕ)(z:Param (k+m)×Lattice (k*m)):AffineGridCode k m:=
  let F:=coarseAffineForPair j n z
  affinePairCode (j-n) (slabletLocalPoint j n z) (slabletGridShift j n z.2 F.1)

theorem slabletFineAffine_parent_exact {k m j n h:ℕ}(hn:n ≤ j)(hh:h ≤ j-n)(z:Param (k+m)×Lattice (k*m)):
    let F:=coarseAffineForPair j n z
    let Z:=affineCodeParent j (n+h) (affinePairCode j z.1 z.2)
    affineCodeParent (j-n) h (slabletFineAffine j n z)=
      (slabletGridShift (n+h) n Z.1 F.1,slabletGridShift (n+h) n Z.2 F.2):=by
  unfold slabletFineAffine slabletLocalPoint
  rw [slablet_affine_code_exact hn]
  unfold affineCodeParent
  exact Prod.ext (slabletShift_parent hn hh _ _) (slabletShift_parent hn hh _ _)

/-- An actual slablet cell and its normalized direction cell
determine the corresponding original fine affine ancestor up to
fixed dimensional multiplicity. Equivalently, the local affine
grid family lies in bounded slope-preserving neighborhoods of
the true original affine-cell images. -/
theorem slablet_parent_near {k m j n h:ℕ}(hn:n ≤ j)(hh:h ≤ j-n)
    (z:Param (k+m)×Lattice (k*m))(hp:z.1∈unitCube (k+m)):
    let F:=coarseAffineForPair j n z
    let X:=snap (dyScale h) (slabletLocalPoint j n z)
    let g:=directionParent (j-n) h (slabletGridShift j n z.2 F.1)
    affineCodeParent (j-n) h (slabletFineAffine j n z)∈
      affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode h X g):=by
  let F:=coarseAffineForPair j n z
  let g:=slabletGridShift j n z.2 F.1
  have hg:StrictGridDirection (j-n) g:=slabletShift_parent_strict hn z.2
  have hp':∀i:Fin m,0 ≤ slabletLocalPoint j n z (Fin.natAdd k i)∧
      slabletLocalPoint j n z (Fin.natAdd k i) ≤ 1:=by
    intro i
    unfold slabletLocalPoint
    simpa only [slabletMap_right] using hp (Fin.natAdd k i)
  exact affine_parent_near_right_unit hh (slabletLocalPoint j n z) hp' g hg
end
end R339.CSWZ

end

/-! ## R339.CSWZGoodDirectionFibers -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma slabletGridShift_inj {d:ℕ}(j n:ℕ)(u:Lattice d):
    Function.Injective (fun g:Lattice d=>slabletGridShift j n g u):=by
  intro x y h
  funext i
  have H:=congrFun h i
  change x i-(2:ℤ)^(j-n)*u i=y i-(2:ℤ)^(j-n)*u i at H
  omega

lemma affineGridMap_zoom_eq {d:ℕ}(n:ℕ)(u:Lattice d)(x:Param d):
    affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • gridCenter (dyScale n) u) x=
      (dyScale n)⁻¹ • (x-gridCenter (dyScale n) u):=by
  funext i
  unfold affineGridMap
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,neg_mul]
  ring

lemma slabletGridCell_image {d j n:ℕ}(hn:n ≤ j)(u g:Lattice d):
    affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • gridCenter (dyScale n) u) ''
      gridCell (dyScale j) g =
    gridCell (dyScale (j-n)) (slabletGridShift j n g u):=by
  let f:=affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • gridCenter (dyScale n) u)
  have hEq:∀x,gridIndex (dyScale (j-n)) (f x)=slabletGridShift j n (gridIndex (dyScale j) x) u:=by
    intro x
    unfold f
    rw [affineGridMap_zoom_eq,gridIndex_slabletShift hn]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply (gridCell_iff (dyScale_pos (j-n)) _ _).mpr
    rw [hEq,(gridCell_iff (dyScale_pos j) _ _).mp hx]
  · intro hy
    let x:=dyScale n • y+gridCenter (dyScale n) u
    have hxy:f x=y:=by
      unfold f
      rw [affineGridMap_zoom_eq]
      unfold x
      rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ (dyScale_pos n).ne',one_smul]
    refine ⟨x,(gridCell_iff (dyScale_pos j) _ _).mpr ?_,hxy⟩
    have H:slabletGridShift j n (gridIndex (dyScale j) x) u=slabletGridShift j n g u:=by
      rw [←hEq,hxy,(gridCell_iff (dyScale_pos (j-n)) _ _).mp hy]
    exact slabletGridShift_inj j n u H

lemma slabletGridUnion_image {d j n:ℕ}(hn:n ≤ j)(u:Lattice d)(T:Finset (Lattice d)):
    affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • gridCenter (dyScale n) u) ''
      indexedCellUnion (gridCell (dyScale j)) T =
    indexedCellUnion (gridCell (dyScale (j-n))) (T.image (fun g=>slabletGridShift j n g u)):=by
  rw [←indexedCellUnion_image]
  ext x
  constructor
  · intro hx
    obtain ⟨g,hg,hxg⟩:=Set.mem_iUnion₂.mp hx
    change x∈affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • gridCenter (dyScale n) u) '' gridCell (dyScale j) g at hxg
    rw [slabletGridCell_image hn] at hxg
    exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ hg,hxg⟩
  · intro hx
    obtain ⟨v,hv,hxv⟩:=Set.mem_iUnion₂.mp hx
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hv
    rw [←slabletGridCell_image hn] at hxv
    exact Set.mem_iUnion₂.mpr ⟨g,hg,hxv⟩

/-- The normalized integer direction family in a good coarse
direction cell has the genuine local rank-one spread inequality. -/
theorem restricted_gridSpread_zoom {k m j n:ℕ}(hn:n ≤ j)(S:Finset (Lattice (k*m)))
    (u:Lattice (k*m))(γ C:ℝ)
    (H:RestrictedSpreadAt j n (gridCell (dyScale j)) S (directionParent j n) (fun _=>1) u γ C):
    directionGridSpread (j-n)
      ((clusterFiber S (directionParent j n) u).image (fun g=>slabletGridShift j n g u)) γ C:=by
  let V:=clusterFiber S (directionParent j n) u
  let f:=fun g:Lattice (k*m)=>slabletGridShift j n g u
  let Y:=V.image f
  intro T hT l hSing
  let W:=V.filter fun g=>f g∈T
  have hW:W⊆V:=Finset.filter_subset _ _
  have hWT:W.image f=T:=by
    ext v
    constructor
    · intro hv
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hg).2
    · intro hv
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp (hT hv)
      exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,hv⟩,rfl⟩
  have hCard:W.card=T.card:=by rw [←hWT,Finset.card_image_of_injective _ (slabletGridShift_inj j n u)]
  have hVC:Y.card=V.card:=Finset.card_image_of_injective _ (slabletGridShift_inj j n u)
  have hLocal:∀x∈indexedCellUnion (gridCell (dyScale j)) W,
      l ≤ ((literalSingularScales (indexedCellUnion (gridCell (dyScale j)) W) x j γ).filter fun i=>n ≤ i).card:=by
    intro x hx
    let c:=-(dyScale n)⁻¹ • gridCenter (dyScale n) u
    have hEq:affineGridMap (dyScale n)⁻¹ c '' indexedCellUnion (gridCell (dyScale j)) W=
      indexedCellUnion (gridCell (dyScale (j-n))) T:=by
      rw [slabletGridUnion_image hn,hWT]
    have hx':affineGridMap (dyScale n)⁻¹ c x∈indexedCellUnion (gridCell (dyScale (j-n))) T:=by
      rw [←hEq];exact ⟨x,hx,rfl⟩
    have H1:=hSing _ hx'
    rw [←hEq] at H1
    exact H1.trans (literal_zoom_count_ge_filtered _ c x γ hn)
  have HH:=H W hW l hLocal
  unfold clusterMass at HH
  change (∑_g∈W,(1:ℝ)) ≤ C*(2:ℝ)^(-γ*(l:ℝ))*(∑_g∈V,(1:ℝ)) at HH
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,hCard] at HH
  change (T.card:ℝ) ≤ C*(2:ℝ)^(-γ*(l:ℝ))*Y.card
  rwa [hVC]

/-- Good coarse fibers carry at least half the original incidences.
Unlike a per-cell normalization assumption, it follows from the
actual weighted separated-color bad-mass theorem. -/
theorem actual_good_direction_fibers {k m j n:ℕ}(hn:n ≤ j)(S:Finset (Lattice (k*m)))
    (γ C:ℝ)(hC:0 < C)(h:directionGridSpread j S γ C):
    let C':=2*(8:ℝ)^(k*m)*(j+2)*C
    ∃G⊆S,(S.card:ℝ)/2 ≤ G.card∧
      (∀u∈G.image (directionParent j n),
        directionGridSpread (j-n)
          ((clusterFiber G (directionParent j n) u).image (fun g=>slabletGridShift j n g u)) γ C'):=by
  let A:ℝ:=(8:ℝ)^(k*m)*((j:ℝ)+2)
  let C':ℝ:=2*A*C
  let label:Lattice (k*m)→Lattice (k*m):=directionParent j n
  let good:=fun u=>RestrictedSpreadAt j n (gridCell (dyScale j)) S label (fun _=>1) u γ C'
  let G:=S.filter fun g=>good (label g)
  let Bad:=(S.image label).filter fun u=>¬good u
  let W:=S.filter fun g=>¬good (label g)
  have hA:0 < A:=by unfold A;positivity
  have hC':0 < C':=by unfold C';positivity
  have hWeighted:WeightedIndexedLiteralSpread j (gridCell (dyScale j)) S (fun _=>1) γ (C*S.card):=by
    intro T hT l hSing
    have H:=h T hT l hSing
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using H
  have hBad:=weighted_bad_coarse_mass hn (gridCenter (dyScale j)) (gridCell (dyScale j)) S (fun _=>1)
    (fun _ _=>by norm_num) (fun g hg=>⟨gridCenter (dyScale j) g,by intro i;unfold gridCenter;constructor <;> linarith only [dyScale_pos j]⟩)
    (fun g hg x hx=>grid_dist_center (dyScale_pos j) hx)
    γ (C*S.card) C' (by positivity) hC' hWeighted
  have hBad' : ∑u∈Bad,clusterMass S label (fun _=>1) u ≤ (S.card:ℝ)/2:=by
    change _ ≤ A*(C*S.card/C') at hBad
    have HH:A*(C*S.card/C')=(S.card:ℝ)/2:=by unfold C';field_simp [hA.ne',hC.ne'] <;> ring
    rwa [HH] at hBad
  have hMaps:∀g∈W,label g∈Bad:=fun g hg=>Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hg).1,(Finset.mem_filter.mp hg).2⟩
  have hWCard:(W.card:ℝ)=∑u∈Bad,clusterMass S label (fun _=>1) u:=by
    rw [Finset.card_eq_sum_card_fiberwise hMaps,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro u hu
    unfold clusterMass
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    have HE:W.filter (fun g=>label g=u)=clusterFiber S label u:=by
      ext g
      simp only [W,clusterFiber,Finset.mem_filter]
      constructor
      · rintro ⟨⟨hg,_⟩,he⟩;exact ⟨hg,he⟩
      · rintro ⟨hg,he⟩
        exact ⟨⟨hg,he.symm ▸ (Finset.mem_filter.mp hu).2⟩,he⟩
    exact congrArg (fun t:Finset (Lattice (k*m))=>(t.card:ℝ)) HE
  have hSum:G.card+W.card=S.card:=by simpa only [G,W] using (Finset.card_filter_add_card_filter_not (s:=S) (fun g=>good (label g)))
  have hMass:(S.card:ℝ)/2 ≤ G.card:=by
    have H:(G.card:ℝ)+(W.card:ℝ)=S.card:=by exact_mod_cast hSum
    rw [←hWCard] at hBad'
    linarith only [H,hBad']
  refine ⟨G,Finset.filter_subset _ _,hMass,?_⟩
  intro u hu
  obtain ⟨g,hg,he⟩:=Finset.mem_image.mp hu
  have hGood:good u:=he ▸ (Finset.mem_filter.mp hg).2
  have hFib:clusterFiber G label u=clusterFiber S label u:=by
    ext v
    simp only [G,clusterFiber,Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1,_⟩,h2⟩;exact ⟨h1,h2⟩
    · rintro ⟨h1,h2⟩;exact ⟨⟨h1,h2.symm ▸ hGood⟩,h2⟩
  rw [hFib]
  simpa only [label,C',A,mul_assoc] using restricted_gridSpread_zoom hn S u γ C' hGood
end
end R339.CSWZ

end

/-! ## R339.CSWZTreeBranching -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def maxDescendants {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(h n:ℕ):ℕ:=
  (J.image (Z h)).sup fun y=>(descSet J Z h n y).card

lemma maxDescendants_ge {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(h n:ℕ){y:A}(hy:y∈J.image (Z h)):
    (descSet J Z h n y).card≤ maxDescendants J Z h n:=Finset.le_sup (f:=fun y=>(descSet J Z h n y).card) hy

lemma maxDescendants_exists {I A:Type*}(J:Finset I)(hJ:J.Nonempty)(Z:ℕ→I→A)(h n:ℕ):
    ∃y∈J.image (Z h),maxDescendants J Z h n=(descSet J Z h n y).card:=by
  obtain ⟨y,hy,hMax⟩:=Finset.exists_max_image (J.image (Z h)) (fun y=>(descSet J Z h n y).card) (hJ.image _)
  exact ⟨y,hy,le_antisymm (Finset.sup_le fun z hz=>hMax z hz) (maxDescendants_ge J Z h n hy)⟩

lemma maxDescendants_pos {I A:Type*}(J:Finset I)(hJ:J.Nonempty)(Z:ℕ→I→A)(h n:ℕ):
    0< maxDescendants J Z h n:=by
  obtain ⟨x,hx⟩:=hJ
  have H:=Finset.card_pos.mpr (descSet_nonempty (Finset.mem_image_of_mem (Z h) hx) (j:=n))
  exact H.trans_le (maxDescendants_ge J Z h n (Finset.mem_image_of_mem _ hx))

lemma maxDescendants_antitone {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(hZ:NestedMaps Z){h j n:ℕ}(hij:h≤j):
    maxDescendants J Z j n≤ maxDescendants J Z h n:=by
  apply Finset.sup_le
  intro z hz
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
  have hsub:fiberSet J (Z j) (Z j x)⊆fiberSet J (Z h) (Z h x):=by
    intro a ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,hZ h j hij a x (Finset.mem_filter.mp ha).2⟩
  exact (Finset.card_le_card (Finset.image_subset_image hsub)).trans (maxDescendants_ge J Z h n (Finset.mem_image_of_mem _ hx))

lemma maxDescendants_comparable {I A:Type*}(J:Finset I)(hJ:J.Nonempty)(Z:ℕ→I→A)(hZ:NestedMaps Z)
    {h n:ℕ}(hhn:h≤n){K:ℝ}(hK:1≤K)
    (hU:∀j≤n,∀a∈J.image (Z j),∀b∈J.image (Z j),(fiberSet J (Z j) a).card≤K*(fiberSet J (Z j) b).card)
    {y:A}(hy:y∈J.image (Z h)):
    (maxDescendants J Z h n:ℝ)≤K^2*(descSet J Z h n y).card:=by
  obtain ⟨z,hz,he⟩:=maxDescendants_exists J hJ Z h n
  rw [he]
  exact nested_descendants_comparable J hJ Z hZ hhn hK (hU h hhn) (hU n le_rfl) hz hy

/-- Actual branching logarithm recovered from maximum terminal
descendants. Every intermediate descendant count is close to a
single branching increment (factor K²). All cardinalities refer to
actual fibers of the original nested incidence maps. -/
theorem actual_branching_log {I A:Type*}(J:Finset I)(hJ:J.Nonempty)(Z:ℕ→I→A)(hZ:NestedMaps Z)
    (n:ℕ){K L:ℝ}(hK:1≤K)(hL:1<L)
    (hU:∀j≤n,∀a∈J.image (Z j),∀b∈J.image (Z j),(fiberSet J (Z j) a).card≤K*(fiberSet J (Z j) b).card):
    ∃g:ℕ→ℝ,Monotone g∧g 0=0∧∀h j:ℕ,h≤j→j≤n→∀y∈J.image (Z h),
      |Real.log ((descSet J Z h j y).card:ℝ)/Real.log L-(g j-g h)|≤2*Real.log K/Real.log L:=by
  let D:=fun h:ℕ=>(maxDescendants J Z h n:ℝ)
  let g:=fun h:ℕ=>(Real.log (D 0)-Real.log (D h))/Real.log L
  have hD:∀h,0<D h:=fun h=>by unfold D;exact_mod_cast maxDescendants_pos J hJ Z h n
  have hLogL:0<Real.log L:=Real.log_pos hL
  refine ⟨g,?_,by simp [g],?_⟩
  · intro a b hab
    unfold g
    apply div_le_div_of_nonneg_right _ hLogL.le
    have H:Real.log (D b)≤Real.log (D a):=Real.log_le_log (hD b) (by unfold D;exact_mod_cast maxDescendants_antitone J Z hZ (n:=n) hab)
    linarith
  · intro h j hij hjn y hy
    let C:ℝ:=(descSet J Z h j y).card
    let E:ℝ:=(descSet J Z h n y).card
    have hC:0<C:=by unfold C; exact_mod_cast Finset.card_pos.mpr (descSet_nonempty (j:=j) hy)
    have hE:0<E:=by unfold E; exact_mod_cast Finset.card_pos.mpr (descSet_nonempty (j:=n) hy)
    have hDlow:D h≤K^2*E:=maxDescendants_comparable J hJ Z hZ (hij.trans hjn) hK hU hy
    have hDup:E≤D h:=by unfold E D;exact_mod_cast maxDescendants_ge J Z h n hy
    have hSum:E=∑z∈descSet J Z h j y,((descSet J Z j n z).card:ℝ):=by unfold E;exact_mod_cast nested_descendant_sum J Z hZ hij hjn y
    have hLsum:E≤C*D j:=by
      rw [hSum]
      calc
        _≤∑z∈descSet J Z h j y,D j:=Finset.sum_le_sum fun z hz=>by unfold D;exact_mod_cast maxDescendants_ge J Z j n (descSet_subset J Z h j y hz)
        _=_:=by simp [C]
    have hUsum:C*D j≤K^2*E:=by
      rw [hSum]
      calc
        _=∑z∈descSet J Z h j y,D j:=by simp [C]
        _≤∑z∈descSet J Z h j y,K^2*((descSet J Z j n z).card:ℝ):=Finset.sum_le_sum fun z hz=>maxDescendants_comparable J hJ Z hZ hjn hK hU (descSet_subset J Z h j y hz)
        _=_:=by rw [Finset.mul_sum]
    have hKpos:0<K:=by linarith
    have h1:Real.log (D h)≤2*Real.log K+Real.log C+Real.log (D j):=by
      have H:=Real.log_le_log (hD h) (hDlow.trans (mul_le_mul_of_nonneg_left hLsum (sq_nonneg _)))
      rwa [Real.log_mul (pow_ne_zero _ hKpos.ne') (mul_ne_zero hC.ne' (hD j).ne'),Real.log_pow,Real.log_mul hC.ne' (hD j).ne',Nat.cast_ofNat,←add_assoc] at H
    have h2:Real.log C+Real.log (D j)≤2*Real.log K+Real.log (D h):=by
      have H:=Real.log_le_log (mul_pos hC (hD j)) (hUsum.trans (mul_le_mul_of_nonneg_left hDup (sq_nonneg _)))
      rwa [Real.log_mul hC.ne' (hD j).ne',Real.log_mul (pow_ne_zero _ hKpos.ne') (hD h).ne',Real.log_pow,Nat.cast_ofNat] at H
    change |Real.log C/Real.log L-(g j-g h)|≤_
    unfold g
    rw [show Real.log C/Real.log L-((Real.log (D 0)-Real.log (D j))/Real.log L-(Real.log (D 0)-Real.log (D h))/Real.log L)=(Real.log C+Real.log (D j)-Real.log (D h))/Real.log L by ring,abs_div,abs_of_pos hLogL]
    apply div_le_div_of_nonneg_right _ hLogL.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZJointTreeRegularization -/

@[expose] public section
namespace R339.CSWZ
open Finset Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Finite multi-tree version of the protected branching
regularisation: a common refinement for all finite nested maps and
all recorded levels, with explicit logarithmic costs. This does
not require the maps to arise from an abstract regular tree. -/
theorem joint_tree_regularize {I A:Type*}{R:ℕ}(hR:0<R)(J:Finset I)(hJ:J.Nonempty)
    (Z:Fin R→ℕ→I→A)(hZ:∀i,NestedMaps (Z i))(n:ℕ){L:ℝ}(hL:1<L):
    let H:ℝ:=(Nat.log 2 J.card+1:ℕ)
    let κ:ℝ:=1/(2*((R*(n+1):ℕ):ℝ)*H^(R*(n+1)))
    ∃U⊆J,U.Nonempty∧(J.card:ℝ)/(2*H^(R*(n+1)))≤U.card∧
      (∀i,∀j≤n,Protected J U (Z i j) κ)∧
      (∀i,∀j≤n,∀a∈U.image (Z i j),∀b∈U.image (Z i j),(fiberSet U (Z i j) a).card≤(2/κ)*(fiberSet U (Z i j) b).card)∧
      ∀i,∃g:ℕ→ℝ,Monotone g∧g 0=0∧∀h j:ℕ,h≤j→j≤n→∀y∈U.image (Z i h),
        |Real.log ((descSet U (Z i) h j y).card:ℝ)/Real.log L-(g j-g h)|≤2*Real.log (2/κ)/Real.log L:=by
  dsimp
  let S:=R*(n+1)
  let f:Fin S→I→A:=fun v=>Z (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2.val
  have hS:0<S:=Nat.mul_pos hR (Nat.succ_pos n)
  obtain ⟨U,hUJ,hUN,hUL,hProt,hComp⟩:=joint_fiber_protect_uniform hS J hJ (A:=fun _=>A) f
  let H:ℝ:=(Nat.log 2 J.card+1:ℕ)
  let κ:ℝ:=1/(2*(S:ℝ)*H^S)
  have hP:∀i,∀j≤n,Protected J U (Z i j) κ:=by
    intro i j hj
    let v:Fin S:=finProdFinEquiv (i,⟨j,Nat.lt_succ_of_le hj⟩)
    have he:f v=Z i j:=by
      have hv:finProdFinEquiv.symm v=(i,(⟨j,Nat.lt_succ_of_le hj⟩:Fin (n+1))):=Equiv.symm_apply_apply _ _
      unfold f
      rw [hv]
    simpa only [he] using hProt v
  have hC:∀i,∀j≤n,∀a∈U.image (Z i j),∀b∈U.image (Z i j),(fiberSet U (Z i j) a).card≤(2/κ)*(fiberSet U (Z i j) b).card:=by
    intro i j hj
    let v:Fin S:=finProdFinEquiv (i,⟨j,Nat.lt_succ_of_le hj⟩)
    have he:f v=Z i j:=by
      have hv:finProdFinEquiv.symm v=(i,(⟨j,Nat.lt_succ_of_le hj⟩:Fin (n+1))):=Equiv.symm_apply_apply _ _
      unfold f
      rw [hv]
    simpa only [he] using hComp v
  have hκ:0<κ:=by unfold κ H;have hS':0<(S:ℝ):=Nat.cast_pos.mpr hS;positivity
  have hκ1:κ≤1:=by
    unfold κ
    have h1:1≤H:=by unfold H;norm_cast;omega
    apply (div_le_iff₀ (by positivity:0<2*(S:ℝ)*H^S)).mpr
    have hS':1≤(S:ℝ):=by exact_mod_cast hS
    have h2:1≤H^S:=one_le_pow₀ h1
    nlinarith [mul_le_mul hS' h2 (by norm_num:0≤(1:ℝ)) (by linarith)]
  have hK:1≤2/κ:=(le_div_iff₀ hκ).mpr (by linarith)
  refine ⟨U,hUJ,hUN,hUL,hP,hC,?_⟩
  intro i
  exact actual_branching_log U hUN (Z i) (hZ i) n hK hL (hC i)

/-- The exact sparse-index set; endpoint and cardinality bounds are
independent of the physical resolution. -/
def sparseLevels (n J:ℕ):Finset ℕ:=(Finset.range (J+1)).image fun j=>j*n/J
lemma sparseLevels_zero (n J:ℕ):0∈sparseLevels n J:=by
  exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩
lemma sparseLevels_end (n J:ℕ)(hJ:0<J):n∈sparseLevels n J:=by
  exact Finset.mem_image.mpr ⟨J,Finset.mem_range.mpr (by omega),by rw [Nat.mul_comm,Nat.mul_div_cancel _ hJ]⟩
lemma sparseLevels_card (n J:ℕ):(sparseLevels n J).card≤J+1:=by unfold sparseLevels;exact Finset.card_image_le.trans_eq (Finset.card_range _)
lemma sparseLevels_le (n J:ℕ){x:ℕ}(hx:x∈sparseLevels n J):x≤n:=by
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
  by_cases hJ:J=0
  · simp [hJ]
  · apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right n (by have H:=Finset.mem_range.mp hj;omega)
lemma sparseLevel_gap (n J j:ℕ)(hJ:0<J):((j+1)*n/J)≤j*n/J+n/J+1:=by
  have h1:=Nat.mod_lt (j*n) hJ
  have h2:=Nat.mod_lt n hJ
  have he1:=Nat.div_add_mod (j*n) J
  have he2:=Nat.div_add_mod n J
  have h:=Nat.mod_lt ((j+1)*n) hJ
  have he:=Nat.div_add_mod ((j+1)*n) J
  have H:((j+1)*n/J)*J<(j*n/J+n/J+2)*J:=by
    calc
      _≤(j+1)*n:=Nat.div_mul_le_self _ _
      _=j*n+n:=by ring
      _=(j*n/J)*J+(n/J)*J+(j*n%J+n%J):=by nlinarith [he1,he2]
      _<(j*n/J+n/J+2)*J:=by rw [Nat.add_mul,Nat.add_mul];omega
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right H)
end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletIncidences -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 800000

abbrev ActualIncidence (k m:ℕ):=Param (k+m)×Lattice (k*m)

def actualIncidences {k m:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m))):Finset (ActualIncidence k m):=
  P.biUnion fun p=>(S p).image (fun g=>(p,g))

lemma actualIncidences_mem {k m:ℕ}{P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}
    {z:ActualIncidence k m}:z∈actualIncidences P S↔z.1∈P∧z.2∈S z.1:=by
  obtain ⟨p,g⟩:=z
  constructor
  · intro hz
    obtain ⟨q,hq,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨v,hv,he⟩:=Finset.mem_image.mp hz
    have hp:q=p:=congrArg Prod.fst he
    have hg:v=g:=congrArg Prod.snd he
    exact ⟨hp ▸ hq,hp ▸ (hg ▸ hv)⟩
  · rintro ⟨hp,hg⟩
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨g,hg,rfl⟩⟩

lemma actualIncidences_card {k m:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m))):
    (actualIncidences P S).card=∑p∈P,(S p).card:=by
  unfold actualIncidences
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro p hp
    exact Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)
  · intro p hp q hq hpq
    change Disjoint ((S p).image (fun g=>(p,g))) ((S q).image (fun g=>(q,g)))
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨v,hv,he⟩:=Finset.mem_image.mp hz'
    exact hpq (congrArg Prod.fst he).symm

lemma incidence_point_fiber_card {k m:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))
    (p:Param (k+m))(hp:p∈P):
    (fiberSet (actualIncidences P S) Prod.fst p).card=(S p).card:=by
  have H:fiberSet (actualIncidences P S) Prod.fst p=(S p).image (fun g=>(p,g)):=by
    ext z
    simp only [fiberSet,Finset.mem_filter,actualIncidences_mem,Finset.mem_image]
    constructor
    · rintro ⟨⟨hz,hzg⟩,he⟩
      exact ⟨z.2,by simpa only [he] using hzg,Prod.ext he.symm rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨hp,hg⟩,rfl⟩
  rw [H,Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)]

lemma actual_cluster_card_sum {I A:Type*}(W:Finset I)(f:I→A)(L:Finset A)
    (h:∀z∈W,f z∈L):W.card=∑a∈L,(clusterFiber W f a).card:=by
  have H:=Finset.card_eq_sum_card_fiberwise (f:=f) h
  rw [H]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1

/-- For one fixed point and one coarse slope cell, there are at most
a fixed dimensional number of coarse affine cells. Select the most
popular exact affine label, preserving a fixed fraction of the
actual fine directions. -/
theorem slablet_popular_affine_fiber {k m j n:ℕ}(hn:n ≤ j)(p:Param (k+m))
    (hp:p∈unitCube (k+m))(S:Finset (Lattice (k*m)))
    (hDir:∀g∈S,StrictGridDirection j g)(u:Lattice (k*m))
    (hV:(clusterFiber S (directionParent j n) u).Nonempty):
    ∃F:AffineGridCode k m,F.1=u ∧
      ((clusterFiber S (directionParent j n) u).card:ℝ)≤
        ((4*m+5:ℕ)^k:ℝ)*((clusterFiber (clusterFiber S (directionParent j n) u)
          (fun g=>coarseAffineForPair j n (p,g)) F).card:ℝ):=by
  let V:=clusterFiber S (directionParent j n) u
  let f:=fun g=>coarseAffineForPair j n (p,g)
  let A:=V.image f
  have hA:A.Nonempty:=hV.image _
  have hSub:A⊆affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode n (snap (dyScale n) p) u):=by
    intro F hF
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hF
    have h1:directionParent j n g=u:=(mem_clusterFiber.mp hg).2
    have hN:=affine_parent_near hn p hp g (fun a=>by have H:=strictGridDirection_unit (hDir g (mem_clusterFiber.mp hg).1) a;exact abs_le.mpr ⟨by linarith [H.1],H.2⟩)
    change f g∈affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode n (snap (dyScale n) p) u)
    change coarseAffineForPair j n (p,g)∈_
    unfold coarseAffineForPair
    rw [h1] at hN
    exact hN
  have hCard:A.card ≤ (4*m+5)^k:=by
    have H:=Finset.card_le_card hSub
    rw [affineCoarseNeighbors_card (by positivity)] at H
    have HE:(2*((2*m+2:ℕ):ℤ)+1).toNat=4*m+5:=by omega
    rwa [HE] at H
  obtain ⟨F,hF,hMax⟩:=Finset.exists_max_image A (fun F=>(clusterFiber V f F).card) hA
  have hF1:F.1=u:=by
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hF
    exact (mem_clusterFiber.mp hg).2
  have hC:V.card ≤ A.card*(clusterFiber V f F).card:=by
    rw [actual_cluster_card_sum V f A (fun g hg=>Finset.mem_image_of_mem _ hg)]
    calc
      _ ≤ ∑_c∈A,(clusterFiber V f F).card:=Finset.sum_le_sum hMax
      _=_:=by simp
  exact ⟨F,hF1,by exact_mod_cast hC.trans (Nat.mul_le_mul_right _ hCard)⟩

/-- Actual grid direction subfamily selection: for every occupied
coarse slope label, keep one popular affine cell and retain a
uniform fraction of each true local direction fiber. -/
theorem actual_slablet_affine_select {k m j n:ℕ}(hn:n ≤ j)(p:Param (k+m))
    (hp:p∈unitCube (k+m))(S:Finset (Lattice (k*m)))
    (hDir:∀g∈S,StrictGridDirection j g):
    ∃T⊆S,∃F:Lattice (k*m)→AffineGridCode k m,
      (S.card:ℝ) ≤ ((4*m+5:ℕ)^k:ℝ)*T.card∧
      (∀g∈T,coarseAffineForPair j n (p,g)=F (directionParent j n g))∧
      (∀u∈S.image (directionParent j n),
        ((clusterFiber S (directionParent j n) u).card:ℝ)≤
          ((4*m+5:ℕ)^k:ℝ)*(clusterFiber T (directionParent j n) u).card):=by
  let label:Lattice (k*m)→Lattice (k*m):=directionParent j n
  let A:=S.image label
  let f:=fun g=>coarseAffineForPair j n (p,g)
  have hE:∀u:Lattice (k*m),∃F:AffineGridCode k m,u∈A→
    F.1=u∧((clusterFiber S label u).card:ℝ) ≤ ((4*m+5:ℕ)^k:ℝ)*
      (clusterFiber (clusterFiber S label u) f F).card:=by
    intro u
    by_cases h:u∈A
    · obtain ⟨g,hg,he⟩:=Finset.mem_image.mp h
      have hV:(clusterFiber S label u).Nonempty:=⟨g,mem_clusterFiber.mpr ⟨hg,he⟩⟩
      obtain ⟨F,hF,hCard⟩:=slablet_popular_affine_fiber hn p hp S hDir u hV
      exact ⟨F,fun _=>⟨hF,hCard⟩⟩
    · exact ⟨(u,0),fun H=>(h H).elim⟩
  choose F hF using hE
  let T:=S.filter fun g=>f g=F (label g)
  have hTS:T⊆S:=Finset.filter_subset _ _
  have hFiber:∀u,clusterFiber T label u=clusterFiber (clusterFiber S label u) f (F u):=by
    intro u
    ext g
    simp only [T,clusterFiber,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hg,he⟩,hu⟩
      exact ⟨⟨hg,hu⟩,by rwa [hu] at he⟩
    · rintro ⟨⟨hg,hu⟩,he⟩
      exact ⟨⟨hg,by rwa [hu]⟩,hu⟩
  have hCard:∀u∈A,((clusterFiber S label u).card:ℝ) ≤ ((4*m+5:ℕ)^k:ℝ)*(clusterFiber T label u).card:=by
    intro u hu
    rw [hFiber]
    exact (hF u hu).2
  have hTotS:S.card=∑u∈A,(clusterFiber S label u).card:=actual_cluster_card_sum S label A (fun g hg=>Finset.mem_image_of_mem _ hg)
  have hTotT:T.card=∑u∈A,(clusterFiber T label u).card:=actual_cluster_card_sum T label A (fun g hg=>Finset.mem_image_of_mem _ (hTS hg))
  refine ⟨T,hTS,F,?_,fun g hg=>(Finset.mem_filter.mp hg).2,hCard⟩
  rw [hTotS,hTotT,Nat.cast_sum,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_le_sum hCard

end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletMidGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 3500000

def slabletPointLabel {k m:ℕ}(j n h:ℕ)(z:ActualIncidence k m):AffineGridCode k m×Param (k+m):=
  (coarseAffineForPair j n z,snap (dyScale h) (slabletLocalPoint j n z))

def slabletMidDirection {k m:ℕ}(j n h:ℕ)(z:ActualIncidence k m):Lattice (k*m):=
  directionParent (j-n) h (slabletGridShift j n z.2 (coarseAffineForPair j n z).1)

def slabletMidAffine {k m:ℕ}(j n h:ℕ)(z:ActualIncidence k m):AffineGridCode k m:=
  affineCodeParent j (n+h) (affinePairCode j z.1 z.2)

lemma slabletMidAffine_parent {k m j n h:ℕ}(z:ActualIncidence k m):
    affineCodeParent (n+h) n (slabletMidAffine j n h z)=coarseAffineForPair j n z:=by
  unfold slabletMidAffine coarseAffineForPair affineCodeParent
  exact Prod.ext (directionParent_nested (Nat.le_add_right n h) _) (directionParent_nested (Nat.le_add_right n h) _)

lemma slabletMidDirection_strict {k m j n h:ℕ}(hn:n≤j)(z:ActualIncidence k m):
    StrictGridDirection h (slabletMidDirection j n h z):=
  strictGridDirection_parent _ (slabletShift_parent_strict hn z.2)

def slabletAffineShift {k m:ℕ}(n h:ℕ)(F c:AffineGridCode k m):AffineGridCode k m:=
  (slabletGridShift (n+h) n c.1 F.1,slabletGridShift (n+h) n c.2 F.2)

lemma slabletAffineShift_inj {k m:ℕ}(n h:ℕ)(F:AffineGridCode k m):
    Function.Injective (slabletAffineShift n h F):=by
  intro c c' hc
  exact Prod.ext (slabletGridShift_inj _ _ _ (congrArg Prod.fst hc)) (slabletGridShift_inj _ _ _ (congrArg Prod.snd hc))

/-- Fixed multiplicity of true intermediate affine labels over
a genuine (coarse slab, normalized slablet, normalized direction)
triple. This is the geometric input to counting (3.36). -/
theorem actual_slablet_mid_multiplicity {k m j n h:ℕ}(hn:n≤j)(hh:h≤j-n)
    (I:Finset (ActualIncidence k m))(hP:∀z∈I,z.1∈unitCube (k+m))
    (a:AffineGridCode k m×Param (k+m))(g:Lattice (k*m)):
    (actualFiberImage I (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z))
      (slabletMidAffine j n h) (a,g)).card≤(4*m+5)^k:=by
  let A:=actualFiberImage I (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z))
      (slabletMidAffine j n h) (a,g)
  let f:=slabletAffineShift n h a.1
  let c:=affinePairCode h a.2 g
  have hSub:A.image f⊆affineCoarseNeighbors (2*m+2:ℕ) c:=by
    intro v hv
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨z,hz,hX,he⟩:=actualFiberImage_mem.mp hb
    have hA:slabletPointLabel j n h z=a:=congrArg Prod.fst hX
    have hD:slabletMidDirection j n h z=g:=congrArg Prod.snd hX
    have hF:coarseAffineForPair j n z=a.1:=congrArg Prod.fst hA
    have hp:snap (dyScale h) (slabletLocalPoint j n z)=a.2:=congrArg Prod.snd hA
    have H:=slablet_parent_near hn hh z (hP z hz)
    have HE:=slabletFineAffine_parent_exact hn hh z
    change affineCodeParent (j-n) h (slabletFineAffine j n z)=slabletAffineShift n h (coarseAffineForPair j n z) (slabletMidAffine j n h z) at HE
    change affineCodeParent (j-n) h (slabletFineAffine j n z)∈
      affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode h (snap (dyScale h) (slabletLocalPoint j n z)) (slabletMidDirection j n h z)) at H
    rw [HE,hF,hp,hD,he] at H
    exact H
  rw [←Finset.card_image_of_injective A (slabletAffineShift_inj n h a.1)]
  refine (Finset.card_le_card hSub).trans_eq ?_
  rw [affineCoarseNeighbors_card (by positivity)]
  congr 1
  omega

end
end R339.CSWZ

end
