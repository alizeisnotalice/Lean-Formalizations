module
public import R532.ActualAnnularPointInterpolation

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 2000000

def physicalPNorm (p:ℝ)(f:LineL2):ℝ:=(physicalPMass p f)^(1/p)
theorem physicalPNorm_nonneg (p:ℝ)(f:LineL2):0≤physicalPNorm p f:=Real.rpow_nonneg (physicalPMass_nonneg p f) _

/-- The exact strict interpolation exponent, with the broad gain chosen
first and the independent cubic error chosen subsequently. -/
theorem mixed_crossing_exponents (p η₀:ℝ)(hp:2≤p)(hp3:p<3)(hη₀:0<η₀):
    ∃η>0,η<(1+1/p)/2-(1-1/p)∧
    ∀ε>0,ε<η→
      (1/2-η₀)*(6/p-2)+(1/3+2*ε)*(3-6/p)≤1/p-2*η:=by
  have hp0:0<p:=by linarith
  have hLam:0<6/p-2:=by
    have H:2<6/p:=(lt_div_iff₀ hp0).mpr (by linarith)
    linarith
  have hθ:0≤3-6/p∧3-6/p≤1:=by
    have H1:6/p≤3:=(div_le_iff₀ hp0).mpr (by linarith)
    have H2:2≤6/p:=(le_div_iff₀ hp0).mpr (by linarith)
    constructor <;> linarith
  have hv:1/3<1/p:=(lt_div_iff₀ hp0).mpr (by linarith)
  let η:=min (η₀*(6/p-2)/8) (((1+1/p)/2-(1-1/p))/2)
  have hη:0<η:=lt_min (by positivity) (by linarith)
  have hη₁:η≤η₀*(6/p-2)/8:=min_le_left _ _
  have hη₂:η≤((1+1/p)/2-(1-1/p))/2:=min_le_right _ _
  refine ⟨η,hη,by linarith,?_⟩
  intro ε hε hεη
  have H:=mul_le_mul_of_nonneg_left hθ.2 hε.le
  rw[show (1/2-η₀)*(6/p-2)+(1/3+2*ε)*(3-6/p)=1/p-η₀*(6/p-2)+2*(ε*(3-6/p)) by ring]
  linarith

/-- Actual product estimate implies the minimum bound; no interpolation
or mass partition is assumed by this receiver. -/
theorem physical_mixed_min_of_product {E:Set ℝ}(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (C:ℕ→ℝ)(c:ℝ)(hc:0<c)(G:AnnularGraph E)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
    (D B H:ℝ)(hD:0≤D)(χ ψ:CubicCutoff D B H)
    (p η J K:ℝ)(hp:2≤p)(hp3:p<3)(hη:0<η)(hJ:0≤J)(hK:0≤K)
    (f g:LineL2)
    (hProd:(∫u in E,‖physicalForward φ G χ.χ f u‖*‖physicalForward φ G ψ.χ g u‖)≤
      J*(volume.real E)^(1/p-2*η)*G.R^(1-2/p)*physicalPNorm p f*physicalPNorm p g)
    (hSupf:∀u∈E,‖physicalForward φ G χ.χ f u‖≤K*G.R^(1/2-1/p)*physicalPNorm p f)
    (hSupg:∀u∈E,‖physicalForward φ G ψ.χ g u‖≤K*G.R^(1/2-1/p)*physicalPNorm p g):
    (∫u in E,min ‖physicalForward φ G χ.χ f u‖ ‖physicalForward φ G ψ.χ g u‖)≤
      (K+Real.sqrt J)*G.R^(1/2-1/p)*min (volume.real E) ((volume.real E)^((1+1/p)/2-η))*(physicalPNorm p f+physicalPNorm p g):=by
  let P:=annularPhaseOfClass C c φ hc hφ
  let μ:=volume.restrict E
  haveI:IsFiniteMeasure μ:=⟨by unfold μ;rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  let F:=fun u=>‖physicalForward φ G χ.χ f u‖
  let H':=fun u=>‖physicalForward φ G ψ.χ g u‖
  let U:=fun u=>min (F u) (H' u)
  let m:=volume.real E
  let R:=G.R
  let σ:ℝ:=1/2-1/p
  let a:ℝ:=(1+1/p)/2-η
  let pF:=physicalPNorm p f
  let pG:=physicalPNorm p g
  have hpF:0≤pF:=physicalPNorm_nonneg _ _
  have hpG:0≤pG:=physicalPNorm_nonneg _ _
  have hm:0≤m:=measureReal_nonneg
  have hR:0<R:=by linarith[G.hR]
  have hF:Measurable F:=(physicalForward_measurable P G χ.χ f χ.band χ.smooth.continuous.measurable hφM).norm
  have hH:Measurable H':=(physicalForward_measurable P G ψ.χ g ψ.band ψ.smooth.continuous.measurable hφM).norm
  have hU:Measurable U:=hF.min hH
  have hU0:∀u,0≤U u:=fun _=>le_min (norm_nonneg _) (norm_nonneg _)
  have hUI:MemLp U (ENNReal.ofReal 2) μ:=by
    apply (memLp_const (D*‖f‖)).mono' hU.aestronglyMeasurable
    exact ae_of_all μ (fun u=>by
      rw[Real.norm_eq_abs,abs_of_nonneg (hU0 u)]
      exact (min_le_left _ _).trans (physicalForward_sup P G χ.χ f χ.band χ.smooth.continuous.measurable hφM D hD χ.normBound u))
  have hU2:Integrable (fun u=>(U u)^2) μ:=by
    have H0:MemLp U 2 μ:=by simpa using hUI
    have H:=H0.integrable_norm_pow (p:=2) (by norm_num)
    simpa only[Real.norm_eq_abs,abs_of_nonneg (hU0 _)] using H
  have hFI:=physicalBilinear_integrable hVol P G D B H hD χ ψ hφM (fun _=>1) measurable_const (fun _=>by simp) f g
  have hProdI:Integrable (fun u=>F u*H' u) μ:=by
    change Integrable (fun u=>‖physicalForward P.phi G χ.χ f u‖*‖physicalForward P.phi G ψ.χ g u‖) μ
    simpa only[mul_one,norm_mul] using hFI.norm
  have hSq:(∫u,(U u)^2∂μ)≤∫u,F u*H' u∂μ:=by
    apply integral_mono hU2 hProdI
    intro u
    change (U u)^2≤F u*H' u
    rw[pow_two]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (hU0 _) (norm_nonneg _)
  have hμ:μ.real univ=m:=by unfold μ m Measure.real;rw[Measure.restrict_apply_univ]
  have hCS:=integral_mul_norm_le_Lp_mul_Lq (p:=2) (q:=2) (μ:=μ) (by norm_num[Real.holderConjugate_iff])
    hUI (show MemLp (fun _:ℝ=>(1:ℝ)) (ENNReal.ofReal 2) μ from memLp_const _)
  simp only[Real.norm_eq_abs,abs_of_nonneg (hU0 _),abs_one,mul_one,Real.rpow_two,one_pow,integral_const,smul_eq_mul] at hCS
  rw[hμ] at hCS
  have hCS':(∫u,U u∂μ)≤(J*m^(1/p-2*η)*R^(1-2/p)*pF*pG)^(1/2:ℝ)*m^(1/2:ℝ):=by
    exact hCS.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (integral_nonneg fun _=>sq_nonneg _) (hSq.trans hProd) (by norm_num)) (by positivity))
  have hPow: (J*m^(1/p-2*η)*R^(1-2/p)*pF*pG)^(1/2:ℝ)*m^(1/2:ℝ)≤
      Real.sqrt J*R^σ*m^a*(pF+pG):=by
    by_cases hmz:m=0
    · rw[hmz,Real.zero_rpow (by norm_num: (1/2:ℝ)≠0),mul_zero]
      positivity
    have hm0:0<m:=lt_of_le_of_ne hm (Ne.symm hmz)
    rw[Real.mul_rpow (by positivity) hpG,Real.mul_rpow (by positivity) hpF,Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hJ (by positivity),←Real.rpow_mul hm,←Real.rpow_mul hR.le,
      ←Real.sqrt_eq_rpow J,show (1-2/p)*(1/2)=σ by unfold σ;ring]
    have he:m^((1/p-2*η)*(1/2))*m^(1/2:ℝ)=m^a:=by rw[←Real.rpow_add hm0];congr 1;unfold a;ring
    have hSum:pF^(1/2:ℝ)*pG^(1/2:ℝ)≤pF+pG:=by
      rw[←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow]
      nlinarith[sq_nonneg (Real.sqrt pF-Real.sqrt pG),Real.sq_sqrt hpF,Real.sq_sqrt hpG]
    calc
      _=Real.sqrt J*R^σ*(m^((1/p-2*η)*(1/2))*m^(1/2:ℝ))*(pF^(1/2:ℝ)*pG^(1/2:ℝ)):=by ring
      _≤_:=by rw[he];exact mul_le_mul_of_nonneg_left hSum (by positivity)
  have hMin1:(∫u,U u∂μ)≤Real.sqrt J*R^σ*m^a*(pF+pG):=hCS'.trans hPow
  have hSup:(∫u,U u∂μ)≤K*R^σ*m*(pF+pG):=by
    have HH:=setIntegral_mono_on (hUI.integrable (by norm_num)) (integrable_const (K*R^σ*(pF+pG))) hE
      (fun u hu=>(min_le_left _ _).trans ((hSupf u hu).trans (by nlinarith[show 0≤K*R^σ*pG by positivity])))
    change _≤∫u in E,K*R^σ*(pF+pG) at HH
    rw[setIntegral_const,smul_eq_mul] at HH
    exact HH.trans_eq (by unfold m;ring)
  change (∫u,U u∂μ)≤(K+Real.sqrt J)*R^σ*min m (m^a)*(pF+pG)
  rw[show (K+Real.sqrt J)*R^σ*min m (m^a)*(pF+pG)=(K+Real.sqrt J)*R^σ*(pF+pG)*min m (m^a) by ring,mul_min_of_nonneg _ _ (by positivity)]
  -- explicit common nonnegative coefficient dominates each previous bound
  apply le_min
  · exact hSup.trans (by
      have HH:=mul_le_mul_of_nonneg_right (show K≤K+Real.sqrt J by linarith[Real.sqrt_nonneg J]) (show 0≤R^σ*m*(pF+pG) by positivity)
      nlinarith)
  · exact hMin1.trans (by
      have HH:=mul_le_mul_of_nonneg_right (show Real.sqrt J≤K+Real.sqrt J by linarith) (show 0≤R^σ*m^a*(pF+pG) by positivity)
      nlinarith)

end
end R532
