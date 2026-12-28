module
public import Mathlib.Analysis.Real.Pi.Bounds
public import R545.ActualGlobalAbsoluteSlab
public import R545.ActualFejerFourier
public import R543.ActualGroupedJensen

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

theorem actual_paraboloid_near_pair_slab {d:ℕ}(x y:EVec d){L:ℝ}(hL:1 ≤ L)(hx:L≤‖x‖)
    (hPair:‖paraboloidMap x-paraboloidMap y‖<1):
    y∈absoluteSlab (‖x‖⁻¹•x) x ⟪‖x‖⁻¹•x,x⟫ 1 L⁻¹:=by
  have hx0:0<‖x‖:=by linarith
  rw[paraboloidMap,graphMap_difference] at hPair
  have hb:‖x-y‖≤1:=(graphAppend_base_norm_le _ _).trans hPair.le
  have ht:|‖x‖^2-‖y‖^2|≤1:=(graphAppend_height_le _ _).trans hPair.le
  have hyx:‖y-x‖≤1:=by simpa [norm_sub_rev] using hb
  refine ⟨by simpa[mem_closedBall,dist_eq_norm] using hyx,?_⟩
  have hEq:2*⟪x,y-x⟫=‖y‖^2-‖x‖^2-‖y-x‖^2:=by
    have h:=norm_add_sq_real x (y-x)
    rw[show x+(y-x)=y by abel] at h
    linarith
  have hAbs:|⟪x,y-x⟫|≤1:=by
    have hh:|‖y‖^2-‖x‖^2|≤1:=by simpa[abs_sub_comm] using ht
    have hN:‖y-x‖^2 ≤ 1:=by nlinarith[norm_nonneg (y-x)]
    have hT:=norm_sub_le (‖y‖^2-‖x‖^2) (‖y-x‖^2)
    simp only[Real.norm_eq_abs] at hT
    rw[abs_of_nonneg (sq_nonneg ‖y-x‖),←hEq,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at hT
    linarith
  change |⟪‖x‖⁻¹•x,y⟫-⟪‖x‖⁻¹•x,x⟫|≤L⁻¹
  rw[←inner_sub_right,real_inner_smul_left,abs_mul,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) hAbs).trans (inv_anti₀ (by linarith) hx)

theorem actual_paraboloid_far_gaussian {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {C:ℝ}(hC:1 ≤ C)
    (hSlab:∀e:EVec d,‖e‖=1 → ∀c:EVec d,∀b:ℝ,∀h:ℝ,0 < h → h ≤ 1 → 
      μ (absoluteSlab e c b 1 h)≤ENNReal.ofReal (C*h^(1/4:ℝ)))
    (ν:Measure (EVec d))(hν:ν≤μ){L R:ℝ}(hL:1 ≤ L)(hR:1 ≤ R)(hFar:∀ᵐx∂ν,L≤‖x‖):
    weightedFourierEnergy (frequencyGaussian (d+1) R) (fun _=>1) (ν.map (paraboloidMap (d:=d)))≤
      C*(L⁻¹)^(1/4:ℝ)+Real.exp (-R^2):=by
  letI:IsFiniteMeasure ν:=⟨(hν univ).trans_lt (measure_lt_top μ _)⟩
  let F:=paraboloidMap (d:=d)
  let σ:=ν.map F
  let G:=fun p:EVec d×EVec d=>Real.exp (-(R^2*(2*Real.pi)^2*‖F p.1-F p.2‖^2)/2)
  let A(x:EVec d):=absoluteSlab (‖x‖⁻¹•x) x ⟪‖x‖⁻¹•x,x⟫ 1 L⁻¹
  have hF:Measurable F:=(paraboloidMap_continuous d).measurable
  have hFc:Continuous F:=paraboloidMap_continuous d
  have hG:Continuous G:=by unfold G;fun_prop
  have hG0(p:EVec d×EVec d):0 ≤ G p:=Real.exp_nonneg _
  have hG1(p:EVec d×EVec d):G p ≤ 1:=by
    dsimp[G]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sq_nonneg R) (mul_nonneg (sq_nonneg (2*Real.pi)) (sq_nonneg ‖F p.1-F p.2‖))])
  have hGI:Integrable G (ν.prod ν):=(integrable_const (1:ℝ)).mono hG.aestronglyMeasurable
    (Eventually.of_forall fun p=>by rw[Real.norm_of_nonneg (hG0 p),norm_one];exact hG1 p)
  have hA(x:EVec d):MeasurableSet (A x):=absoluteSlab_measurable _ _ _ _ _
  have hMass:ν.real univ ≤ 1:=finite_measure_mass_real_le_one ν ((hν univ).trans_eq measure_univ)
  have hLp:0 < L:=by linarith
  have hRow:∀ᵐx∂ν,(∫y,G (x,y)∂ν)≤C*(L⁻¹)^(1/4:ℝ)+Real.exp (-R^2):=by
    filter_upwards[hFar] with x hx
    have hx0:0<‖x‖:=by linarith
    have hUnit:‖‖x‖⁻¹•x‖=1:=by rw[norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx0.ne']
    have hmu:μ (A x)≤ENNReal.ofReal (C*(L⁻¹)^(1/4:ℝ)):=
      hSlab _ hUnit x _ _ (by positivity) ((inv_le_one₀ hLp).2 hL)
    have hPoint(y:EVec d):G (x,y)≤(A x).indicator (fun _=>1) y+Real.exp (-R^2):=by
      by_cases hy:y∈A x
      · rw[indicator_of_mem hy];exact (hG1 _).trans (le_add_of_nonneg_right (Real.exp_nonneg _))
      · rw[indicator_of_notMem hy,zero_add]
        have h1:1≤‖F x-F y‖:=by
          by_contra! h
          exact hy (actual_paraboloid_near_pair_slab x y hL hx h)
        unfold G
        apply Real.exp_le_exp.mpr
        have hC':2≤(2*Real.pi)^2*‖F x-F y‖^2:=by
          nlinarith [Real.pi_gt_three,mul_nonneg (sub_nonneg.mpr (show 1≤‖F x-F y‖^2 by nlinarith)) (sq_nonneg (2*Real.pi))]
        nlinarith [mul_nonneg (sub_nonneg.mpr hC') (sq_nonneg R)]
    have hI:Integrable (fun y=>G (x,y)) ν:=(integrable_const (1:ℝ)).mono
      (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y=>by rw[Real.norm_of_nonneg (hG0 _),norm_one];exact hG1 _)
    have hInd:Integrable ((A x).indicator (fun _ : EVec d => (1:ℝ))) ν:=
      (integrable_const _).indicator (hA x)
    calc
      _≤∫y,(A x).indicator (fun _=>1) y+Real.exp (-R^2)∂ν:=
        integral_mono hI (hInd.add (integrable_const _)) hPoint
      _=ν.real (A x)+Real.exp (-R^2)*ν.real univ:=by
        rw[integral_add hInd (integrable_const _),integral_indicator (hA x),integral_const,integral_const,
          smul_eq_mul,smul_eq_mul,mul_one,mul_comm (ν.real univ)]
        simp[Measure.real,Measure.restrict_apply MeasurableSet.univ]
      _≤_:=add_le_add (ENNReal.toReal_le_of_le_ofReal (by positivity) ((hν _).trans hmu))
        (by simpa using mul_le_mul_of_nonneg_left hMass (Real.exp_nonneg _))
  change weightedFourierEnergy (frequencyGaussian (d+1) R) (fun _=>1) σ≤_
  rw[weighted_fourier_energy_eq_integral_kernel _ _ (integrable_const _) σ]
  simp_rw[frequencyGaussian_inverseKernel]
  dsimp only[σ]
  rw[Measure.map_prod_map ν ν hF hF,integral_map (by fun_prop) (by fun_prop)]
  change (∫p,G p∂ν.prod ν)≤_
  rw[integral_prod _ hGI]
  exact (integral_mono_ae hGI.integral_prod_left (integrable_const _) hRow).trans
    (by rw[integral_const,smul_eq_mul];exact (mul_le_mul_of_nonneg_right hMass (by positivity)).trans_eq (one_mul _))

end
end R545.Actual
