module
public import R545.ActualBallSmoothing

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000


theorem actual_pair_near_gaussian {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    {h:ℝ}(hh:0 < h):
    (μ.prod μ) {p|dist p.1 p.2 ≤ 2*h}≤ENNReal.ofReal (Real.exp (2*(2*Real.pi)^2)*
      weightedFourierEnergy (frequencyGaussian d h⁻¹) (fun _=>1) μ):=by
  let S:Set (EVec d×EVec d):={p|dist p.1 p.2 ≤ 2*h}
  have hS:MeasurableSet S:=measurableSet_le (by fun_prop) measurable_const
  let K:=fun p:EVec d×EVec d=>Real.exp (-((h⁻¹)^2*(2*Real.pi)^2*‖p.1-p.2‖^2)/2)
  have hK:Continuous K:=by unfold K;fun_prop
  have hK0(p:EVec d×EVec d):0 ≤ K p:=Real.exp_nonneg _
  have hK1(p:EVec d×EVec d):K p ≤ 1:=by
    dsimp[K]
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have hKI:Integrable K (μ.prod μ):=(integrable_const (1:ℝ)).mono hK.aestronglyMeasurable
    (Eventually.of_forall fun p=>by rw[Real.norm_of_nonneg (hK0 p),norm_one];exact hK1 p)
  have hEq:weightedFourierEnergy (frequencyGaussian d h⁻¹) (fun _=>1) μ=∫p,K p∂μ.prod μ:=by
    rw[weighted_fourier_energy_eq_integral_kernel _ _ (integrable_const _) μ]
    simp_rw[frequencyGaussian_inverseKernel]
    rfl
  let c:=Real.exp (2*(2*Real.pi)^2)
  have hc:0 < c:=Real.exp_pos _
  have hPoint(p:EVec d×EVec d):S.indicator (fun _=>(1:ℝ≥0∞)) p ≤ ENNReal.ofReal (c*K p):=by
    by_cases hp:p∈S
    · rw[indicator_of_mem hp,←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      dsimp[c,K]
      rw[←Real.exp_add,←Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hdist:‖p.1-p.2‖≤2*h:=by
        change dist p.1 p.2≤2*h at hp
        simpa only[dist_eq_norm] using hp
      have hsq:=pow_le_pow_left₀ (norm_nonneg _) hdist 2
      have hRatio:(h⁻¹)^2*‖p.1-p.2‖^2 ≤ 4:=by
        rw[inv_pow,←div_eq_inv_mul]
        apply (div_le_iff₀ (by positivity)).2
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hRatio (sq_nonneg (2*Real.pi))]
    · rw[indicator_of_notMem hp];exact bot_le
  rw[←setLIntegral_one,←lintegral_indicator hS,hEq]
  refine (lintegral_mono hPoint).trans_eq ?_
  rw[←ofReal_integral_eq_lintegral_ofReal (hKI.const_mul c) (Eventually.of_forall fun p=>mul_nonneg hc.le (hK0 p)),
    integral_const_mul]

theorem actual_ball_smoothing_L2 {d:ℕ}(hd:0 < d)(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (hM:fullProjectionSecondMoment μ){η:ℝ}(hη:0<η)(hη1:η≤1):
    ∃C≥0,∀h:ℝ,0 < h → h ≤ 1 → ∀ν:Measure (EVec d),ν≤μ → 
      (∫⁻x, (ballSmoothDensity ν h x)^2)≤ENNReal.ofReal (C*h^(-η)):=by
  obtain ⟨A,hA,HA⟩:=actual_full_projection_gaussian μ hM hη hη1
  let c:=Real.exp (2*(2*Real.pi)^2)
  let C:=(ballVolumeFactor d)⁻¹*c*A
  have hC:0 ≤ C:=by dsimp[C];have h:=ballVolumeFactor_pos d;positivity
  refine ⟨C,hC,fun h hh hh1 ν hν=>?_⟩
  letI:IsFiniteMeasure ν:=⟨(hν univ).trans_lt (measure_lt_top μ _)⟩
  have hR:1 ≤ h⁻¹:=by exact (one_le_inv₀ hh).2 hh1
  have hEnergy:weightedFourierEnergy (frequencyGaussian d h⁻¹) (fun _=>1) ν≤
      A*(h⁻¹)^(η-(d:ℝ)):=by
    refine (weighted_fourier_energy_mono _ _ (integrable_const _) (fun z=>?_ ) ν μ hν).trans (HA _ hR)
    rw[frequencyGaussian_inverseKernel];positivity
  have hP:=actual_pair_near_gaussian ν hh
  refine (actual_ball_smoothing_L2_pair ν hh).trans ?_
  refine (mul_le_mul_right (hP.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hEnergy (Real.exp_pos _).le))) _).trans_eq ?_
  have hV:0<ballVolumeFactor d:=ballVolumeFactor_pos d
  rw[ballSmoothVolume_formula hd hh,←ENNReal.ofReal_inv_of_pos (by have hV:=ballVolumeFactor_pos d;positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  dsimp[C,c]
  rw[mul_inv_rev,Real.inv_rpow hh.le,←Real.rpow_natCast,←Real.rpow_neg hh.le,←Real.rpow_neg hh.le]
  have hEq:h^(-(d:ℝ))*h^(-(η-(d:ℝ)))=h^(-η):=by
    rw[←Real.rpow_add hh];congr 1;ring
  rw[show (ballVolumeFactor d)⁻¹*h^(-(d:ℝ))*(Real.exp (2*(2*Real.pi)^2)*(A*h^(-(η-(d:ℝ)))))=
      (ballVolumeFactor d)⁻¹*Real.exp (2*(2*Real.pi)^2)*A*(h^(-(d:ℝ))*h^(-(η-(d:ℝ)))) by ring,hEq]

end
end R545.Actual
