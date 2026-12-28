module
public import R545.ActualFrequencyGaussianDensity
public import R545.ActualFullSecondMomentInterface
public import R543.ActualANCDyadicFourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

theorem actual_gaussian_weight_dyadic {d:ℕ}{R:ℝ}(hR:1 ≤ R)(x:EVec d):
    ENNReal.ofReal (Real.exp (-‖x‖^2/(2*R^2)))≤
      ∑'k:ℕ,ENNReal.ofReal (8*(1/4:ℝ)^k)*(closedBall (0:EVec d) (R*2^k)).indicator (fun _=>1) x:=by
  have hRp:0 < R:=lt_of_lt_of_le zero_lt_one hR
  have H:∃k:ℕ,‖x‖≤R*(2:ℝ)^k:=by
    have hT:Tendsto (fun k:ℕ=>R*(2:ℝ)^k) atTop atTop:=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).const_mul_atTop hRp
    exact ((tendsto_atTop.1 hT) ‖x‖).exists
  let k:=Nat.find H
  have hk:‖x‖≤R*(2:ℝ)^k:=Nat.find_spec H
  have hx:x∈closedBall (0:EVec d) (R*2^k):=by simpa [mem_closedBall,dist_zero_right] using hk
  refine le_trans ?_ (ENNReal.le_tsum k)
  rw[indicator_of_mem hx,mul_one]
  apply ENNReal.ofReal_le_ofReal
  rcases hk_eq : Nat.find H with _|j
  ·
    have hk0:k=0:=hk_eq
    rw[hk0]
    have hE:Real.exp (-‖x‖^2/(2*R^2))≤1:=Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    simpa using hE.trans (by norm_num: (1:ℝ)≤8)
  · have hPrev: R*(2:ℝ)^j<‖x‖:=lt_of_not_ge (Nat.find_min H (show j < Nat.find H from by omega))
    let z:=‖x‖^2/(2*R^2)
    have hz:0 < z:=by
      have hN:0<‖x‖:=(by positivity : 0 < R*(2:ℝ)^j).trans hPrev
      dsimp[z];positivity
    have hZ:(2:ℝ)^j*(2:ℝ)^j/2 ≤ z:=by
      apply (le_div_iff₀ (by positivity : 0 < 2*R^2)).2
      have hsq:=pow_le_pow_left₀ (by positivity:0 ≤ R*(2:ℝ)^j) hPrev.le 2
      nlinarith
    have hE:z ≤ Real.exp z:=by linarith[Real.add_one_le_exp z]
    have hkj:k=j+1:=hk_eq
    rw[hkj]
    rw [show -‖x‖^2/(2*R^2)=-z by dsimp[z];ring]
    change Real.exp (-z)≤8*(1/4:ℝ)^(j+1)
    rw[Real.exp_neg]
    refine (inv_anti₀ hz hE).trans ?_
    have hB:0<(2:ℝ)^j*(2:ℝ)^j/2:=by positivity
    refine (inv_anti₀ hB hZ).trans_eq ?_
    rw[pow_succ,one_div,inv_pow,←mul_pow]
    have hNe:(2:ℝ)^j≠0:=by positivity
    field_simp [hNe] <;> ring

theorem actual_full_projection_gaussian {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (hM:fullProjectionSecondMoment μ){η:ℝ}(hη:0<η)(hη1:η≤1):
    ∃C≥0,∀R≥1,weightedFourierEnergy (frequencyGaussian d R) (fun _=>1) μ≤C*R^(η-(d:ℝ)):=by
  obtain ⟨A,hA,HA⟩:=hM η hη
  let C:=16*A*standardGaussianConstant d
  have hC:0 ≤ C:=by dsimp[C];have h:=standardGaussianConstant_pos d;positivity
  refine ⟨C,hC,fun R hR=>?_⟩
  have hRp:0 < R:=lt_of_lt_of_le zero_lt_one hR
  let f:EVec d → ℝ≥0∞:=fun x=>ENNReal.ofReal (‖fourierMeasure μ x‖^2)
  have hf:Measurable f:=((measurable_charFun.comp (by fun_prop)).norm.pow_const _).ennreal_ofReal
  let S(k:ℕ):Set (EVec d):=closedBall 0 (R*2^k)
  let g(k:ℕ)(x:EVec d):ℝ≥0∞:=ENNReal.ofReal (8*(1/4:ℝ)^k)*(S k).indicator (fun _=>1) x
  have hg(k:ℕ):Measurable (g k):=measurable_const.mul (measurable_const.indicator measurableSet_closedBall)
  let a:=ENNReal.ofReal ((R^d)⁻¹*standardGaussianConstant d)
  have ha:0≤(R^d)⁻¹*standardGaussianConstant d:=by have hh:=standardGaussianConstant_pos d;positivity
  have hBound:(∫⁻x,ENNReal.ofReal (scaledGaussianDensity R x)*f x)≤
      ENNReal.ofReal (C*R^(η-(d:ℝ))):=by
    have hPoint(x:EVec d):ENNReal.ofReal (scaledGaussianDensity R x)*f x≤
        a*∑'k:ℕ,g k x*f x:=by
      unfold scaledGaussianDensity
      rw[ENNReal.ofReal_mul ha,mul_assoc,ENNReal.tsum_mul_right]
      exact mul_le_mul_right (mul_le_mul_left (actual_gaussian_weight_dyadic hR x) (f x)) a
    refine (lintegral_mono hPoint).trans ?_
    have hMeas(k:ℕ):Measurable (fun x=>g k x*f x):=(hg k).mul hf
    have hSumMeas:Measurable (fun x=>∑'k:ℕ,g k x*f x):=Measurable.tsum hMeas
    rw[lintegral_const_mul'' a hSumMeas.aemeasurable,
      lintegral_tsum (f:=fun k:ℕ=>fun x=>g k x*f x) (fun k=>(hMeas k).aemeasurable)]
    have hRow(k:ℕ):(∫⁻x,g k x*f x)≤ENNReal.ofReal (8*A*R^η*(1/2:ℝ)^k):=by
      have hT:1 ≤ R*(2:ℝ)^k:=by
        have hh:1≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
        nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hh)]
      have hFin:(volume:Measure (EVec d)).restrict (S k) univ≠∞:=by
        rw[Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top.ne
      letI:IsFiniteMeasure (volume.restrict (S k)):=⟨lt_top_iff_ne_top.2 hFin⟩
      have hI:=fourierSq_integrable μ (volume.restrict (S k))
      have hMass:(∫⁻x in S k,f x)≤ENNReal.ofReal (A*(R*(2:ℝ)^k)^η):=by
        rw[←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (HA _ hT)
      have hEq:(fun x=>g k x*f x)=(fun x=>ENNReal.ofReal (8*(1/4:ℝ)^k)*(S k).indicator f x):=by
        funext x
        by_cases hx:x∈S k <;> simp [g,hx]
      rw[hEq,lintegral_const_mul'' _ (hf.indicator measurableSet_closedBall).aemeasurable,lintegral_indicator measurableSet_closedBall]
      refine (mul_le_mul_right hMass _).trans ?_
      rw[←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw[Real.mul_rpow hRp.le (by positivity)]
      have hk:((2:ℝ)^k)^η≤(2:ℝ)^k:=by
        have h2:1≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
        simpa only[Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h2 hη1
      calc
        _≤(8*(1/4:ℝ)^k)*(A*(R^η*(2:ℝ)^k)):=by gcongr
        _=8*A*R^η*(1/2:ℝ)^k:=by
          rw[show (1/2:ℝ)^k=(1/4:ℝ)^k*(2:ℝ)^k by rw[←mul_pow];norm_num]
          ring
    refine (mul_le_mul_right (ENNReal.tsum_le_tsum hRow) _).trans_eq ?_
    have hGeo:Summable (fun k:ℕ=>(1/2:ℝ)^k):=summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hSum:Summable (fun k:ℕ=>8*A*R^η*(1/2:ℝ)^k):=hGeo.mul_left _
    rw[←ENNReal.ofReal_tsum_of_nonneg (fun k=>by positivity) hSum,
      tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num),←ENNReal.ofReal_mul ha]
    apply congrArg ENNReal.ofReal
    dsimp[C]
    rw[Real.rpow_sub hRp,Real.rpow_natCast,div_eq_mul_inv]
    ring
  have hEnergy:ENNReal.ofReal (weightedFourierEnergy (frequencyGaussian d R) (fun _=>1) μ)=
      ∫⁻x,f x∂frequencyGaussian d R:=by
    unfold weightedFourierEnergy
    simp only[one_mul]
    rw[ofReal_integral_eq_lintegral_ofReal (fourierSq_integrable μ _) (Eventually.of_forall fun _=>sq_nonneg _)]
  rw[actual_frequencyGaussian_lintegral hRp f hf] at hEnergy
  rw[←hEnergy] at hBound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hBound

end
end R545.Actual
