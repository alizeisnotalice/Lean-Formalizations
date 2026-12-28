module

public import R543.ActualANCDyadicFourier
public import R543.ActualANCUniformOrder

@[expose] public section

namespace R543.Actual

open R339.Actual R339.CSWZ R543.GroupedConvolution Metric MeasureTheory Set Filter
open scoped ENNReal BigOperators Pointwise Topology Classical
noncomputable section
set_option maxHeartbeats 6000000

theorem dyScale_inverse_ge_one (j:ℕ):1 ≤ (dyScale j)⁻¹ := by
  exact (one_le_inv₀ (dyScale_pos j)).mpr (dyScale_le_one j)

theorem dyScale_inverse_succ (j:ℕ):(dyScale (j+1))⁻¹=2*(dyScale j)⁻¹ := by
  unfold dyScale
  rw [pow_succ,mul_inv,inv_inv,mul_comm]

theorem actual_dyadic_radius_cover {R:ℝ}(hR:1 < R) :
    ∃j:ℕ,R ≤ (dyScale j)⁻¹∧(dyScale j)⁻¹ ≤ 2*R := by
  have hR0 : 0 < R:=by linarith
  obtain ⟨n,hn₁,hn₂⟩ := exists_power_bracket (show 0 < (2:ℝ)⁻¹ by norm_num)
    (by norm_num : (2:ℝ)⁻¹ < 1) (inv_pos.mpr hR0)
    ((inv_lt_one₀ hR0).mpr hR)
  change dyScale (n+1) < R⁻¹ at hn₁
  change R⁻¹ ≤ dyScale n at hn₂
  refine ⟨n+1,?_,?_⟩
  · have hh := (inv_lt_inv₀ (inv_pos.mpr hR0) (dyScale_pos (n+1))).mpr hn₁
    simpa using hh.le
  · rw [dyScale_inverse_succ]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hh := (inv_le_inv₀ (dyScale_pos n) (inv_pos.mpr hR0)).mpr hn₂
    simpa using hh

/-- The actual discrete compression + measured Gaussian coupling yields
uniform continuum high local Fourier moments. The moment exponent is chosen
before the actual physical cutoff or the bounded support box. -/
theorem actual_wideANC_ambient_moment {d:ℕ}(hd:0 < d)(c:ℝ)
    (φ:ℝ → ℝ)(hφ:ancModulus φ)(η:ℝ)(hη:0 < η):
    ∃m:ℕ,0 < m∧∀r₀ > 0,∀R₀:ℕ,∃C > 0,
      ∀ (μ:Measure (Param d)) [IsProbabilityMeasure μ],
        wideGridANC μ c r₀ φ → (∀ᵐx∂μ,∀i,|x i| ≤ (R₀:ℝ)) → 
        ∀R ≥ 1,localFourierMoment (physicalGridLift μ) m R ≤ C*R^η := by
  let η' := min η ((d:ℝ)/2)
  have hd' : 0 < (d:ℝ):=by exact_mod_cast hd
  have hη' : 0 < η' := lt_min hη (by positivity)
  have hη'd : η' < d := (min_le_right _ _).trans_lt (by linarith)
  let α := (d:ℝ)-η'
  have hα:0 ≤ α:=sub_nonneg.mpr hη'd.le
  have hαd:α < d:=by unfold α;linarith
  obtain ⟨m,hm,H⟩:=actual_ANC_grid_power_uniform_order hd c φ hφ α hα hαd
  refine ⟨m,hm,?_⟩
  intro r₀ hr₀ R₀
  obtain ⟨J,HJ⟩:=H r₀ hr₀ (R₀+1)
  let T:ℝ := (dyScale J)⁻¹
  have hT:1 ≤ T:=dyScale_inverse_ge_one _
  let C₀:ℝ := (gaussianFloor d)⁻¹*Real.exp (2*(m:ℝ)+1)*gridRowConstant d*(((m+1:ℕ):ℝ)^2)
  have hC₀:0 < C₀:=by positivity [gaussianFloor_pos d,gridRowConstant_pos d]
  let C:=max ((volume:Measure (EVec d)).real (closedBall 0 T)) (C₀*2^η')
  have hC:0 < C:= (show 0 < C₀*2^η' by positivity).trans_le (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro μ hProb hANC hBox R hR
  by_cases hRT:R ≤ T
  · calc
      _  ≤  localFourierMoment (physicalGridLift μ) m T :=
        localFourierMoment_monotone _ _ _ _ hRT
      _  ≤  (volume:Measure (EVec d)).real (closedBall 0 T) :=
        localFourierMoment_trivial _ _ _
      _  ≤  C := le_max_left _ _
      _  ≤  C*R^η := by
        have h := Real.one_le_rpow hR hη.le
        nlinarith [mul_le_mul_of_nonneg_left h hC.le]
  have hRg:1 < R:=hT.trans_lt (not_le.mp hRT)
  obtain ⟨j,hjR,hjR'⟩:=actual_dyadic_radius_cover hRg
  have hj:J ≤ j := by
    by_contra hn
    have hsd := dyScale_le j J (by omega)
    have hinv := (inv_le_inv₀ (dyScale_pos j) (dyScale_pos J)).mpr hsd
    exact hRT (hjR.trans hinv)
  obtain ⟨B,hBn,hBg,hBB,hMass⟩:=exists_full_grid_carrier μ R₀ j hBox
  have hG := HJ j hj μ hANC B hBn hBg hBB hMass
  have hF := physical_grid_dyadic_moment μ j m B hBg hMass α hG
  have hηid:(d:ℝ)-α=η':=by unfold α;ring
  rw [hηid] at hF
  have hpow := Real.rpow_le_rpow (inv_nonneg.mpr (dyScale_pos j).le) hjR' hη'.le
  calc
    _  ≤  localFourierMoment (physicalGridLift μ) m (dyScale j)⁻¹ :=
      localFourierMoment_monotone _ _ _ _ hjR
    _  ≤  C₀*((dyScale j)⁻¹)^η' := hF
    _  ≤  C₀*(2*R)^η' := mul_le_mul_of_nonneg_left hpow hC₀.le
    _ = (C₀*2^η')*R^η' := by rw [Real.mul_rpow (by norm_num) (by linarith)];ring
    _  ≤  C*R^η' := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)
    _  ≤  C*R^η := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (min_le_left _ _)) hC.le

end
end R543.Actual
