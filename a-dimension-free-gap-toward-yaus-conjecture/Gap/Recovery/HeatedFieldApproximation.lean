module

public import Gap.Recovery.HeatObservationComposition
public import Gap.Recovery.HilbertDisplacementEnergy

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection Moving
open scoped ContDiff Topology ENNReal

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The squared difference between a fixed field and its heat is controlled
by the actual heat pair displacement from the observation point. -/
theorem fixedSpaceHeat_differenceSq_le (hn : 0 < n) {q : ℝ} (hq : 0 < q)
    {F : Amb n → V} (hF : Continuous F) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖F x-fixedSpaceHeat n q F x‖^2 ≤
      ∫ y, kernel n q x y*‖F y-F x‖^2 ∂round n := by
  have hK := (kernel_slice hn hq x).continuous
  have hFconst : Integrable (fun y => kernel n q x y • F x) (round n) :=
    (Smoothing.round_param n).integrable (hK.smul continuous_const)
  have hFheat : Integrable (fun y => kernel n q x y • F y) (round n) :=
    (Smoothing.round_param n).integrable (hK.smul hF)
  have he : fixedSpaceHeat n q (fun y => F y-F x) x = fixedSpaceHeat n q F x-F x := by
    unfold fixedSpaceHeat
    simp_rw [smul_sub]
    rw [integral_sub hFheat hFconst,integral_smul_const,kernel_mass hn hq hx,one_smul]
  rw [norm_sub_rev,← he]
  have hC : Continuous (fun y => F y-F x) := hF.sub continuous_const
  have h := (pow_le_pow_left₀ (norm_nonneg _) (fixedSpaceHeat_norm_le hn hq hC hx) 2).trans
    (round_heat_jensen_square hn hq hC.norm hx)
  simpa only [heatApply,ite_eq_right hq.ne'] using h

variable [FiniteDimensional ℝ V]

/-- Replacement of a smooth field by its componentwise heat in (M:35).
The forward density is used at times at most twice the observation time. -/
theorem fixedSpaceHeat_observed_differenceSq_le (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {F : Amb n → V} (hF : ContDiff ℝ ∞ F)
    {D β q : ℝ} (hD : 0 ≤ D) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hq : 0 < q)
    (hDens : ∀ l > 0, l ≤ 2*q → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n l y x ∂μ) ≤ D*l^(-β)) :
    (∫ x, ‖F x-fixedSpaceHeat n q F x‖^2 ∂heatObservationLaw μ q) ≤
      (2+2/(1-(2:ℝ)^(-((1-β)/2)))^2)*D*q^(1-β)*
        (∫ x, fixedSpaceGradientEnergy F x ∂round n) := by
  let ν := heatObservationLaw μ q
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ hq
  have hν := heatObservationLaw_support μ q
  have hDen (l : ℝ) (hl : 0 < l) (hlq : l ≤ q) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (∫ y, kernel n l y x ∂ν) ≤ D*l^(-β) := by
    rw [heatObservationLaw_density hn μ hμ hq hl hx]
    exact (hDens (q+l) (by positivity) (by linarith only [hlq]) x hx).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hl
        (by linarith only [hq.le]) (neg_nonpos.mpr hβ₀)) hD)
  have hComp := round_heat_hilbert_displacement_trace hn ν hν hF hD hβ₁ hq le_rfl hDen
  refine le_trans ?_ hComp
  have hC : Continuous (fun x => ‖F x-fixedSpaceHeat n q F x‖^2) :=
    (hF.continuous.sub (fixedSpaceHeat_continuous hn hq hF.continuous)).norm.pow 2
  have hPair : Continuous (fun p : Amb n × Amb n => kernel n q p.1 p.2 * ‖F p.2-F p.1‖^2) :=
    ((actual_heat_kernel hn).1 q hq).continuous.mul
      (((hF.continuous.comp continuous_snd).sub (hF.continuous.comp continuous_fst)).norm.pow 2)
  refine integral_mono_ae ((memLp_roundSupport hν hC).integrable (by norm_num))
    (supported_heat_prod_integrable hν hPair).integral_prod_left ?_
  exact hν.mono fun x hx => fixedSpaceHeat_differenceSq_le hn hq hF.continuous hx

end YauGap.Recovery
