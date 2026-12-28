module
public import R543.ActualGroupedLocal
public import R545.ActualLargeGradient

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

theorem actual_large_gradient_moment {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {ell:NNReal}{ρ C r₀:ℝ}(hρ:0<ρ)(hC:1 ≤ C)(hr₀:0 < r₀)
    (hpert:∀(e:EVec d),‖e‖=1 → ∀(b:ℝ)(E:EVec d → ℝ),LipschitzWith ell E → 
      ∀(z:EVec d)(r t:ℝ),0 < r → r ≤ r₀ → 0 < t → t < 1 → 
      μ (perturbTube (affinePerturbed e b E) z r (t*r))≤ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)))
    (g:EVec d → ℝ)(hg:ContDiff ℝ 2 g){B:ℝ}(hB:0 ≤ B)(hDer:∀x,‖iteratedFDeriv ℝ 2 g x‖≤B):
    ∃Q≥0,∀(R:ℝ),1 ≤ R → ∀ν:Measure (EVec d),ν≤μ → 
      (∀ᵐx∂ν,R^((d+1:ℝ)/ρ)≤‖fderiv ℝ g x‖) → 
      ∀p:ℕ,2 ≤ p → ballFourierMoment (ν.map (graphMap g)) p R ≤ Q:=by
  obtain ⟨P,hP,hPoly⟩:=actual_gaussian_polynomial_bound (α:=(d+1:ℝ)) (c:=1) (by positivity) zero_lt_one
  let r:=min r₀ 1
  have hr:0 < r:=lt_min hr₀ zero_lt_one
  let D:=C*((1+B)/r)^ρ*(9:ℝ)^d
  have hD:0 ≤ D:=by dsimp[D];positivity
  let Q:ℝ:=(gaussianFloor (d+1))⁻¹*(D+P)
  have hQ:0 ≤ Q:=by dsimp[Q];have H:=gaussianFloor_pos (d+1);positivity
  refine ⟨Q,hQ,fun R hR ν hν hLarge p hp=>?_⟩
  have hRp:0 < R:=lt_of_lt_of_le zero_lt_one hR
  let L:=R^((d+1:ℝ)/ρ)
  have hL:0 < L:=Real.rpow_pos_of_pos hRp _
  letI:IsFiniteMeasure ν:= ⟨(hν univ).trans_lt (by rw[measure_univ];exact ENNReal.one_lt_top)⟩
  let σ:=ν.map (graphMap g)
  have hσ:σ univ ≤ 1:=by
    dsimp only[σ]
    rw[Measure.map_apply (graphMap_contDiff g hg).continuous.measurable MeasurableSet.univ,preimage_univ]
    exact (hν univ).trans_eq measure_univ
  have hnorm (ξ:EVec (d+1)):‖fourierMeasure σ ξ‖≤1:=
    (norm_charFun_le _).trans (finite_measure_mass_real_le_one σ hσ)
  letI:IsFiniteMeasure ((volume:Measure (EVec (d+1))).restrict (closedBall 0 R)):=⟨by
    rw[Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
  have hPow:ballFourierMoment σ p R ≤ ballFourierMoment σ 2 R:=by
    unfold ballFourierMoment
    apply integral_mono (fourierMoment_integrable _ _ _) (fourierMoment_integrable _ _ _)
    intro ξ
    change ‖fourierMeasure σ ξ‖^p≤‖fourierMeasure σ ξ‖^2
    rw[show p=2+(p-2) by omega,pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hnorm ξ))
  let ω:=frequencyGaussian (d+1) R
  let w:=ENNReal.ofReal (gaussianFloor (d+1)*(R^(d+1))⁻¹)
  have hw:0 < w:=ENNReal.ofReal_pos.mpr (mul_pos (gaussianFloor_pos _) (by positivity))
  have hDom:w•volume.restrict (closedBall (0:EVec (d+1)) R)≤ω:=frequencyGaussian_lower (d+1) hRp
  have hI:=fourierMoment_integrable ω σ 2
  have hLower:w.toReal*ballFourierMoment σ 2 R≤∫ξ,‖fourierMeasure σ ξ‖^2 ∂ω:=by
    rw[←show (∫ξ,‖fourierMeasure σ ξ‖^2 ∂(w•volume.restrict (closedBall (0:EVec (d+1)) R)))=
      w.toReal*ballFourierMoment σ 2 R by rw[integral_smul_measure,smul_eq_mul];rfl]
    exact integral_mono_measure hDom (Filter.Eventually.of_forall fun _=>by positivity) hI
  have hUpper:=actual_large_gradient_gaussian μ hρ hC hr₀ hpert g hg hB hDer ν hν hL hR hLarge
  refine hPow.trans ?_
  have hwR:w.toReal=gaussianFloor (d+1)*(R^(d+1))⁻¹:=ENNReal.toReal_ofReal (mul_nonneg (gaussianFloor_pos _).le (by positivity))
  rw[hwR] at hLower
  have hMul:ballFourierMoment σ 2 R≤ (gaussianFloor (d+1))⁻¹*
      (R^(d+1)*(C*((1+B)/(L*r))^ρ*(9:ℝ)^d+Real.exp (-R^2))):=by
    have hgF:0 < gaussianFloor (d+1):=gaussianFloor_pos _
    apply (mul_le_mul_iff_right₀ (hgF)).mp
    rw[show gaussianFloor (d+1)*((gaussianFloor (d+1))⁻¹*(R^(d+1)*(C*((1+B)/(L*r))^ρ*(9:ℝ)^d+Real.exp (-R^2))))=
      R^(d+1)*(C*((1+B)/(L*r))^ρ*(9:ℝ)^d+Real.exp (-R^2)) by field_simp[hgF.ne'] <;> ring]
    have hh:=mul_le_mul_of_nonneg_right (hLower.trans hUpper) (show 0 ≤ R^(d+1) by positivity)
    convert hh using 1
    · field_simp[hRp.ne'] <;> ring
    · dsimp[r];ring
  have hPower:R^(d+1)*(C*((1+B)/(L*r))^ρ*(9:ℝ)^d)=D:=by
    dsimp[D,L]
    rw[show (1+B)/(R^((d+1:ℝ)/ρ)*r)=((1+B)/r)*R^(-((d+1:ℝ)/ρ)) by
      rw[Real.rpow_neg hRp.le];ring]
    rw[Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hRp.le]
    rw[show -((d+1:ℝ)/ρ)*ρ=-(d+1:ℝ) by field_simp[hρ.ne']]
    rw[Real.rpow_neg hRp.le,show (d+1:ℝ)=((d+1:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast]
    field_simp[hRp.ne'] <;> ring
  have hTail:R^(d+1)*Real.exp (-R^2)≤P:=by
    have h:=hPoly R hRp.le
    have hpow:R^(d+1)≤(1+R)^((d+1:ℝ)):=by
      rw[←Real.rpow_natCast,show ((d+1:ℕ):ℝ)=(d+1:ℝ) by push_cast;ring]
      exact Real.rpow_le_rpow hRp.le (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans (by simpa using h)
  refine hMul.trans ?_
  dsimp[Q]
  rw[mul_add,hPower]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hTail) (inv_nonneg.mpr (gaussianFloor_pos _).le)

end
end R545.Actual
