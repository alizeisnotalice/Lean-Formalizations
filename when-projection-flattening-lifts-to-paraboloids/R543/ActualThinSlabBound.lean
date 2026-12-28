module

public import R543.ActualSlabPowerSupport
public import R543.ActualANCTranslation

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Thin slabs for an actual finite even local moment, all sufficiently
small real widths. The determinant factor from the genuine physical
dilation is the only source of the codimension-one exponent. -/
theorem actual_thin_slab_bound {n:ℕ}(σ:Measure (EVec (n+1)))[IsProbabilityMeasure σ]
    (θ:EVec (n+1))(hθ:‖θ‖=1)(b:EVec (n+1)){A:ℝ}(hA:0≤ A)
    (hSupp:∀ᵐx∂σ,‖x-b‖≤ A){m:ℕ}(hm:0< m){ε K:ℝ}
    (hK:0≤ K)(hMom:∀R≥ 1,ballFourierMoment σ (2*m) R≤ K*R^ε):
    ∃r₀>0,∃C≥ 0,∀r>0,r≤ r₀→
      σ.real {x| |⟪θ,x-b⟫|< r}≤ C*r^((1-ε)/(2*(m:ℝ))) :=by
  obtain ⟨δ,hδ,c₀,hc₀,hLower⟩:=positiveFrequency_kernel_near (d:=n+1)
  let B:=min 1 (δ/(2*(m:ℝ)*(A+1)))
  have hB:0< B:=lt_min zero_lt_one (by positivity)
  have hB1:B≤ 1:=min_le_left _ _
  let C₁:ℝ:=(2:ℝ)^(n+1)*(B^(n+1))⁻¹*K*(4*B)^ε
  have hC₁:0≤ C₁:=by unfold C₁;positivity
  let C:ℝ:=(C₁/c₀)^(1/(2*(m:ℝ)))
  have hC:0≤ C:=by unfold C;positivity
  refine ⟨B,hB,C,hC,?_⟩
  intro r hr hrB
  have hr1:r≤ 1:=hrB.trans hB1
  let μ:=translatedMeasure σ b
  let S:={x:EVec (n+1)| |⟪θ,x⟫|< r}
  let τ:=μ.restrict S
  let T:=slabDilation θ r B
  have hS:MeasurableSet S:=measurableSet_lt (continuous_const.inner continuous_id).abs.measurable measurable_const
  have hμ:∀ᵐx∂μ,‖x‖≤ A:=by
    unfold μ translatedMeasure
    rw [ae_map_iff (by fun_prop) (measurableSet_le continuous_norm.measurable measurable_const)]
    exact hSupp
  have hSmall:∀ᵐx∂τ,‖T x‖≤ B*(A+1):=by
    have hR:∀ᵐx∂τ,‖x‖≤ A:=ae_mono Measure.restrict_le_self hμ
    filter_upwards [hR,ae_restrict_mem hS] with x hx hxS
    apply slabDilation_small θ x hθ hr hr1 hB.le hx
    simpa using (le_of_lt hxS)
  have hAdapt:∀x:EVec (n+1),‖x‖≤ 2*(m:ℝ)*(B*(A+1))→
      c₀≤ inverseKernel (positiveFrequency (n+1) 1) (fun _=>1) x:=by
    intro x hx
    apply hLower
    refine hx.trans ?_
    have h:=min_le_right (1:ℝ) (δ/(2*(m:ℝ)*(A+1)))
    have hh:B*(2*(m:ℝ)*(A+1))≤δ:=(le_div_iff₀ (by positivity)).mp h
    rw [show 2*(m:ℝ)*(B*(A+1))=B*(2*(m:ℝ)*(A+1)) by ring]
    exact hh
  have hLo:=actual_slab_transformed_lower μ τ Measure.restrict_le_self T m (by positivity) hc₀ hAdapt hSmall
  have hDet:LinearMap.det T.toLinearMap=B^(n+1)/r:=slabDilation_det θ hθ hr
  have hDet0:LinearMap.det T.toLinearMap≠0:=by rw [hDet];positivity
  have hNorm:‖T‖≤ B/r:=ContinuousLinearMap.opNorm_le_bound T (by positivity) (fun x=>slabDilation_norm_bound θ x hθ hr hr1 hB.le)
  have hU:=positiveFrequency_moment_upper (affineMeasure μ 0 T) (2*m) (by norm_num :0<(1:ℝ))
  rw [mul_one] at hU
  have hA:=affineMeasure_ball_moment μ 0 T hDet0 (show 0≤(4:ℝ) by norm_num) hNorm (2*m)
  change ballFourierMoment (affineMeasure μ 0 T) (2*m) 4≤
    |(LinearMap.det T.toLinearMap)⁻¹| *ballFourierMoment μ (2*m) (B/r*4) at hA
  have hR:1≤ B/r*4:=by
    have :=(one_le_div₀ hr).mpr hrB
    linarith
  have hMomμ:ballFourierMoment μ (2*m) (B/r*4)≤ K*(B/r*4)^ε:=by
    unfold μ ballFourierMoment
    simp_rw [fourierMeasure_translation_norm]
    exact hMom _ hR
  have hh:=hLo.trans (hU.trans ((mul_le_mul_of_nonneg_left hA (by positivity)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMomμ (abs_nonneg _)) (by positivity))))
  have hUpper:(2:ℝ)^(n+1)*(|(LinearMap.det T.toLinearMap)⁻¹| *(K*(B/r*4)^ε))=C₁*r^(1-ε):=by
    rw [hDet,inv_div,abs_of_nonneg (by positivity),show B/r*4=(4*B)*r⁻¹ by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hr.le),Real.inv_rpow hr.le,
      Real.rpow_sub hr,Real.rpow_one]
    unfold C₁
    ring
  rw [hUpper] at hh
  have hMass:τ.real univ=σ.real {x| |⟪θ,x-b⟫|< r}:=by
    unfold τ μ translatedMeasure Measure.real
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.map_apply (by fun_prop) hS]
    rfl
  rw [hMass] at hh
  have hP:0<(2:ℝ)*(m:ℝ):=by positivity
  have hpow: (σ.real {x| |⟪θ,x-b⟫|< r})^(2*m)≤(C₁/c₀)*r^(1-ε):=by
    have hd: (σ.real {x| |⟪θ,x-b⟫|<r})^(2*m)≤(C₁*r^(1-ε))/c₀:=(le_div_iff₀ hc₀).mpr (by simpa [mul_comm] using hh)
    exact hd.trans_eq (by ring)
  have h:= (Real.le_rpow_inv_iff_of_pos (by positivity :0≤σ.real {x| |⟪θ,x-b⟫|< r})
    (by positivity :0≤(C₁/c₀)*r^(1-ε)) hP).mpr (by
      rw [show (2:ℝ)*m=((2*m:ℕ):ℝ) by push_cast;rfl,Real.rpow_natCast]
      exact hpow)
  rw [Real.mul_rpow (div_nonneg hC₁ hc₀.le) (Real.rpow_nonneg hr.le _),
    ←Real.rpow_mul hr.le,←div_eq_mul_inv] at h
  simpa [C,one_div] using h

end
end R543.Actual
