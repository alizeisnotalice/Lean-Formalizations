module

public import R543.ActualFourierCoupledEnergy
public import R543.ActualANCCompressionPower

@[expose] public section

namespace R543.Actual
open MeasureTheory R339.Actual R339.CSWZ R543.GroupedConvolution Set Metric Filter
open scoped ENNReal BigOperators Classical Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

def localFourierMoment {d:ℕ}(μ:Measure (EVec d))(m:ℕ)(R:ℝ):ℝ :=
   ∫ξ in closedBall 0 R,‖fourierMeasure μ ξ‖^(2*m)

theorem fourierMeasure_power {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ](m:ℕ)(ξ:EVec d) :
    fourierMeasure (measurePower μ m) ξ=(fourierMeasure μ ξ)^m := by
  induction m with
  | zero => simp [measurePower,fourierMeasure,charFun_dirac]
  | succ m ih =>
    change fourierMeasure (measurePower μ m ∗ μ) ξ=_
    have he : fourierMeasure (measurePower μ m ∗ μ) ξ =
        fourierMeasure (measurePower μ m) ξ * fourierMeasure μ ξ := charFun_conv _
    rw [he,ih,pow_succ]

theorem fourierMoment_power {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ](m:ℕ)(R:ℝ) :
    localFourierMoment μ m R = localFourierMoment (measurePower μ m) 1 R := by
  unfold localFourierMoment
  apply setIntegral_congr_fun measurableSet_closedBall
  intro ξ hξ
  change ‖fourierMeasure μ ξ‖^(2*m)=‖fourierMeasure (measurePower μ m) ξ‖^(2*1)
  rw [fourierMeasure_power μ m ξ,norm_pow,←pow_mul]
  congr 1
  omega

theorem norm_fourierMeasure_le_one {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ](ξ:EVec d) :
    ‖fourierMeasure μ ξ‖ ≤ 1 := by
  simpa [fourierMeasure,measureReal_def] using
    (norm_charFun_le (μ:=μ) (-(2*Real.pi)•ξ))

theorem fourierSq_integrable {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (ω:Measure (EVec d))[IsFiniteMeasure ω] :
    Integrable (fun ξ=>‖fourierMeasure μ ξ‖^2) ω := by
  apply (integrable_const (1:ℝ)).mono
  · have hM : Measurable (fourierMeasure μ) := measurable_charFun.comp (by fun_prop)
    exact (hM.norm.pow_const _).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ=>by
      change |‖fourierMeasure μ ξ‖^2| ≤ |(1:ℝ)|
      rw [abs_of_nonneg (sq_nonneg _),abs_one]
      exact pow_le_one₀ (norm_nonneg _) (norm_fourierMeasure_le_one μ ξ)

theorem localFourierMoment_le_gaussian {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (R:ℝ)(hR:0 < R) :
    localFourierMoment μ 1 R ≤ (R^d)/(gaussianFloor d)*
      weightedFourierEnergy (frequencyGaussian d R) (fun _=>1) μ := by
  let c:=gaussianFloor d*(R^d)⁻¹
  have hc:0 < c:=mul_pos (gaussianFloor_pos _) (by positivity)
  have hm := integral_mono_measure (frequencyGaussian_lower d hR)
    (Filter.Eventually.of_forall (fun ξ : EVec d=>sq_nonneg ‖fourierMeasure μ ξ‖))
    (fourierSq_integrable μ (frequencyGaussian d R))
  have he : (∫ ξ,‖fourierMeasure μ ξ‖^2
      ∂(ENNReal.ofReal c • (volume:Measure (EVec d)).restrict (closedBall 0 R))) =
        c*localFourierMoment μ 1 R := by
    rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul]
    rfl
  change (∫ξ,‖fourierMeasure μ ξ‖^2
      ∂(ENNReal.ofReal c • (volume:Measure (EVec d)).restrict (closedBall 0 R))) ≤ _ at hm
  rw [he] at hm
  rw [mul_comm c] at hm
  have h := (le_div_iff₀ hc).mpr hm
  have hdiv : c⁻¹=(R^d)/(gaussianFloor d) := by
    unfold c
    field_simp [ne_of_gt (gaussianFloor_pos d), hR.ne']
  rw [div_eq_mul_inv,hdiv,mul_comm] at h
  simpa [weightedFourierEnergy] using h

theorem localFourierMoment_monotone {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (m:ℕ)(R S:ℝ)(hRS:R ≤ S) :
    localFourierMoment μ m R ≤ localFourierMoment μ m S := by
  letI : IsFiniteMeasure (volume.restrict (closedBall (0:EVec d) S)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter];exact (isCompact_closedBall (0:EVec d) S).measure_lt_top⟩
  have hf : IntegrableOn (fun ξ=>‖fourierMeasure μ ξ‖^(2*m)) (closedBall 0 S) := by
    apply (integrable_const (1:ℝ)).mono
    · have hM : Measurable (fourierMeasure μ) := measurable_charFun.comp (by fun_prop)
      exact (hM.norm.pow_const _).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ=>by
        change |‖fourierMeasure μ ξ‖^(2*m)| ≤ |(1:ℝ)|
        rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) _),abs_one]
        exact pow_le_one₀ (norm_nonneg _) (norm_fourierMeasure_le_one μ ξ)
  exact setIntegral_mono_set hf (Filter.Eventually.of_forall fun ξ=>pow_nonneg (norm_nonneg _) _) (Filter.Eventually.of_forall fun x hx=>closedBall_subset_closedBall hRS hx)

theorem localFourierMoment_trivial {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (m:ℕ)(R:ℝ) : localFourierMoment μ m R ≤ (volume:Measure (EVec d)).real (closedBall 0 R) := by
  letI : IsFiniteMeasure (volume.restrict (closedBall (0:EVec d) R)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter];exact (isCompact_closedBall (0:EVec d) R).measure_lt_top⟩
  have hM : Measurable (fourierMeasure μ) := measurable_charFun.comp (by fun_prop)
  have hI : IntegrableOn (fun ξ=>‖fourierMeasure μ ξ‖^(2*m)) (closedBall 0 R) := by
    apply (integrable_const (1:ℝ)).mono (hM.norm.pow_const _).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ξ=>by
      change |‖fourierMeasure μ ξ‖^(2*m)| ≤ |(1:ℝ)|
      rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) _),abs_one]
      exact pow_le_one₀ (norm_nonneg _) (norm_fourierMeasure_le_one μ ξ)
  have h := integral_mono_ae hI (integrable_const (1:ℝ)) (Filter.Eventually.of_forall
    (fun ξ=>pow_le_one₀ (norm_nonneg _) (norm_fourierMeasure_le_one μ ξ) (n:=2*m)))
  simpa [localFourierMoment,MeasureTheory.measureReal_def] using h

theorem physical_grid_dyadic_moment {d:ℕ}(μ:Measure (Param d))[IsProbabilityMeasure μ]
    (j m:ℕ)(B:Finset (Param d))(hBg:GridPoints (dyScale j) B)(hMass:μ (gridCarrier j B)=1)
    (α:ℝ)(hWeight:finiteL2Square (powerCarrier B m) (powerWeight B (gridWeight μ j) m) ≤ 
      (((m+1:ℕ):ℝ)^2)*(dyScale j)^α) :
    localFourierMoment (physicalGridLift μ) m (dyScale j)⁻¹ ≤ 
      ((gaussianFloor d)⁻¹*Real.exp (2*(m:ℝ)+1)*gridRowConstant d*(((m+1:ℕ):ℝ)^2))*
         ((dyScale j)⁻¹)^((d:ℝ)-α) := by
  let δ:=dyScale j
  have hδ:0 < δ:=dyScale_pos _
  have hC : 0 ≤  (δ⁻¹:ℝ)^d/(gaussianFloor d):=by positivity [gaussianFloor_pos d]
  rw [fourierMoment_power]
  refine (localFourierMoment_le_gaussian _ _ (inv_pos.mpr hδ)).trans ?_
  have hh := physical_power_weighted_energy μ j m B hBg hMass
  have hE := hh.trans (mul_le_mul_of_nonneg_left hWeight (mul_nonneg (Real.exp_nonneg _) (gridRowConstant_pos d).le))
  refine (mul_le_mul_of_nonneg_left hE hC).trans_eq ?_
  change (δ⁻¹)^d/gaussianFloor d*(Real.exp (2*(m:ℝ)+1)*gridRowConstant d*
      (((m+1:ℕ):ℝ)^2*δ^α)) = _
  change _=((gaussianFloor d)⁻¹*Real.exp (2*(m:ℝ)+1)*gridRowConstant d*(((m+1:ℕ):ℝ)^2))*(δ⁻¹)^((d:ℝ)-α)
  have he : (δ⁻¹)^d*δ^α=(δ⁻¹)^((d:ℝ)-α) := by
    rw [←Real.rpow_natCast (δ⁻¹) d,Real.inv_rpow hδ.le,Real.inv_rpow hδ.le,
      ←Real.rpow_neg hδ.le,←Real.rpow_neg hδ.le,←Real.rpow_add hδ]
    congr 1
    ring
  rw [←he]
  ring

end
end R543.Actual
