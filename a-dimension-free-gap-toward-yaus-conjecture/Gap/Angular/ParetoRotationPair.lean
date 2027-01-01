module

public import Gap.Geometry.WeakAngularMixedEnergy

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery

theorem movingPareto_density_integrable :
    IntegrableOn (fun z : ℝ => 96/z^97) (Ioi 1) := by
  have hi : IntegrableOn (fun z : ℝ => (96:ℝ)*z^(-(97:ℝ))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (show -(97:ℝ) < -1 by norm_num) zero_lt_one).const_mul 96
  refine hi.congr_fun ?_ measurableSet_Ioi
  intro z hz
  have hz₀ : 0 < z := zero_lt_one.trans hz
  change 96*z^(-(97:ℝ)) = 96/z^97
  rw [Real.rpow_neg hz₀.le,show z^(97:ℝ) = z^(97:ℕ) from Real.rpow_natCast z 97,div_eq_mul_inv]

theorem movingPareto_density_mass : (∫ z in Ioi (1:ℝ), 96/z^97) = 1 := by
  have hzA : ∀ᵐ z ∂volume.restrict (Ioi (1:ℝ)), 0 ≤ 96/z^97 :=
    (ae_restrict_mem measurableSet_Ioi).mono fun z hz => by have := zero_lt_one.trans hz; positivity
  have h := ofReal_integral_eq_lintegral_ofReal movingPareto_density_integrable hzA
  rw [movingPareto_lintegral_Ioi zero_lt_one,one_pow,div_one] at h
  have h₀ := integral_nonneg_of_ae hzA
  exact (ENNReal.ofReal_eq_ofReal_iff h₀ zero_le_one).mp h

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- For fixed weak inputs the signed rotation primitive is integrable
in the capped Pareto law, whose average is the physical time kernel. -/
theorem physical_rotation_pair_pareto (K : TensorRotationGroup n → E →L[ℝ] E)
    (hK : Measurable (fun q : TensorRotationGroup n × E => K q.1 q.2))
    (hIso : ∀ g, Isometry (K g)) (hn : 0 < n)
    {t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    {u v : Amb n → E} (hu : MemLp u 2 (round n)) (hv : MemLp v 2 (round n)) :
    let p z := 96/z^97
    let V z := physicalRotationTimePair K hn 0 (min (z*t) L) u v
    IntegrableOn (fun z => p z*V z) (Ioi 1) ∧
      (∫ z in Ioi 1,p z*V z) =
        ∫ l in Ioo 0 L,timeKernel t l*physicalRotationHeatPair K hn l u v := by
  let U := hu.toLp u
  let V := hv.toLp v
  let f l := physicalRotationHeatPair K hn l u v
  let g z := physicalRotationTimePair K hn 0 (min (z*t) L) u v
  let p (z : ℝ) := 96/z^97
  let B := ‖U‖*‖V‖
  have hB : 0 ≤ B := by unfold B; positivity
  have hf : Measurable f := physicalRotationHeatPair_measurable_time K hK hIso hn hu hv
  have hEq (l : ℝ) : f l = weakRotationVolumePair K hK hIso (tensorHeatLaw n hn l.toNNReal) U V :=
    (weakRotationVolumePair_eq K hK hIso _ hu.coeFn_toLp hv.coeFn_toLp).symm
  have hBound (l : ℝ) : ‖f l‖ ≤ B := by
    rw [hEq]
    let μ := tensorHeatLaw n hn l.toNNReal
    let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn _
    change ‖∫ g,⟪U,rotationVolumeL2 K g V⟫_ℝ ∂μ‖ ≤ B
    have hC : ∀ᵐ g ∂μ, ‖⟪U,rotationVolumeL2 K g V⟫_ℝ‖ ≤ B :=
      ae_of_all _ fun g => by
        rw [Real.norm_eq_abs]
        unfold B
        rw [← rotationVolumeL2_norm K hIso g V]
        exact abs_real_inner_le_norm _ _
    simpa using norm_integral_le_of_norm_le_const hC
  have hF (l : ℝ) : IntegrableOn f (Ioo 0 l) :=
    (integrableOn_const measure_Ioo_lt_top.ne).mono' hf.aestronglyMeasurable (ae_of_all _ hBound)
  have hG (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) : g z = ∫ l in Ioo 0 (min (z*t) L), f l := by
    have hz₀ : 0 ≤ z := (zero_lt_one.trans hz).le
    have hl : 0 ≤ min (z*t) L := le_min (mul_nonneg hz₀ ht.le) hL.le
    unfold g physicalRotationTimePair
    rw [← weakRotationVolumePair_eq K hK hIso _ hu.coeFn_toLp hv.coeFn_toLp,
      weakRotationVolumePair_interval hn hl,intervalIntegral.integral_of_le hl,← restrict_Ioo_eq_restrict_Ioc]
    exact integral_congr_ae (ae_of_all _ fun l => (hEq l).symm)
  refine ⟨?_, ?_⟩
  · let S := {q : ℝ × ℝ | q.2 ∈ Ioo 0 (min (q.1*t) L)}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_fst.mul_const t).min measurable_const))
    have hgm : Measurable (fun z => ∫ l in Ioo 0 (min (z*t) L), f l) := by
      have hI := (((hf.comp measurable_snd).indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
      have hEqI (z : ℝ) : (fun l => S.indicator (f ∘ Prod.snd) (z,l)) =
          (Ioo 0 (min (z*t) L)).indicator f := by
        funext l
        by_cases h : l ∈ Ioo 0 (min (z*t) L)
        · rw [indicator_of_mem (show (z,l) ∈ S from h),indicator_of_mem h]
          rfl
        · rw [indicator_of_notMem (show (z,l) ∉ S from h),indicator_of_notMem h]
      simpa only [hEqI,integral_indicator measurableSet_Ioo] using hI
    have hP : Measurable p := measurable_const.div (measurable_id.pow_const 97)
    have hA : ∀ᵐ z ∂volume.restrict (Ioi (1:ℝ)), z ∈ Ioi (1:ℝ) := ae_restrict_mem measurableSet_Ioi
    refine (movingPareto_density_integrable.mul_const (B*L)).mono'
      ((hP.mul hgm).aestronglyMeasurable.congr (hA.mono fun z hz => congrArg (p z * ·) (hG z hz).symm)) ?_
    filter_upwards [hA] with z hz
    have hz₀ : 0 < z := zero_lt_one.trans hz
    have hzB : 0 ≤ p z := by unfold p; positivity
    have hl : 0 ≤ min (z*t) L := le_min (mul_nonneg hz₀.le ht.le) hL.le
    have hp : ‖g z‖ ≤ B*L := by
      rw [hG z hz]
      have hN := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioo 0 (min (z*t) L))) (ae_of_all _ hBound)
      rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hl] at hN
      exact hN.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hB)
    rw [norm_mul,Real.norm_of_nonneg hzB]
    exact mul_le_mul_of_nonneg_left hp hzB
  · refine (setIntegral_congr_fun measurableSet_Ioi (fun z hz => congrArg (p z * ·) (hG z hz))).trans ?_
    exact movingPareto_signed_primitive ht hf (hF L)

end YauGap.Geometry
