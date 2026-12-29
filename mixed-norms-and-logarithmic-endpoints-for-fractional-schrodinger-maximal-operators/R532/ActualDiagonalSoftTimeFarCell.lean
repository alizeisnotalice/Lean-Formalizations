module
public import R532.ActualDiagonalSoftTimeNearSchur
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped ENNReal NNReal Classical Topology BigOperators
noncomputable section

def diagonalSoftTimeFarWeight (δ h x y:ℝ):ℝ:=
  if 2*h < |y-x| then diagonalSoftTimeWeight δ x y else 0
theorem diagonalSoftTimeFarWeight_nonneg {δ:ℝ}(hδ:0<δ)(h x y:ℝ):0≤diagonalSoftTimeFarWeight δ h x y:=by
  unfold diagonalSoftTimeFarWeight
  split <;> simp [diagonalSoftTimeWeight_nonneg hδ]
theorem diagonalSoftTimeFarWeight_le {δ:ℝ}(hδ:0<δ)(h x y:ℝ):diagonalSoftTimeFarWeight δ h x y≤diagonalSoftTimeWeight δ x y:=by
  unfold diagonalSoftTimeFarWeight
  split <;> simp[diagonalSoftTimeWeight_nonneg hδ]
theorem diagonalSoftTimeFarWeight_measurable (δ h:ℝ):Measurable (fun z:ℝ×ℝ=>diagonalSoftTimeFarWeight δ h z.1 z.2):=by
  unfold diagonalSoftTimeFarWeight
  exact Measurable.ite (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_snd.sub measurable_fst))) (diagonalSoftTimeWeight_measurable δ) measurable_const
theorem diagonalSoftTimeFarWeight_integrable {δ:ℝ}(hδ:0<δ)(h x:ℝ):
    Integrable (diagonalSoftTimeFarWeight δ h x):=by
  apply (diagonalSoftTimeWeight_row hδ x).1.mono'
    ((diagonalSoftTimeFarWeight_measurable δ h).comp ((measurable_const (a:=x)).prodMk measurable_id)).aestronglyMeasurable
  exact ae_of_all _ fun y=>by
    change ‖diagonalSoftTimeFarWeight δ h x y‖≤_
    rw[Real.norm_of_nonneg (diagonalSoftTimeFarWeight_nonneg hδ h x y)]
    exact diagonalSoftTimeFarWeight_le hδ h x y
theorem diagonalSoftTimeFarWeight_product_integrable {δ:ℝ}(hδ:0<δ)(h x:ℝ)(g:ℝ→ℝ)(hg:Measurable g)
    (hg0:∀y,0≤g y)(hg1:∀y,g y≤1):
    Integrable (fun y=>diagonalSoftTimeFarWeight δ h x y*g y):=by
  apply (diagonalSoftTimeFarWeight_integrable hδ h x).mono'
    (((diagonalSoftTimeFarWeight_measurable δ h).comp ((measurable_const (a:=x)).prodMk measurable_id)).mul hg).aestronglyMeasurable
  exact ae_of_all _ fun y=>by
    change ‖diagonalSoftTimeFarWeight δ h x y*g y‖≤_
    rw[Real.norm_of_nonneg (mul_nonneg (diagonalSoftTimeFarWeight_nonneg hδ h x y) (hg0 y))]
    exact mul_le_of_le_one_right (diagonalSoftTimeFarWeight_nonneg hδ h x y) (hg1 y)

theorem diagonalSoftTimeFarWeight_compare {δ h:ℝ}(hδ:0<δ)(hh:0≤h){x y z:ℝ}(hyz:|z-y|≤h):
    diagonalSoftTimeFarWeight δ h x y≤8*diagonalSoftTimeWeight δ x z:=by
  by_cases H:2*h < |y-x|
  · rw[diagonalSoftTimeFarWeight,ite_eq_left H]
    have hy:x≠y:=fun he=>by rw[he,sub_self,abs_zero] at H;linarith
    have hz:x≠z:=fun he=>by rw[←he,abs_sub_comm] at hyz;linarith
    have hDist:|z-x|≤2*|y-x|:=(abs_sub_le z y x).trans (by linarith[abs_nonneg (y-x)])
    exact diagonalSoftTimeWeight_compare hδ hy hz hDist
  · simp[diagonalSoftTimeFarWeight,H,diagonalSoftTimeWeight_nonneg hδ]

/-- Actual far-cell averaging. The mass density premise is on the
same real measurable cell, not a substituted lattice weight. -/
theorem diagonalSoftTimeFar_cell {δ h:ℝ}(hδ:0<δ)(hh:0≤h)(C:Set ℝ)(hC:MeasurableSet C)
    (hV:volume C≠⊤)(hDiam:∀y∈C,∀z∈C,|z-y|≤h)
    (g:ℝ→ℝ)(hg:Measurable g)(hg0:∀y,0≤g y)(hg1:∀y,g y≤1)
    (q:ℝ)(_hq:0≤q)(hMass:(∫y in C,g y)≤q*volume.real C)(x:ℝ):
    (∫y in C,diagonalSoftTimeFarWeight δ h x y*g y)≤8*q*(∫z in C,diagonalSoftTimeWeight δ x z):=by
  have hI:Integrable (diagonalSoftTimeWeight δ x):=(diagonalSoftTimeWeight_row hδ x).1
  have hF:=diagonalSoftTimeFarWeight_product_integrable hδ h x g hg hg0 hg1
  have hN:0≤∫z in C,diagonalSoftTimeWeight δ x z:=integral_nonneg (diagonalSoftTimeWeight_nonneg hδ x)
  by_cases hZ:volume.real C=0
  · have hZero:volume C=0:=by
      rw[←ENNReal.ofReal_toReal hV]
      change ENNReal.ofReal (volume.real C)=0
      rw[hZ,ENNReal.ofReal_zero]
    simp[Measure.restrict_eq_zero.mpr hZero]
  have hM:0<volume.real C:=lt_of_le_of_ne measureReal_nonneg (Ne.symm hZ)
  have : IsFiniteMeasure (volume.restrict C):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hV⟩
  have hG:IntegrableOn g C:=(integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun y=>by rw[Real.norm_of_nonneg (hg0 y)];exact hg1 y)
  have hPt:∀y∈C,diagonalSoftTimeFarWeight δ h x y≤8*(∫z in C,diagonalSoftTimeWeight δ x z)/volume.real C:=by
    intro y hy
    apply (le_div_iff₀ hM).mpr
    have H:=setIntegral_mono_on (integrable_const (diagonalSoftTimeFarWeight δ h x y))
      (hI.integrableOn.const_mul 8) hC (fun z hz=>diagonalSoftTimeFarWeight_compare hδ hh (hDiam y hy z hz))
    rw[setIntegral_const,smul_eq_mul,integral_const_mul] at H
    simpa[mul_comm] using H
  calc
    _≤∫y in C,(8*(∫z in C,diagonalSoftTimeWeight δ x z)/volume.real C)*g y:=
      setIntegral_mono_on hF.integrableOn (hG.const_mul _) hC
        (fun y hy=>mul_le_mul_of_nonneg_right (hPt y hy) (hg0 y))
    _=(8*(∫z in C,diagonalSoftTimeWeight δ x z)/volume.real C)*(∫y in C,g y):=integral_const_mul _ _
    _≤(8*(∫z in C,diagonalSoftTimeWeight δ x z)/volume.real C)*(q*volume.real C):=
      mul_le_mul_of_nonneg_left hMass (by positivity)
    _=_:=by field_simp [hM.ne']
end
end R532
