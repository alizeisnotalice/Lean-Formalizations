module
public import R532.ShortInteriorUnitPhysical

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInterior_glideObserve_time_continuous (α:ℝ)(f:GlideSchwartz)(x:ℝ):
    Continuous (fun t:ℝ=>glideObserve α t f x):=by
  let F:=fun t η:ℝ=>Complex.exp ((↑(2*Real.pi*(η*x)):ℂ)*Complex.I)*(glidePhase α t η*(𝓕 f) η)
  have he:(fun t:ℝ=>glideObserve α t f x)=fun t=>∫η,F t η:=by
    funext t
    unfold glideObserve glideWaveFourier
    rw [Real.fourierInv_eq']
    simp only [Real.inner_apply,smul_eq_mul,F]
  rw [he]
  apply continuous_of_dominated (bound:=fun η=>‖(𝓕 f) η‖)
  · intro t
    exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
      ((glidePhase_measurable α t).aestronglyMeasurable.mul (𝓕 f).continuous.aestronglyMeasurable))
  · intro t
    exact ae_of_all _ (fun η=>by unfold F;rw [norm_mul,norm_mul,glidePhase_norm,Complex.norm_exp];simp)
  · exact (𝓕 f).integrable.norm
  · exact ae_of_all _ (fun η=>by unfold F glidePhase;fun_prop)

/-- Rational clipped time, literally the endpoint observation set. -/
def shortInteriorUnitTime (t:ℝ):ℝ:=max (-1) (min 1 t)

def shortInteriorPhysicalMaximal (α s γ:ℝ)(g:GlideSchwartz)(x:ℝ):ℝ≥0∞:=
  ⨆t:ℚ,ENNReal.ofReal ‖shortInteriorPhysicalObserve α s γ (shortInteriorUnitTime (t:ℝ)) x g‖

theorem shortInterior_physical_max_le {α s γ t:ℝ}(ht:|t|≤1)(f:GlideSchwartz)(x:ℝ):
    ENNReal.ofReal ‖glideObserve α t f x‖≤ shortInteriorPhysicalMaximal α s γ (shortWeightedInput s γ f) x:=by
  let L:=shortInteriorPhysicalMaximal α s γ (shortWeightedInput s γ f) x
  let F:=fun t:ℝ=>ENNReal.ofReal ‖glideObserve α (shortInteriorUnitTime t) f x‖
  have hg:Continuous F:=ENNReal.continuous_ofReal.comp
    (((shortInterior_glideObserve_time_continuous α f x).comp (continuous_const.max (continuous_const.min continuous_id))).norm)
  have H:∀t:ℝ,F t≤L:=by
    intro t
    refine Rat.denseRange_cast.induction_on t (isClosed_le hg continuous_const) ?_
    intro r
    unfold F L shortInteriorPhysicalMaximal
    rw [←shortInteriorPhysicalObserve_eq α s γ]
    exact le_iSup (fun q:ℚ=>ENNReal.ofReal ‖shortInteriorPhysicalObserve α s γ (shortInteriorUnitTime (q:ℝ)) x (shortWeightedInput s γ f)‖) r
  have Ht:=H t
  unfold F shortInteriorUnitTime at Ht
  rwa [min_eq_right (abs_le.mp ht).2,max_eq_right (abs_le.mp ht).1] at Ht

theorem shortInterior_physical_max_measurable (α s γ:ℝ)(g:GlideSchwartz):
    Measurable (shortInteriorPhysicalMaximal α s γ g):=by
  let f:=shortWeightedInput (-s) (-γ) g
  have he:shortWeightedInput s γ f=g:=by
    unfold f
    simpa using shortWeightedInverse (-s) (-γ) g
  rw [←he]
  unfold shortInteriorPhysicalMaximal
  apply Measurable.iSup
  intro t
  have h: (fun x=>shortInteriorPhysicalObserve α s γ (shortInteriorUnitTime (t:ℝ)) x (shortWeightedInput s γ f))
    =glideObserve α (shortInteriorUnitTime (t:ℝ)) f:=funext (fun x=>shortInteriorPhysicalObserve_eq α s γ _ x f)
  simp only [shortInteriorPhysicalObserve_eq]
  exact (glideObserve_continuous α _ f).norm.measurable.ennreal_ofReal

theorem shortInterior_difference_le_twice_physical (α s γ:ℝ)(f:GlideSchwartz)(x:ℝ):
    shortDifferenceMaximal α 1 f x≤2*shortInteriorPhysicalMaximal α s γ (shortWeightedInput s γ f) x:=by
  unfold shortDifferenceMaximal
  apply iSup_le
  intro t
  have h1:=shortInterior_physical_max_le (α:=α) (s:=s) (γ:=γ) t.property f x
  have h0:=shortInterior_physical_max_le (s:=s) (γ:=γ) (α:=α) (t:=0) (by norm_num) f x
  rw [shortInterior_glideObserve_zero] at h0
  unfold shortDifferenceObserve
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),two_mul]
  exact add_le_add h1 h0

theorem shortInterior_physical_unit_callback {α s γ p q:ℝ}(hp:0<p)(hq:0<q)
    (h:∃C>0,∀g:GlideSchwartz,eLpNorm (shortInteriorPhysicalMaximal α s γ g) (ENNReal.ofReal q) volume≤ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume):
    ShortInteriorUnitWeighted α s γ p q:=by
  obtain ⟨C,hC,h⟩:=h
  refine ⟨2*C,by positivity,?_⟩
  intro f
  let g:=shortWeightedInput s γ f
  let M:=shortInteriorPhysicalMaximal α s γ g
  have hM:Measurable M:=shortInterior_physical_max_measurable α s γ g
  have hE:eLpNorm M (ENNReal.ofReal q) volume=(∫⁻x,M x^q)^(1/q):=by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hq]) ENNReal.ofReal_ne_top hM.aestronglyMeasurable,ENNReal.toReal_ofReal hq.le]
    simp
  unfold shortInteriorMaxNorm
  have hB: (∫⁻x,shortDifferenceMaximal α 1 f x ^ q)^(1/q) ≤ (∫⁻x,(2*M x)^q)^(1/q):=
    ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (shortInterior_difference_le_twice_physical α s γ f x) hq.le)) (by positivity)
  refine hB.trans ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul _ (hM.pow_const _)]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show q*(1/q)=1 by field_simp,ENNReal.rpow_one,←hE]
  have H:=mul_le_mul_right (h g) (2:ℝ≥0∞)
  rw [←shortInteriorLpNorm_eq_eLpNorm hp,←mul_assoc,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)] at H
  simpa only [ENNReal.ofReal_ofNat] using H

theorem shortInterior_physical_zero_unit_callback {α s p q:ℝ}(hp:0<p)(hq:0<q)
    (h:∃C>0,∀g:GlideSchwartz,eLpNorm (shortInteriorPhysicalMaximal α s 0 g) (ENNReal.ofReal q) volume≤ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume):
    ShortInteriorUnitBound α s p q :=
  shortInterior_physical_unit_callback hp hq h

end
end R532
