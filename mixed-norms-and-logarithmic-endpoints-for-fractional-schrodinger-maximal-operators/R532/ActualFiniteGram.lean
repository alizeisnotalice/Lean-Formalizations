module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Norm

@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFinite_integrable {X:Type*}[MeasurableSpace X](μ:Measure X)[IsFiniteMeasure μ]
    (f:X→ℂ)(hf:Measurable f){C:ℝ}(hB:∀x,‖f x‖≤C):Integrable f μ:=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hB)

/-- Actual finite-measure triple Fubini rotation for a jointly measurable
bounded complex integrand. No independence assumptions. -/
theorem actualFiniteTriple_swap {X Y Z:Type*}[MeasurableSpace X][MeasurableSpace Y][MeasurableSpace Z]
    (μ:Measure X)(ν:Measure Y)(ρ:Measure Z)[IsFiniteMeasure μ][IsFiniteMeasure ν][IsFiniteMeasure ρ]
    (F:X→Y→Z→ℂ)(hF:Measurable (fun q:X×Y×Z=>F q.1 q.2.1 q.2.2))
    {C:ℝ}(hC:∀x y z,‖F x y z‖≤C):
    (∫x,∫y,∫z,F x y z∂ρ∂ν∂μ)=∫y,∫z,∫x,F x y z∂μ∂ρ∂ν:=by
  let G: X×Y→ℂ:=fun q=>∫z,F q.1 q.2 z∂ρ
  have hG:Measurable G:=by
    have H:Measurable (fun q:(X×Y)×Z=>F q.1.1 q.1.2 q.2):=
      hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact H.stronglyMeasurable.integral_prod_right'.measurable
  have hBound(q:X×Y):‖G q‖≤C*ρ.real univ:=by
    exact norm_integral_le_of_norm_le_const (μ:=ρ) (ae_of_all _ fun z=>hC q.1 q.2 z)
  have hI:Integrable G (μ.prod ν):=actualFinite_integrable _ _ hG hBound
  have hSwap:∫x,∫y,G (x,y)∂ν∂μ=∫y,∫x,G (x,y)∂μ∂ν:=
    integral_integral_swap (f:=fun x y=>G (x,y)) hI
  calc
    _=∫y,∫x,∫z,F x y z∂ρ∂μ∂ν:=hSwap
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by
        have hY:Measurable (fun q:X×Z=>F q.1 y q.2):=
          hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
        exact integral_integral_swap (f:=fun x z=>F x y z)
          (actualFinite_integrable _ _ hY (fun q=>hC q.1 y q.2))

def actualFiniteAdjoint {X Z:Type*}[MeasurableSpace X](μ:Measure X)
    (k:X→Z→ℂ)(h:X→ℂ)(z:Z):ℂ:=
  ∫x,(starRingEnd ℂ) (k x z)*h x∂μ

def actualFiniteGramKernel {X Z:Type*}[MeasurableSpace Z](ν:Measure Z)
    (k:X→Z→ℂ)(x y:X):ℂ:=∫z,k x z*(starRingEnd ℂ) (k y z)∂ν

theorem actualFiniteAdjoint_measurable {X Z:Type*}[MeasurableSpace X][MeasurableSpace Z]
    (μ:Measure X)[IsFiniteMeasure μ](k:X→Z→ℂ)(h:X→ℂ)
    (hk:Measurable (uncurry k))(hh:Measurable h):
    Measurable (actualFiniteAdjoint μ k h):=by
  have H:Measurable (fun q:X×Z=>(starRingEnd ℂ) (k q.1 q.2)*h q.1):=
    (Complex.continuous_conj.measurable.comp hk).mul (hh.comp measurable_fst)
  exact H.stronglyMeasurable.integral_prod_left'.measurable

/-- Gram identity for the true finite-measure adjoint integral. The
quadratic norm equals the real part of the actual integrated TT-star
kernel pair. Uses actual Bochner integrals and Fubini. -/
theorem actualFiniteGram_identity {X Z:Type*}[MeasurableSpace X][MeasurableSpace Z]
    (μ:Measure X)(ν:Measure Z)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (k:X→Z→ℂ)(h:X→ℂ)(hk:Measurable (uncurry k))(hh:Measurable h)
    {B D:ℝ}(hB:0≤B)(hD:0≤D)(hkB:∀x z,‖k x z‖≤B)(hhD:∀x,‖h x‖≤D):
    (∫z,‖actualFiniteAdjoint μ k h z‖^2∂ν)=
      ∫x,∫y,((starRingEnd ℂ) (h x)*actualFiniteGramKernel ν k x y*h y).re∂μ∂μ:=by
  let F:Z→X→X→ℂ:=fun z x y=>
    (starRingEnd ℂ) (h x)*k x z*((starRingEnd ℂ) (k y z))*h y
  have hF:Measurable (fun q:Z×X×X=>F q.1 q.2.1 q.2.2):=by
    exact (((Complex.continuous_conj.measurable.comp (hh.comp measurable_snd.fst)).mul
      (hk.comp (measurable_snd.fst.prodMk measurable_fst))).mul
      (Complex.continuous_conj.measurable.comp (hk.comp (measurable_snd.snd.prodMk measurable_fst)))).mul
      (hh.comp measurable_snd.snd)
  have hFB(z x y):‖F z x y‖≤D*B*B*D:=by
    unfold F
    simp only [norm_mul,Complex.norm_conj]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hhD x) (hkB x z) (norm_nonneg _) hD)
      (hkB y z) (norm_nonneg _) (mul_nonneg hD hB)) (hhD y) (norm_nonneg _) (by positivity)
  have hPair(z:Z):
      ((‖actualFiniteAdjoint μ k h z‖^2:ℝ):ℂ)=∫x,∫y,F z x y∂μ∂μ:=by
    let g:=actualFiniteAdjoint μ k h z
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,mul_comm g]
    change (starRingEnd ℂ) (∫x,(starRingEnd ℂ) (k x z)*h x∂μ)*
      (∫y,(starRingEnd ℂ) (k y z)*h y∂μ)=_
    rw [←integral_conj,←integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      simp only [map_mul,Complex.conj_conj]
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by unfold F;ring
  have hPair₂(x y:X):∫z,F z x y∂ν=(starRingEnd ℂ) (h x)*actualFiniteGramKernel ν k x y*h y:=by
    unfold actualFiniteGramKernel
    rw [mul_assoc,←integral_mul_const,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by unfold F;ring
  have hEq:∫z,((‖actualFiniteAdjoint μ k h z‖^2:ℝ):ℂ)∂ν=
      ∫x,∫y,(starRingEnd ℂ) (h x)*actualFiniteGramKernel ν k x y*h y∂μ∂μ:=by
    simp_rw [hPair]
    rw [actualFiniteTriple_swap ν μ μ F hF hFB]
    simp_rw [hPair₂]
  -- Real parts commute with the genuine integrals (also for the
  -- integrated Gram kernel).
  have hI:Integrable (fun z=>((‖actualFiniteAdjoint μ k h z‖^2:ℝ):ℂ)) ν:=by
    refine actualFinite_integrable ν _ ?_ (C:=((B*D)*μ.real univ)^2) ?_
    · exact Complex.continuous_ofReal.measurable.comp ((actualFiniteAdjoint_measurable μ k h hk hh).norm.pow_const _)
    · intro z
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x=>by
        rw [norm_mul,Complex.norm_conj]
        exact mul_le_mul (hkB x z) (hhD x) (norm_nonneg _) hB)
  have hI₂:∀x,Integrable (fun y=>(starRingEnd ℂ) (h x)*actualFiniteGramKernel ν k x y*h y) μ:=by
    intro x
    have H:Measurable (fun q:X×Z=>F q.2 x q.1):=hF.comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
    have H':Measurable (fun y=>∫z,F z x y∂ν):=H.stronglyMeasurable.integral_prod_right'.measurable
    simp_rw [hPair₂] at H'
    apply actualFinite_integrable _ _ H'
    intro y
    rw [←hPair₂]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun z=>hFB z x y)
  have hI₃:Integrable (fun x=>∫y,(starRingEnd ℂ) (h x)*actualFiniteGramKernel ν k x y*h y∂μ) μ:=by
    have H:Measurable (fun q:(X×X)×Z=>F q.2 q.1.1 q.1.2):=hF.comp
      (measurable_snd.prodMk (measurable_fst.fst.prodMk measurable_fst.snd))
    have H':Measurable (fun q:X×X=>∫z,F z q.1 q.2∂ν):=H.stronglyMeasurable.integral_prod_right'.measurable
    simp_rw [hPair₂] at H'
    exact actualFinite_integrable _ _ H'.stronglyMeasurable.integral_prod_right'.measurable
      (fun x=>norm_integral_le_of_norm_le_const (ae_of_all _ fun y=>by
        rw [←hPair₂]
        exact norm_integral_le_of_norm_le_const (ae_of_all _ fun z=>hFB z x y)))
  have hRe:=congrArg Complex.re hEq
  change RCLike.re (∫z,((‖actualFiniteAdjoint μ k h z‖^2:ℝ):ℂ)∂ν)=
    RCLike.re (∫x,∫y,(starRingEnd ℂ) (h x)*actualFiniteGramKernel ν k x y*h y∂μ∂μ) at hRe
  rw [←integral_re hI,←integral_re hI₃] at hRe
  have hLeft:(∫z,RCLike.re ((‖actualFiniteAdjoint μ k h z‖^2:ℝ):ℂ)∂ν)=∫z,‖actualFiniteAdjoint μ k h z‖^2∂ν:=by
    apply integral_congr_ae;exact ae_of_all _ fun z=>Complex.ofReal_re _
  rw [hLeft] at hRe
  refine hRe.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun x=> (integral_re (hI₂ x)).symm

end
end R532
