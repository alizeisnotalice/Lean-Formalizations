module
public import R532.ActualAnnularGramSchur

@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal ComplexConjugate
noncomputable section

def annularFiniteForward {X Z:Type*}[MeasurableSpace Z](ν:Measure Z)
    (k:X→Z→ℂ)(g:Z→ℂ)(x:X):ℂ:=∫z,k x z*g z∂ν

theorem annularForward_measurable {X Z:Type*}[MeasurableSpace X][MeasurableSpace Z]
    (ν:Measure Z)[IsFiniteMeasure ν](k:X→Z→ℂ)(g:Z→ℂ)
    (hk:Measurable (uncurry k))(hg:Measurable g):
    Measurable (annularFiniteForward ν k g):=by
  have H:Measurable (fun p:X×Z=>k p.1 p.2*g p.2):=hk.mul (hg.comp measurable_snd)
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem annularForward_bound {X Z:Type*}[MeasurableSpace Z](ν:Measure Z)
    (k:X→Z→ℂ)(g:Z→ℂ)(B:ℝ)(hB:0≤B)(hK:∀x z,‖k x z‖≤B)(hk:∀x,Measurable (k x))(hg:Integrable g ν)(x:X):
    ‖annularFiniteForward ν k g x‖≤B*(∫z,‖g z‖∂ν):=by
  unfold annularFiniteForward
  refine (norm_integral_le_integral_norm _).trans ?_
  rw[←integral_const_mul]
  have hInt:Integrable (fun z=>k x z*g z) ν:=by
    apply (hg.norm.const_mul B).mono' ((hk x).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    filter_upwards with z
    change ‖k x z*g z‖≤B*‖g z‖
    rw[norm_mul]
    exact mul_le_mul_of_nonneg_right (hK x z) (norm_nonneg _)
  exact integral_mono_ae hInt.norm (hg.norm.const_mul B) (ae_of_all _ fun z=>by
    change ‖k x z*g z‖≤B*‖g z‖
    rw[norm_mul];exact mul_le_mul_of_nonneg_right (hK x z) (norm_nonneg _))

end
end R532
