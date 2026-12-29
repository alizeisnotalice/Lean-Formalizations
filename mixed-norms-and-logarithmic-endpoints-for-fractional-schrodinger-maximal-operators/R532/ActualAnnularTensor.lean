module
public import R532.ActualAnnularBilinearSchur

@[expose] public section
namespace R532
open MeasureTheory Set Function
open scoped ENNReal NNReal ComplexConjugate
noncomputable section

def annularTensorKernel {X Z W:Type*}(k:X→Z→ℂ)(l:X→W→ℂ)(x:X)(p:Z×W):ℂ:=
  k x p.1*l x p.2
def annularTensorInput {Z W:Type*}(g:Z→ℂ)(f:W→ℂ)(p:Z×W):ℂ:=g p.1*f p.2

theorem annularTensor_measurable {X Z W:Type*}[MeasurableSpace X][MeasurableSpace Z][MeasurableSpace W]
    (k:X→Z→ℂ)(l:X→W→ℂ)(hk:Measurable (uncurry k))(hl:Measurable (uncurry l)):
    Measurable (uncurry (annularTensorKernel k l)):=
  (hk.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (hl.comp (measurable_fst.prodMk measurable_snd.snd))

theorem annularTensor_gram {X Z W:Type*}[MeasurableSpace Z][MeasurableSpace W]
    (ν:Measure Z)(ρ:Measure W)[SFinite ν][SFinite ρ](k:X→Z→ℂ)(l:X→W→ℂ)(x y:X):
    actualFiniteGramKernel (ν.prod ρ) (annularTensorKernel k l) x y=
      actualFiniteGramKernel ν k x y*actualFiniteGramKernel ρ l x y:=by
  unfold actualFiniteGramKernel annularTensorKernel
  rw[←integral_prod_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p=>by
    dsimp only
    rw[map_mul]
    ring

theorem annularTensor_forward {X Z W:Type*}[MeasurableSpace Z][MeasurableSpace W]
    (ν:Measure Z)(ρ:Measure W)[SFinite ν][SFinite ρ](k:X→Z→ℂ)(l:X→W→ℂ)(g:Z→ℂ)(f:W→ℂ)(x:X):
    annularFiniteForward (ν.prod ρ) (annularTensorKernel k l) (annularTensorInput g f) x=
      annularFiniteForward ν k g x*annularFiniteForward ρ l f x:=by
  unfold annularFiniteForward annularTensorKernel annularTensorInput
  rw[←integral_prod_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p=>by dsimp only;ring

theorem annularTensor_memLp {Z W:Type*}[MeasurableSpace Z][MeasurableSpace W]
    (ν:Measure Z)(ρ:Measure W)[SFinite ν][SFinite ρ](g:Z→ℂ)(f:W→ℂ)
    (hg:Measurable g)(hf:Measurable f)(hg2:MemLp g 2 ν)(hf2:MemLp f 2 ρ):
    MemLp (annularTensorInput g f) 2 (ν.prod ρ):=by
  apply (memLp_two_iff_integrable_sq_norm ((hg.comp measurable_fst).mul (hf.comp measurable_snd)).aestronglyMeasurable).mpr
  have H:=hg2.norm.integrable_sq.mul_prod hf2.norm.integrable_sq
  apply H.congr
  exact ae_of_all _ fun p=>by change ‖g p.1‖^2*‖f p.2‖^2=‖g p.1*f p.2‖^2;rw[norm_mul,mul_pow]

theorem annularTensor_norm_square {Z W:Type*}[MeasurableSpace Z][MeasurableSpace W]
    (ν:Measure Z)(ρ:Measure W)[SFinite ν][SFinite ρ](g:Z→ℂ)(f:W→ℂ):
    (∫p,‖annularTensorInput g f p‖^2∂(ν.prod ρ))=(∫z,‖g z‖^2∂ν)*(∫w,‖f w‖^2∂ρ):=by
  rw[←integral_prod_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p=>by change ‖g p.1*f p.2‖^2=‖g p.1‖^2*‖f p.2‖^2;rw[norm_mul,mul_pow]

end
end R532
