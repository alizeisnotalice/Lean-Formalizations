module
public import R529.TensorWalsh
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section
namespace R529
open Set MeasureTheory Filter
open scoped BigOperators Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000

variable {X E:Type*}[MeasurableSpace X][NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def normalizedMean (μ:Measure X)(f:X→E):E:=(μ Set.univ).toReal⁻¹ • ∫x,f x ∂μ

lemma normalizedMean_integral (μ:Measure X)(hm:0<(μ Set.univ).toReal)(f:X→E):
    (μ Set.univ).toReal • normalizedMean μ f=∫x,f x ∂μ:=by
  rw [normalizedMean,smul_smul,mul_inv_cancel₀ hm.ne',one_smul]

lemma normalizedMean_norm_le (μ:Measure X)[IsFiniteMeasure μ]
    (hm:0<(μ Set.univ).toReal){f:X→E}(hf:Integrable f μ){C:ℝ}
    (hC:∀ᵐx ∂μ,‖f x‖≤C):‖normalizedMean μ f‖≤C:=by
  rw [normalizedMean,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm)]
  calc
    _≤(μ Set.univ).toReal⁻¹*(∫x,‖f x‖ ∂μ):=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm f) (by positivity)
    _≤(μ Set.univ).toReal⁻¹*(∫x,C ∂μ):=
      mul_le_mul_of_nonneg_left (integral_mono_ae hf.norm (integrable_const _) hC) (by positivity)
    _=_:=by rw [integral_const,smul_eq_mul,measureReal_def];field_simp [hm.ne']

lemma normalizedMean_sub_const (μ:Measure X)[IsFiniteMeasure μ](hm:0<(μ Set.univ).toReal)
    {f:X→E}(hf:Integrable f μ)(c:E):
    normalizedMean μ (fun x=>f x-c)=normalizedMean μ f-c:=by
  rw [normalizedMean,integral_sub hf (integrable_const _),smul_sub,integral_const,smul_smul,measureReal_def,
    inv_mul_cancel₀ hm.ne',one_smul,normalizedMean]

lemma normalizedMean_inner (μ:Measure X){f:X→E}(hf:Integrable f μ)(v:E):
    inner ℝ v (normalizedMean μ f) =
      (μ Set.univ).toReal⁻¹ * ∫x,inner ℝ v (f x) ∂μ:=by
  rw [normalizedMean,real_inner_smul_right]
  congr 1
  exact ((innerSL ℝ v).integral_comp_comm hf).symm

/-- Variance inequality on any finite positive measure, proved by expanding
the integral of the squared distance from the actual mean. -/
lemma normalizedMean_sq_le (μ:Measure X)[IsFiniteMeasure μ](hm:0<(μ Set.univ).toReal)
    {f:X→E}(hf:Integrable f μ)(hs:Integrable (fun x=>‖f x‖^2) μ):
    (μ Set.univ).toReal * ‖normalizedMean μ f‖^2≤∫x,‖f x‖^2 ∂μ:=by
  let c:=normalizedMean μ f
  have hI:Integrable (fun x=>inner ℝ c (f x)) μ:=(innerSL ℝ c).integrable_comp hf
  have h0:0≤∫x,‖f x-c‖^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  simp_rw [norm_sub_sq_real] at h0
  have he (x:X):inner ℝ (f x) c=inner ℝ c (f x):=real_inner_comm _ _
  simp_rw [he] at h0
  rw [integral_add (f:=fun x=>‖f x‖^2-2*inner ℝ c (f x)) (g:=fun _=>‖c‖^2) (hs.sub (hI.const_mul 2)) (integrable_const _),integral_sub (f:=fun x=>‖f x‖^2) (g:=fun x=>2*inner ℝ c (f x)) hs (hI.const_mul 2),
    integral_const_mul,integral_const,smul_eq_mul,measureReal_def] at h0
  have hi: ∫x,inner ℝ c (f x) ∂μ=(μ Set.univ).toReal*‖c‖^2:=by
    change (∫x,(innerSL ℝ c) (f x) ∂μ)=_
    rw [(innerSL ℝ c).integral_comp_comm hf,← normalizedMean_integral μ hm f]
    change inner ℝ c ((μ Set.univ).toReal • c) = _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [hi] at h0
  change (μ Set.univ).toReal*‖c‖^2≤_
  linarith

end
end R529
