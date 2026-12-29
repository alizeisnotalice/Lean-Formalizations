module
public import R532.OtherEdge.LPSquareL2
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter CFJLZ36
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

def lpEnergy (s:ℝ)(I:Finset ℕ)(f:ℝ→ℂ)(x:ℝ):ℝ:=
  ∑j∈I,‖lpConvolution s j f x‖^2

def lpMagnitude (s:ℝ)(I:Finset ℕ)(f:ℝ→ℂ)(x:ℝ):ℝ:=
  Real.sqrt (lpEnergy s I f x)

def lpAbsoluteSum (s:ℝ)(I:Finset ℕ)(f:ℝ→ℂ)(x:ℝ):ℝ:=
  ∑j∈I,‖lpConvolution s j f x‖

theorem lpEnergy_nonneg (s:ℝ)(I:Finset ℕ)(f:ℝ→ℂ)(x:ℝ):0≤lpEnergy s I f x:=
  Finset.sum_nonneg (fun _ _=>sq_nonneg _)

theorem lpMagnitude_nonneg (s:ℝ)(I:Finset ℕ)(f:ℝ→ℂ)(x:ℝ):0≤lpMagnitude s I f x:=
  Real.sqrt_nonneg _

theorem lpMagnitude_sq (s:ℝ)(I:Finset ℕ)(f:ℝ→ℂ)(x:ℝ):lpMagnitude s I f x ^2=lpEnergy s I f x:=
  Real.sq_sqrt (lpEnergy_nonneg _ _ _ _)

theorem lpMagnitude_le_sum (s:ℝ)(I:Finset ℕ)(f:ℝ→ℂ)(x:ℝ):
    lpMagnitude s I f x≤lpAbsoluteSum s I f x:=by
  have h:lpEnergy s I f x≤(lpAbsoluteSum s I f x)^2:=Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _=>norm_nonneg _)
  have h0:0≤lpAbsoluteSum s I f x:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  nlinarith [lpMagnitude_sq s I f x,lpMagnitude_nonneg s I f x]

theorem lpMagnitude_measurable {s:ℝ}(hs:0<s)(I:Finset ℕ){f:ℝ→ℂ}(hf:Measurable f):Measurable (lpMagnitude s I f):=
  Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ (fun j _=>(lpConvolution_measurable hs j hf).norm.pow_const _))

theorem lpAbsoluteSum_measurable {s:ℝ}(hs:0<s)(I:Finset ℕ){f:ℝ→ℂ}(hf:Measurable f):Measurable (lpAbsoluteSum s I f):=
  Finset.measurable_sum _ (fun j _=>(lpConvolution_measurable hs j hf).norm)

theorem lpEnergy_enorm (s:ℝ)(I:Finset ℕ)(f:ℝ→ℂ)(x:ℝ):ENNReal.ofReal (lpEnergy s I f x)=∑j∈I,‖lpConvolution s j f x‖ₑ^(2:ℝ):=by
  unfold lpEnergy
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),Real.rpow_two]

theorem lpAbsoluteSum_enorm (s:ℝ)(I:Finset ℕ)(f:ℝ→ℂ)(x:ℝ):ENNReal.ofReal (lpAbsoluteSum s I f x)=∑j∈I,‖lpConvolution s j f x‖ₑ:=by
  unfold lpAbsoluteSum
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  simp_rw [←ofReal_norm]

theorem lpMagnitude_L2 {s:ℝ}(hs:0<s)(I:Finset ℕ){f:ℝ→ℂ}(hf:Measurable f)(hI:Integrable f)(h2:MemLp f 2):
    (∫⁻x,ENNReal.ofReal (lpMagnitude s I f x ^2))≤ENNReal.ofReal (4*((2:ℝ)^s)^2)*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  simp_rw [lpMagnitude_sq,lpEnergy_enorm]
  have he(x:ℂ):ENNReal.ofReal (‖x‖^2)=‖x‖ₑ^(2:ℝ):=by rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),Real.rpow_two]
  simp_rw [he]
  exact lpConvolution_L2 hs I hf hI h2

theorem lpConvolution_add {s:ℝ}(hs:0<s)(j:ℕ){f g:ℝ→ℂ}(hf:Integrable f)(hg:Integrable g)(x:ℝ):
    lpConvolution s j (f+g) x=lpConvolution s j f x+lpConvolution s j g x:=by
  unfold lpConvolution
  simp only [Pi.add_apply,mul_add]
  exact integral_add (lpConvolution_integrand hs j hf x) (lpConvolution_integrand hs j hg x)

theorem lpMagnitude_split {s:ℝ}(hs:0<s)(I:Finset ℕ){f g:ℝ→ℂ}(hf:Integrable f)(hg:Integrable g)(x:ℝ):
    lpMagnitude s I (f+g) x^2≤2*(lpMagnitude s I f x^2+lpMagnitude s I g x^2):=by
  simp only [lpMagnitude_sq,lpEnergy,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [lpConvolution_add hs j hf hg]
  have h:=norm_add_le (lpConvolution s j f x) (lpConvolution s j g x)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖lpConvolution s j f x‖-‖lpConvolution s j g x‖)]

theorem lpMagnitude_large_split {s:ℝ}(hs:0<s)(I:Finset ℕ){f g:ℝ→ℂ}(hf:Integrable f)(hg:Integrable g){t x:ℝ}(ht:0<t)
    (h:2*t<lpMagnitude s I (f+g) x):
    t<lpMagnitude s I f x ∨ t<lpMagnitude s I g x:=by
  by_contra hh
  push_neg at hh
  have h1:=pow_le_pow_left₀ (lpMagnitude_nonneg s I f x) hh.1 2
  have h2:=pow_le_pow_left₀ (lpMagnitude_nonneg s I g x) hh.2 2
  have h3:=pow_lt_pow_left₀ h (by positivity:0≤2*t) (by norm_num:2≠0)
  nlinarith [lpMagnitude_split hs I hf hg x]

end
end R532.OtherEdge
