module
public import R532.ActualCFJLZStieltjesReal
public import Mathlib.Analysis.Complex.Norm

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Interval

theorem stieltjes_complex_bound {a b A:ℝ}(hab:a ≤ b)(hA:0 ≤ A)(f m:ℝ → ℂ)
    (hf:IntervalIntegrable f volume a b)(hm:ContDiff ℝ 1 m)(hmb:m b=0)
    (hP:∀x∈Icc a b,‖∫t in a..x,f t‖ ≤ A):
    ‖∫t in a..b,m t*f t‖ ≤ 4*A*(∫t in a..b,‖deriv m t‖) :=by
  let fr:=fun t=>(f t).re
  let fi:=fun t=>(f t).im
  let mr:=fun t=>(m t).re
  let mi:=fun t=>(m t).im
  have hfr:IntervalIntegrable fr volume a b:=⟨hf.1.re,hf.2.re⟩
  have hfi:IntervalIntegrable fi volume a b:=⟨hf.1.im,hf.2.im⟩
  have hmr:ContDiff ℝ 1 mr:=Complex.reCLM.contDiff.comp hm
  have hmi:ContDiff ℝ 1 mi:=Complex.imCLM.contDiff.comp hm
  have hmr0:mr b=0:=by simp [mr,hmb]
  have hmi0:mi b=0:=by simp [mi,hmb]
  have hPr:∀x∈Icc a b,|∫t in a..x,fr t| ≤ A:=by
    intro x hx
    have h:=hf.mono_set (by rw [uIcc_of_le hx.1,uIcc_of_le hab];exact Icc_subset_Icc le_rfl hx.2)
    change |∫t in a..x,RCLike.re (f t)| ≤ A
    rw [intervalIntegral.intervalIntegral_re h]
    exact (Complex.abs_re_le_norm _).trans (hP x hx)
  have hPi:∀x∈Icc a b,|∫t in a..x,fi t| ≤ A:=by
    intro x hx
    have h:=hf.mono_set (by rw [uIcc_of_le hx.1,uIcc_of_le hab];exact Icc_subset_Icc le_rfl hx.2)
    change |∫t in a..x,RCLike.im (f t)| ≤ A
    rw [intervalIntegral.intervalIntegral_im h]
    exact (Complex.abs_im_le_norm _).trans (hP x hx)
  have hderR:∀t,deriv mr t=(deriv m t).re:=by
    intro t
    have h:HasDerivAt m (deriv m t) t:=(hm.differentiable (by norm_num) t).hasDerivAt
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).deriv
  have hderI:∀t,deriv mi t=(deriv m t).im:=by
    intro t
    have h:HasDerivAt m (deriv m t) t:=(hm.differentiable (by norm_num) t).hasDerivAt
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h).deriv
  have hIntN:IntervalIntegrable (fun t=>‖deriv m t‖) volume a b:=
    (hm.continuous_deriv (by norm_num)).norm.intervalIntegrable _ _
  have hDR:(∫t in a..b,|deriv mr t|) ≤ ∫t in a..b,‖deriv m t‖:=by
    apply intervalIntegral.integral_mono_on hab
      ((hmr.continuous_deriv (by norm_num)).abs.intervalIntegrable _ _) hIntN
    intro t _
    rw [hderR]
    exact Complex.abs_re_le_norm _
  have hDI:(∫t in a..b,|deriv mi t|) ≤ ∫t in a..b,‖deriv m t‖:=by
    apply intervalIntegral.integral_mono_on hab
      ((hmi.continuous_deriv (by norm_num)).abs.intervalIntegrable _ _) hIntN
    intro t _
    rw [hderI]
    exact Complex.abs_im_le_norm _
  let B:=A*(∫t in a..b,‖deriv m t‖)
  have hRR:|∫t in a..b,mr t*fr t| ≤ B:=
    (stieltjes_real_bound hab hA fr mr hfr hmr hmr0 hPr).trans (mul_le_mul_of_nonneg_left hDR hA)
  have hRI:|∫t in a..b,mr t*fi t| ≤ B:=
    (stieltjes_real_bound hab hA fi mr hfi hmr hmr0 hPi).trans (mul_le_mul_of_nonneg_left hDR hA)
  have hIR:|∫t in a..b,mi t*fr t| ≤ B:=
    (stieltjes_real_bound hab hA fr mi hfr hmi hmi0 hPr).trans (mul_le_mul_of_nonneg_left hDI hA)
  have hII:|∫t in a..b,mi t*fi t| ≤ B:=
    (stieltjes_real_bound hab hA fi mi hfi hmi hmi0 hPi).trans (mul_le_mul_of_nonneg_left hDI hA)
  have hInt:IntervalIntegrable (fun t=>m t*f t) volume a b:=hf.continuousOn_mul hm.continuous.continuousOn
  have hRe:(∫t in a..b,m t*f t).re=(∫t in a..b,mr t*fr t)-(∫t in a..b,mi t*fi t):=by
    change RCLike.re (∫t in a..b,m t*f t)=_
    rw [←intervalIntegral.intervalIntegral_re hInt]
    change (∫t in a..b,(m t*f t).re)=_
    simp only [Complex.mul_re]
    exact intervalIntegral.integral_sub (hfr.continuousOn_mul hmr.continuous.continuousOn)
      (hfi.continuousOn_mul hmi.continuous.continuousOn)
  have hIm:(∫t in a..b,m t*f t).im=(∫t in a..b,mr t*fi t)+(∫t in a..b,mi t*fr t):=by
    change RCLike.im (∫t in a..b,m t*f t)=_
    rw [←intervalIntegral.intervalIntegral_im hInt]
    change (∫t in a..b,(m t*f t).im)=_
    simp only [Complex.mul_im]
    exact intervalIntegral.integral_add (hfi.continuousOn_mul hmr.continuous.continuousOn)
      (hfr.continuousOn_mul hmi.continuous.continuousOn)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [hRe,hIm]
  have hhR:=abs_sub (∫t in a..b,mr t*fr t) (∫t in a..b,mi t*fi t)
  have hhI:=abs_add_le (∫t in a..b,mr t*fi t) (∫t in a..b,mi t*fr t)
  dsimp only [B] at *
  linarith only [hhR,hhI,hRR,hRI,hIR,hII]

end R532.CFJLZSelection
