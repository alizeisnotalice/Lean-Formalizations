module
public import R604.ActualKernelSeminormUniform
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section
namespace R604
open MeasureTheory Set Metric Filter FourierTransform Complex
open scoped ENNReal NNReal FourierTransform SchwartzMap ContDiff Convolution
noncomputable section

def wideCutoffBump : ContDiffBump (0:ℝ):=
  ⟨1,2,by norm_num,by norm_num⟩

def smoothExtraCutoff : LinePacket:=
  (wideCutoffBump.hasCompactSupport.comp_left (show Complex.ofRealCLM 0=0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (fun t:ℝ=>(wideCutoffBump t:ℂ)) from Complex.ofRealCLM.contDiff.comp wideCutoffBump.contDiff)

theorem smoothExtraCutoff_value (t:ℝ):smoothExtraCutoff t=(wideCutoffBump t:ℂ):=rfl

theorem smoothExtraCutoff_one {t:ℝ} (ht:|t|≤1):smoothExtraCutoff t=1:=by
  rw [smoothExtraCutoff_value,wideCutoffBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq,wideCutoffBump] using ht)]
  norm_num

theorem smoothExtraCutoff_zero {t:ℝ} (ht:2≤|t|):smoothExtraCutoff t=0:=by
  rw [smoothExtraCutoff_value,wideCutoffBump.zero_of_le_dist (by simpa [Real.dist_eq,wideCutoffBump] using ht)]
  norm_num

def smallCutoffBump : ContDiffBump (0:ℝ):=
  ⟨1/16,1/8,by norm_num,by norm_num⟩

def smoothSeed : LinePacket:=
  (smallCutoffBump.hasCompactSupport.comp_left (show Complex.ofRealCLM 0=0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (fun t:ℝ=>(smallCutoffBump t:ℂ)) from Complex.ofRealCLM.contDiff.comp smallCutoffBump.contDiff)

theorem smoothSeed_value (t:ℝ):smoothSeed t=(smallCutoffBump t:ℂ):=rfl

theorem smoothSeed_even (t:ℝ):smoothSeed (-t)=smoothSeed t:=by
  simp only [smoothSeed_value,smallCutoffBump.neg]

theorem smoothSeed_zero {t:ℝ} (ht:1/8≤|t|):smoothSeed t=0:=by
  rw [smoothSeed_value,smallCutoffBump.zero_of_le_dist (by simpa [Real.dist_eq,smallCutoffBump] using ht)]
  norm_num

def smoothSeedMass:ℝ:=∫t:ℝ,smallCutoffBump t

theorem smoothSeedMass_pos:0<smoothSeedMass:=smallCutoffBump.integral_pos

def smoothSeedSquareMass:ℝ:=∫t:ℝ,(smallCutoffBump t)^2

theorem smoothSeed_square_integrable:Integrable (fun t:ℝ=>(smallCutoffBump t)^2):=by
  apply smallCutoffBump.integrable.mono' (smallCutoffBump.continuous.pow 2).aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_of_le_one_right (smallCutoffBump.nonneg' t) smallCutoffBump.le_one

theorem smoothSeedSquareMass_pos:0<smoothSeedSquareMass:=by
  have hI:=smoothSeed_square_integrable
  apply (integral_pos_iff_support_of_nonneg (fun t=>sq_nonneg _) hI).2
  have hSub:ball (0:ℝ) (1/16)⊆Function.support (fun t:ℝ=>(smallCutoffBump t)^2):=by
    intro t ht
    change smallCutoffBump t ^ 2 ≠ 0
    have h:=smallCutoffBump.one_of_mem_closedBall (show t∈closedBall (0:ℝ) smallCutoffBump.rIn from
      ball_subset_closedBall ht)
    rw [h]
    norm_num
  exact (measure_ball_pos volume (0:ℝ) (by norm_num:0<(1/16:ℝ))).trans_le (measure_mono hSub)

def rawSmoothMainCutoff:LinePacket:=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) smoothSeed smoothSeed

theorem rawSmoothMainCutoff_apply (x:ℝ):
    rawSmoothMainCutoff x=∫t:ℝ,smoothSeed t*smoothSeed (x-t):=by
  rw [rawSmoothMainCutoff,SchwartzMap.convolution_apply,MeasureTheory.convolution_def]
  rfl

theorem rawSmoothMainCutoff_zero (x:ℝ) (hx:1/4≤|x|):rawSmoothMainCutoff x=0:=by
  rw [rawSmoothMainCutoff_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [] with t
  by_cases h:1/8≤|t|
  · rw [smoothSeed_zero h,zero_mul];rfl
  · have H:1/8≤|x-t|:=by
      have H':|x|≤|t|+|x-t|:=by simpa [show t+(x-t)=x by ring] using abs_add_le t (x-t)
      linarith
    rw [smoothSeed_zero H,mul_zero];rfl

theorem rawSmoothMainCutoff_at_zero:rawSmoothMainCutoff 0=(smoothSeedSquareMass:ℂ):=by
  rw [rawSmoothMainCutoff_apply]
  simp only [zero_sub,smoothSeed_even]
  simp only [smoothSeed_value,←pow_two,←Complex.ofReal_pow]
  change (∫t:ℝ,Complex.ofRealCLM ((smallCutoffBump t)^2))=Complex.ofRealCLM smoothSeedSquareMass
  exact Complex.ofRealCLM.integral_comp_comm smoothSeed_square_integrable

def smoothMainCutoff:LinePacket:=(smoothSeedSquareMass⁻¹:ℂ) • rawSmoothMainCutoff

theorem smoothMainCutoff_zero (x:ℝ) (hx:1 < |x|):smoothMainCutoff x=0:=by
  rw [smoothMainCutoff,SchwartzMap.smul_apply,rawSmoothMainCutoff_zero x (by linarith),smul_zero]

theorem smoothMainCutoff_one:smoothMainCutoff 0=1:=by
  rw [smoothMainCutoff,SchwartzMap.smul_apply,rawSmoothMainCutoff_at_zero,smul_eq_mul]
  push_cast
  exact inv_mul_cancel₀ (by exact_mod_cast smoothSeedSquareMass_pos.ne')

end
end R604
