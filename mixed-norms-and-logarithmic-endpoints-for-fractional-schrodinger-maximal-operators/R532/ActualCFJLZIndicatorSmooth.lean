module
public import R532.ActualCFJLZTubeWeights
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual convolution of a Schwartz kernel with the indicator, with no
finite measure assumption on the set. -/
def indicatorConvolution (ψ:Packet)(E:Set Plane)(x:Plane):ℂ:=
  ∫ y in E, ψ (x-y)

theorem packetDerivative_envelope (ψ:Packet)(k n:ℕ)(x:Plane):
    (1+‖x‖)^k*‖iteratedFDeriv ℝ n ψ x‖ ≤ 
    (2:ℝ)^k*((SchwartzMap.seminorm ℝ 0 n) ψ+(SchwartzMap.seminorm ℝ k n) ψ):=by
  have h0:=SchwartzMap.le_seminorm ℝ 0 n ψ x
  simp only [pow_zero,one_mul] at h0
  have hk:=SchwartzMap.le_seminorm ℝ k n ψ x
  by_cases hx:‖x‖ ≤ 1
  · have h₁:=pow_le_pow_left₀ (show 0 ≤ 1+‖x‖ by positivity) (show 1+‖x‖ ≤ 2 by linarith) k
    calc
      _ ≤ (2:ℝ)^k*‖iteratedFDeriv ℝ n ψ x‖:=mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
      _ ≤ _:=mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (SchwartzMap.seminorm ℝ k n) ψ by positivity]) (by positivity)
  · have h₁:=pow_le_pow_left₀ (show 0 ≤ 1+‖x‖ by positivity) (show 1+‖x‖ ≤ 2*‖x‖ by linarith [le_of_lt (lt_of_not_ge hx)]) k
    rw [mul_pow] at h₁
    calc
      _ ≤ (2:ℝ)^k*‖x‖^k*‖iteratedFDeriv ℝ n ψ x‖:=mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
      _ ≤ _:=by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (SchwartzMap.seminorm ℝ 0 n) ψ by positivity]) (by positivity)

def derivativeEnvelopeConstant (ψ:Packet)(n:ℕ):ℝ:=
  2^4*((SchwartzMap.seminorm ℝ 0 n) ψ+(SchwartzMap.seminorm ℝ 4 n) ψ)

theorem derivativeEnvelopeConstant_nonneg (ψ:Packet)(n:ℕ):0 ≤ derivativeEnvelopeConstant ψ n:=by
  unfold derivativeEnvelopeConstant; positivity

theorem translatedDerivative_bound (ψ:Packet)(n:ℕ){B:ℝ}(hB:0 ≤ B){x y:Plane}(hx:‖x‖ ≤ B):
    ‖iteratedFDeriv ℝ n ψ (x-y)‖ ≤ 
    ((1+B)^4*derivativeEnvelopeConstant ψ n)*(1+‖y‖)^(-4:ℝ):=by
  have ht:‖y‖ ≤ ‖x‖+‖x-y‖:=by 
    calc
      _ = ‖x+(y-x)‖:=by congr 1; abel
      _ ≤ ‖x‖+‖y-x‖:=norm_add_le _ _
      _ = _:=by rw [norm_sub_rev]
  have h₁:1+‖y‖ ≤ (1+B)*(1+‖x-y‖):=by nlinarith [mul_nonneg hB (norm_nonneg (x-y))]
  have h₂:=pow_le_pow_left₀ (show 0 ≤ 1+‖y‖ by positivity) h₁ 4
  have h₃:=packetDerivative_envelope ψ 4 n (x-y)
  rw [mul_pow] at h₂
  have h₄:=mul_le_mul_of_nonneg_right h₂ (norm_nonneg (iteratedFDeriv ℝ n ψ (x-y)))
  have h₅:=mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (1+B)^4 by positivity)
  rw [Real.rpow_neg (by positivity)]
  norm_num
  have hh:0 < (1+‖y‖)^4:=by positivity
  rw [←div_eq_mul_inv,le_div_iff₀ hh]
  unfold derivativeEnvelopeConstant
  linarith only [h₄,h₅]

theorem plane_decay_integrable : Integrable (fun y:Plane=>(1+‖y‖)^(-4:ℝ)) volume:=by
  apply integrable_one_add_norm
  norm_num [Plane]

theorem indicatorConvolution_derivative (ψ:Packet)(E:Set Plane)(x:Plane):
    ContDiffAt ℝ ∞ (indicatorConvolution ψ E) x ∧
      ∀n:ℕ,iteratedFDeriv ℝ n (indicatorConvolution ψ E) x=
        ∫y in E,iteratedFDeriv ℝ n ψ (x-y):=by
  let B:=‖x‖+1
  let s:=Metric.ball x 1
  let bound:=fun (n:ℕ) (y:Plane)=>((1+B)^4*derivativeEnvelopeConstant ψ n)*(1+‖y‖)^(-4:ℝ)
  have hB:0 ≤ B:=by dsimp [B]; positivity
  have hxo:x∈s:=Metric.mem_ball_self zero_lt_one
  have hs:IsOpen s:=Metric.isOpen_ball
  have hf:ContDiff ℝ ∞ ψ:=ψ.smooth'
  let p:=fun z y=>ftaylorSeries ℝ (fun w=>ψ (w-y)) z
  have hp(z y:Plane)(n:ℕ):p z y n=iteratedFDeriv ℝ n ψ (z-y):=by
    unfold p ftaylorSeries
    exact iteratedFDeriv_comp_sub n y z
  have hseries:HasFTaylorSeriesUpToOn ∞ (indicatorConvolution ψ E) 
      (fun z n=>∫y in E,p z y n) s:=by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (μ:=volume.restrict E) (bound:=bound) hs
    · intro z hz n hn
      simp only [hp]
      exact ((hf.continuous_iteratedFDeriv hn).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards [] with y z hz n hn
      have hz':‖z‖ ≤ B:=by
        have he:‖z-x‖ < 1:=by simpa [s,Metric.mem_ball,dist_eq_norm] using hz
        have hh:=norm_add_le (z-x) x
        rw [sub_add_cancel] at hh
        dsimp [B]; linarith
      rw [hp]
      exact translatedDerivative_bound ψ n hB hz'
    · intro n hn
      exact (plane_decay_integrable.const_mul ((1+B)^4*derivativeEnvelopeConstant ψ n)).integrableOn
    · filter_upwards [] with y
      have hs':ContDiff ℝ ∞ (fun w:Plane=>ψ (w-y)):=hf.comp (contDiff_id.sub contDiff_const)
      exact hs'.ftaylorSeries.hasFTaylorSeriesUpToOn s
  refine ⟨(hseries.contDiffOn.contDiffAt (hs.mem_nhds hxo)),?_⟩
  intro n
  have hh:=hseries.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp:n ≤ (∞:ℕ∞ω)) hs.uniqueDiffOn hxo
  rw [iteratedFDerivWithin_of_isOpen n hs hxo] at hh
  rw [←hh]
  simp only [hp]

theorem indicatorConvolution_temperate (ψ:Packet)(E:Set Plane):
    (indicatorConvolution ψ E).HasTemperateGrowth:=by
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x=>(indicatorConvolution_derivative ψ E x).1),?_⟩
  intro n
  have hc:Continuous (iteratedFDeriv ℝ n ψ):=ψ.smooth'.continuous_iteratedFDeriv (by simp)
  have hI:Integrable (fun z:Plane=>‖iteratedFDeriv ℝ n ψ z‖) volume:=by
    refine ((plane_decay_integrable.const_mul (derivativeEnvelopeConstant ψ n))).mono' hc.norm.aestronglyMeasurable (ae_of_all _ fun z=>?_ )
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    simpa using (translatedDerivative_bound ψ n (B:=0) (x:=0) (y:=-z) (by simp) (by simp))
  refine ⟨0,∫z,‖iteratedFDeriv ℝ n ψ z‖,?_⟩
  intro x
  rw [pow_zero,mul_one,(indicatorConvolution_derivative ψ E x).2 n]
  apply (norm_integral_le_integral_norm _).trans
  have hi:Integrable (fun y:Plane=>‖iteratedFDeriv ℝ n ψ (x-y)‖) volume:=
    (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hI
  apply (setIntegral_le_integral hi (ae_of_all _ fun y=>norm_nonneg _)).trans_eq
  exact ((volume:Measure Plane).measurePreserving_sub_left x).integral_comp (Homeomorph.subLeft x).measurableEmbedding (fun z:Plane=>‖iteratedFDeriv ℝ n ψ z‖)

end
end R532.Decoupling
