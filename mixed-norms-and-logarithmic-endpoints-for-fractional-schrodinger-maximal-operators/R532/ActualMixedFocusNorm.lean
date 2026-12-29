module
public import R532.ActualMixedFocusEnvelope

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

def actualMixedFocusMajorant(x:ℝ):ℂ:=(((1+x^2)⁻¹:ℝ):ℂ)

theorem actualMixedFocusMajorant_continuous:Continuous actualMixedFocusMajorant:=by
  unfold actualMixedFocusMajorant
  exact Complex.continuous_ofReal.comp ((continuous_const.add (continuous_id.pow 2)).inv₀ (fun x=>ne_of_gt (show 0<1+x^2 by positivity)))

theorem actualMixedFocusMajorant_norm (x:ℝ):‖actualMixedFocusMajorant x‖=(1+x^2)⁻¹:=by
  rw [actualMixedFocusMajorant,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem actualMixedFocusMajorant_norm_le (x:ℝ):‖actualMixedFocusMajorant x‖≤1:=by
  rw [actualMixedFocusMajorant_norm]
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])

theorem actualMixedFocusMajorant_memLp {p:ℝ≥0∞}(hp:1≤p):MemLp actualMixedFocusMajorant p volume:=by
  have hm:=actualMixedFocusMajorant_continuous.aestronglyMeasurable (μ:=volume)
  by_cases ht:p=⊤
  · rw [ht]
    exact memLp_top_of_bound hm 1 (ae_of_all _ actualMixedFocusMajorant_norm_le)
  have hp0:p≠0:=(zero_lt_one.trans_le hp).ne'
  rw [memLp_iff_eLpNorm_of_ne_zero hp0,eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ht hm]
  have hpr:1≤p.toReal:=by
    have H:=ENNReal.toReal_mono ht hp
    simpa using H
  have h1:Integrable actualMixedFocusMajorant:=by
    unfold actualMixedFocusMajorant
    exact Complex.ofRealCLM.integrable_comp integrable_inv_one_add_sq
  have hf:(∫⁻ x,‖actualMixedFocusMajorant x‖ₑ)<⊤:=h1.hasFiniteIntegral
  have h2:(∫⁻x,‖actualMixedFocusMajorant x‖ₑ^p.toReal)≤∫⁻x,‖actualMixedFocusMajorant x‖ₑ:=by
    apply lintegral_mono
    intro x
    have H:‖actualMixedFocusMajorant x‖ₑ≤1:=by
      rw [←ofReal_norm,←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (actualMixedFocusMajorant_norm_le x)
    exact ENNReal.rpow_le_self_of_le_one H hpr
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (h2.trans_lt hf).ne

theorem actualMixedFocusPacket_norm_upper {α:ℝ}(hα:0<α)(hα1:α<1){p:ℝ≥0∞}(hp:1≤p):
    ∃b≥0,∀(N:ℝ)(hN:2≤N),∀{h:ℝ}(hh:0<h)(hw:2≤h*N),h=4/N→
      (eLpNorm (actualMixedFocusPacket α hh hN hw) p volume).toReal≤
        b*N^(-α/2-(1-α)*(1/p).toReal):=by
  obtain ⟨B,hB,HB⟩:=actualMixedFocusPacket_envelope hα hα1
  let b:=B*4^((1/p).toReal)*(eLpNorm actualMixedFocusMajorant p volume).toReal
  refine ⟨b,by dsimp[b];positivity,fun N hN h hh hw hH=>?_⟩
  have hN0:0<N:=by linarith
  let a:=N^(1-α)/4
  have ha:0<a:=by dsimp[a];positivity
  let M:=B*N^(-α/2)
  have hM:0<M:=by dsimp[M];positivity
  let G:ℝ→ℂ:=fun x=>actualMixedFocusMajorant (a*x)
  have hG:Continuous G:=actualMixedFocusMajorant_continuous.comp (continuous_const.mul continuous_id)
  have hUpper:eLpNorm (actualMixedFocusPacket α hh hN hw) p volume≤eLpNorm (M • G) p volume:=by
    apply eLpNorm_mono (actualMixedFocusPacket α hh hN hw).continuous.aestronglyMeasurable
    intro x
    rw [Pi.smul_apply, norm_smul,Real.norm_eq_abs,abs_of_pos hM]
    unfold G
    rw [actualMixedFocusMajorant_norm]
    have H:=HB N hN x hh hw hH
    dsimp [M,a] at *
    convert H using 1 <;> ring
  rw [eLpNorm_const_smul,show ‖M‖ₑ=ENNReal.ofReal M by rw [←ofReal_norm,Real.norm_eq_abs,abs_of_pos hM],
    show eLpNorm G p volume=(ENNReal.ofReal a⁻¹)^((1/p).toReal)*eLpNorm actualMixedFocusMajorant p volume from
      actualMixedScaling_norm actualMixedFocusMajorant_continuous ha p] at hUpper
  have Hfin:eLpNorm actualMixedFocusMajorant p volume<⊤:=(actualMixedFocusMajorant_memLp hp).eLpNorm_lt_top
  have hA:(ENNReal.ofReal a⁻¹)^((1/p).toReal)<⊤:=ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have H:=ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hA Hfin)).ne hUpper
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hM.le,←ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le)] at H
  refine H.trans_eq ?_
  have hInv:a⁻¹=4*N^(-(1-α)):=by
    unfold a
    rw [Real.rpow_neg hN0.le]
    ring
  rw [hInv,Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN0.le _),←Real.rpow_mul hN0.le]
  unfold M b
  rw [Real.rpow_sub hN0,show -(1-α)*(1/p).toReal= -((1-α)*(1/p).toReal) by ring,Real.rpow_neg hN0.le]
  ring

end
end R532
