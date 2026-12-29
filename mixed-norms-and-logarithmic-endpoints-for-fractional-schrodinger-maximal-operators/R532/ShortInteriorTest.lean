module
public import R532.ShortInteriorWeight

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorBump (A:ℝ)(hA:0<A):GlideSchwartz:=
  glideBandpass (A/(2*Real.pi)) (A/(8*Real.pi)) (by positivity) (by positivity)

def shortInteriorTest (s γ A:ℝ)(hA:0<A):GlideSchwartz:=
  shortWeightedInput (-s) (-γ) (𝓕⁻ (shortInteriorBump A hA))

theorem shortInteriorBump_scale {A:ℝ}(hA:0<A)(η:ℝ):
    shortInteriorBump A hA η=shortInteriorBump 1 (by norm_num) (η/A):=by
  unfold shortInteriorBump
  rw [glideBandpass_apply,glideBandpass_apply]
  congr 1 <;> congr 1 <;> congr 1 <;> field_simp <;> ring

theorem shortInteriorCutoff_mono {u v:ℝ}(h:|u|≤|v|):glideCutoff v≤glideCutoff u:=by
  unfold glideCutoff
  apply Real.smoothTransition.monotone
  have H:=pow_le_pow_left₀ (abs_nonneg u) h 2
  rw [sq_abs,sq_abs] at H
  linarith

theorem shortInteriorBump_real {A:ℝ}(hA:0<A)(η:ℝ):
    shortInteriorBump A hA η=(glideCutoff (η/(A/(2*Real.pi)))-glideCutoff (η/(A/(8*Real.pi))):ℝ):=
  glideBandpass_apply _ _ _

theorem shortInteriorBump_nonneg {A:ℝ}(hA:0<A)(η:ℝ):
    0≤(shortInteriorBump A hA η).re:=by
  rw [shortInteriorBump_real,Complex.ofReal_re]
  apply sub_nonneg.mpr
  apply shortInteriorCutoff_mono
  simp only [abs_div,abs_of_pos hA,abs_of_pos (by positivity:0<2*Real.pi),abs_of_pos (by positivity:0<8*Real.pi)]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  have hp:0<2*Real.pi:=by positivity
  have hp':0<8*Real.pi:=by positivity
  apply (div_le_div_iff_of_pos_left hA hp' hp).mpr
  linarith [Real.pi_pos]

theorem shortInteriorBump_of_support {A:ℝ}(hA:0<A){η:ℝ}(hη:shortInteriorBump A hA η≠0):
    A/4≤|2*Real.pi*η|∧|2*Real.pi*η|≤2*A:=by
  have hp:0<2*Real.pi:=by positivity
  rw [abs_mul,abs_of_pos hp]
  constructor
  · by_contra! H
    apply hη
    unfold shortInteriorBump
    apply glideBandpass_zero_low (by positivity) (by positivity)
    · apply (div_le_div_iff_of_pos_left hA (by positivity:0<8*Real.pi) hp).mpr
      linarith [Real.pi_pos]
    · apply (le_div_iff₀ (by positivity:0<8*Real.pi)).2
      nlinarith
  · by_contra! H
    apply hη
    rw [shortInteriorBump_real,glideCutoff_zero,glideCutoff_zero,sub_self,Complex.ofReal_zero]
    · rw [abs_div,abs_of_pos (by positivity:0<A/(8*Real.pi))]
      apply (le_div_iff₀ (by positivity)).2
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (by positivity:0<8*Real.pi)).2
      nlinarith [Real.pi_pos]
    · rw [abs_div,abs_of_pos (by positivity:0<A/(2*Real.pi))]
      apply (le_div_iff₀ (by positivity)).2
      rw [←mul_div_assoc]
      apply (div_le_iff₀ hp).2
      nlinarith

theorem shortInteriorBump_one {A:ℝ}(hA:0<A){η:ℝ}(hη:A/2≤|2*Real.pi*η|∧|2*Real.pi*η|≤A):
    shortInteriorBump A hA η=1:=by
  have hp:0<2*Real.pi:=by positivity
  rw [abs_mul,abs_of_pos hp] at hη
  unfold shortInteriorBump
  apply glideBandpass_one (by positivity) (by positivity)
  · rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity:0<8*Real.pi)).2
    nlinarith [hη.1]
  · exact (le_div_iff₀ hp).2 (by nlinarith [hη.2])

theorem shortInteriorTest_weighted {A:ℝ}(hA:0<A)(s γ:ℝ):
    shortWeightedInput s γ (shortInteriorTest s γ A hA)=𝓕⁻ (shortInteriorBump A hA):=by
  unfold shortInteriorTest
  simpa only [neg_neg] using shortWeightedInverse (-s) (-γ) (𝓕⁻ (shortInteriorBump A hA))

theorem shortInteriorTest_fourier {A:ℝ}(hA:0<A)(s γ η:ℝ):
    (𝓕 (shortInteriorTest s γ A hA)) η=
      (shortInteriorWeight s γ (2*Real.pi*η):ℝ)*shortInteriorBump A hA η:=by
  unfold shortInteriorTest shortWeightedInput
  rw [SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,SchwartzMap.smulLeftCLM_apply_apply
    (glidePaperSymbol_temperate _ _ _ _),smul_eq_mul,fourier_fourierInv_eq,shortInteriorWeight_symbol]

theorem shortInteriorBump_inverse_scale {A:ℝ}(hA:0<A)(x:ℝ):
    (𝓕⁻ (shortInteriorBump A hA)) x=(A:ℂ)*(𝓕⁻ (shortInteriorBump 1 (by norm_num))) (A*x):=by
  rw [glideInverse_integral,glideInverse_integral]
  let g:ℝ→ℂ:=fun η=>Complex.exp ((2*Real.pi*η*(A*x):ℝ)*Complex.I)*shortInteriorBump 1 (by norm_num) η
  have hE:(fun η=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*shortInteriorBump A hA η)=fun η=>g (A⁻¹*η):=by
    funext η
    unfold g
    rw [shortInteriorBump_scale hA,show η/A=A⁻¹*η by ring]
    congr 2
    push_cast
    field_simp
  rw [hE,Measure.integral_comp_inv_mul_left,abs_of_pos hA,Complex.real_smul]

end
end R532
