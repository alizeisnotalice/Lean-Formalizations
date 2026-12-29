module
public import R532.ShortInteriorHighCrosswalk

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorLowpass (A:ℝ)(hA:0<A)(f:GlideSchwartz):GlideSchwartz:=
  𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (glideCutoffFn (A/(2*Real.pi))) (𝓕 f))

def shortInteriorHighpass (A:ℝ)(hA:0<A)(f:GlideSchwartz):GlideSchwartz:=f-shortInteriorLowpass A hA f

theorem shortInteriorCutoff_temperate {A:ℝ}(hA:0<A):(glideCutoffFn (A/(2*Real.pi))).HasTemperateGrowth:=by
  change ((glideCutoffSchwartz (A/(2*Real.pi)) (by positivity)):ℝ→ℂ).HasTemperateGrowth
  exact SchwartzMap.hasTemperateGrowth _

theorem shortInteriorLowpass_fourier {A:ℝ}(hA:0<A)(f:GlideSchwartz)(η:ℝ):
    (𝓕 (shortInteriorLowpass A hA f)) η=glideCutoffFn (A/(2*Real.pi)) η*(𝓕 f) η:=by
  unfold shortInteriorLowpass
  rw [fourier_fourierInv_eq,SchwartzMap.smulLeftCLM_apply_apply (shortInteriorCutoff_temperate hA),smul_eq_mul]

theorem shortInteriorHighpass_fourier {A:ℝ}(hA:0<A)(f:GlideSchwartz)(η:ℝ):
    (𝓕 (shortInteriorHighpass A hA f)) η=(1-glideCutoffFn (A/(2*Real.pi)) η)*(𝓕 f) η:=by
  unfold shortInteriorHighpass
  rw [fourier_sub,SchwartzMap.sub_apply,shortInteriorLowpass_fourier hA];ring

theorem shortInteriorWeighted_fourier (s γ:ℝ)(f:GlideSchwartz)(η:ℝ):
    (𝓕 (shortWeightedInput s γ f)) η=((actualJapanese (2*Real.pi*η)^s*shortInteriorLog (2*Real.pi*η)^γ:ℝ):ℂ)*(𝓕 f) η:=by
  unfold shortWeightedInput
  rw [SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,SchwartzMap.smulLeftCLM_apply_apply (glidePaperSymbol_temperate _ _ _ _),smul_eq_mul]
  unfold glidePaperSymbol actualLogWeight shortInteriorLog
  rw [Real.rpow_zero,Real.rpow_zero,mul_one,mul_one]

theorem shortInteriorHighpass_weighted_dilate {A:ℝ}(hA:0<A)(s s₀ γ:ℝ)(f:GlideSchwartz):
    (shortWeightedInput s₀ 0 (shortInteriorDilation A⁻¹ (inv_pos.mpr hA) (shortInteriorHighpass A hA f)):ℝ→ℂ)=
      fun x=>((A^(-s)*shortInteriorLog A^(-γ):ℝ):ℂ)*
        shortInteriorMultiplier (fun u=>shortInteriorHighSymbol s s₀ γ A (2*Real.pi*u))
          (shortInteriorDilation A⁻¹ (inv_pos.mpr hA) (shortWeightedInput s γ f)) x:=by
  let g:=shortInteriorDilation A⁻¹ (inv_pos.mpr hA) (shortWeightedInput s γ f)
  let h:=shortWeightedInput s₀ 0 (shortInteriorDilation A⁻¹ (inv_pos.mpr hA) (shortInteriorHighpass A hA f))
  let b:=A^(-s)*shortInteriorLog A^(-γ)
  have hEq:∀η:ℝ,(𝓕 h) η=(b:ℂ)*(shortInteriorHighSymbol s s₀ γ A (2*Real.pi*|η|):ℂ)*(𝓕 g) η:=by
    intro η
    unfold h g
    rw [shortInteriorWeighted_fourier,shortInteriorDilation_fourier,shortInteriorDilation_fourier,inv_inv]
    rw [shortInteriorHighpass_fourier hA,shortInteriorWeighted_fourier,Real.rpow_zero,mul_one]
    have hF:2*Real.pi*(η/A⁻¹)=A*(2*Real.pi*η):=by field_simp <;> ring
    have hC:glideCutoffFn (A/(2*Real.pi)) (η/A⁻¹)=(glideCutoff (2*Real.pi*η):ℂ):=by unfold glideCutoffFn;congr 1;field_simp <;> ring
    rw [hF,hC]
    have H:=shortInteriorHighSymbol_eq (u:=2*Real.pi*η) hA s s₀ γ
    unfold b
    have hAbs:2*Real.pi*|η|=|2*Real.pi*η|:=by rw [abs_mul,abs_of_pos (show 0<2*Real.pi by positivity)]
    rw [hAbs,←Complex.ofReal_mul,H]
    push_cast
    have hJ:actualJapanese (A*(2*Real.pi*η))^(-s)*actualJapanese (A*(2*Real.pi*η))^s=1:=by rw [←Real.rpow_add (by positivity [actualJapanese_ge_one (A*(2*Real.pi*η))]),neg_add_cancel,Real.rpow_zero]
    have hL:shortInteriorLog (A*(2*Real.pi*η))^(-γ)*shortInteriorLog (A*(2*Real.pi*η))^γ=1:=by rw [←Real.rpow_add (shortInteriorLog_pos _),neg_add_cancel,Real.rpow_zero]
    have hJ':((actualJapanese (A*(2*Real.pi*η))^(-s):ℝ):ℂ)*(actualJapanese (A*(2*Real.pi*η))^s:ℝ)=1:=by exact_mod_cast hJ
    have hL':((shortInteriorLog (A*(2*Real.pi*η))^(-γ):ℝ):ℂ)*(shortInteriorLog (A*(2*Real.pi*η))^γ:ℝ)=1:=by exact_mod_cast hL
    calc
      _= _ *( ((actualJapanese (A*(2*Real.pi*η))^(-s):ℝ):ℂ)*(actualJapanese (A*(2*Real.pi*η))^s:ℝ))*
          (((shortInteriorLog (A*(2*Real.pi*η))^(-γ):ℝ):ℂ)*(shortInteriorLog (A*(2*Real.pi*η))^γ:ℝ)) := by rw [hJ',hL',mul_one,mul_one]
      _=_ := by ring

  funext x
  change h x=(b:ℂ)*shortInteriorMultiplier _ g x
  conv_lhs=>rw [show h=𝓕⁻ (𝓕 h) by rw [fourierInv_fourier_eq],glideInverse_integral]
  unfold shortInteriorMultiplier
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun η=>by dsimp only;rw [hEq];ring)

end
end R532
