module
public import R532.Gliding.Bandpass
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology BigOperators FourierTransform SchwartzMap ContDiff
noncomputable section

theorem glideInverse_integral (f:GlideSchwartz)(x:ℝ):
    (𝓕⁻ f) x=∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*f η:=by
  rw [← congrFun (SchwartzMap.fourierInv_coe f) x,Real.fourierInv_eq']
  simp only [Real.inner_apply,smul_eq_mul]
  apply integral_congr_ae;exact ae_of_all _ (fun y=>by congr 2;push_cast;ring)

def glideCutoffKernel (R:ℝ)(hR:0<R):GlideSchwartz:=𝓕⁻ (glideCutoffSchwartz R hR)

theorem glideCutoffKernel_scale {R:ℝ}(hR:0<R)(x:ℝ):
    glideCutoffKernel R hR x=(R:ℂ)*glideCutoffKernel 1 (by norm_num) (R*x):=by
  unfold glideCutoffKernel
  rw [glideInverse_integral,glideInverse_integral]
  let g:ℝ→ℂ:=fun η=>Complex.exp ((2*Real.pi*η*(R*x):ℝ)*Complex.I)*(glideCutoffSchwartz 1 (by norm_num)) η
  have hE:(fun η=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*glideCutoffSchwartz R hR η)=fun η=>g (R⁻¹*η):=by
    funext η
    unfold g
    simp only [glideCutoffSchwartz_apply,glideCutoffFn,div_one]
    rw [show η/R=R⁻¹*η by ring]
    congr 2
    push_cast
    field_simp
  rw [hE,Measure.integral_comp_inv_mul_left]
  rw [abs_of_pos hR,Complex.real_smul]

theorem glideCutoffKernel_L1 {R:ℝ}(hR:0<R):
    (∫x,‖glideCutoffKernel R hR x‖)=(∫x,‖glideCutoffKernel 1 (by norm_num) x‖):=by
  simp_rw [glideCutoffKernel_scale hR,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x=>‖glideCutoffKernel 1 (by norm_num) x‖) R,abs_of_pos (inv_pos.mpr hR),smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]

theorem glideTranslatedSpectrum_inverse {R S:ℝ}(hR:0<R)(hS:0<S)(X x:ℝ):
    (𝓕⁻ (glideTranslatedSpectrum R S hR hS X)) x=(𝓕⁻ (glideBandpass R S hR hS)) (x-X):=by
  rw [glideInverse_integral,glideInverse_integral]
  apply integral_congr_ae
  exact ae_of_all _ (fun η=>by
    dsimp only
    rw [glideTranslatedSpectrum_apply,glideTranslateSymbol,← mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring)

theorem glideBandpassKernel_diff {R S:ℝ}(hR:0<R)(hS:0<S)(x:ℝ):
    (𝓕⁻ (glideBandpass R S hR hS)) x=glideCutoffKernel R hR x-glideCutoffKernel S hS x:=by
  unfold glideBandpass glideCutoffKernel
  simp

theorem glideBandpassSum_apply {ι:Type*}(I:Finset ι)(X:ι→ℝ)(h R S:ℝ)(hR:0<R)(hS:0<S)(x:ℝ):
    glideBandpassSum I X h R S hR hS x=
      (h:ℂ)*(∑i∈I,(glideCutoffKernel R hR (x-X i)-glideCutoffKernel S hS (x-X i))):=by
  unfold glideBandpassSum glideBandpassSumSpectrum
  simp only [fourierInv_smul,fourierInv_sum,SchwartzMap.smul_apply,SchwartzMap.sum_apply,smul_eq_mul,
    glideTranslatedSpectrum_inverse,glideBandpassKernel_diff]

theorem glideBandpassSum_L1 {ι:Type*}(I:Finset ι)(X:ι→ℝ){h R S:ℝ}(hh:0≤h)(hR:0<R)(hS:0<S):
    ‖(glideBandpassSum I X h R S hR hS).toLp 1‖ ≤
      2*h*(I.card:ℝ)*(∫x,‖glideCutoffKernel 1 (by norm_num) x‖):=by
  let K:ℝ:=∫x,‖glideCutoffKernel 1 (by norm_num) x‖
  rw [SchwartzMap.norm_toLp_one]
  have hInt(i:ι)(V:ℝ)(hV:0<V):Integrable (fun x=>‖glideCutoffKernel V hV (x-X i)‖):=by
    have H:Integrable (fun x=>‖glideCutoffKernel V hV x‖):=(glideCutoffKernel V hV).integrable.norm
    simpa [sub_eq_add_neg] using H.comp_add_right (-X i)
  calc
    _ ≤ ∫x,h*(∑i∈I,(‖glideCutoffKernel R hR (x-X i)‖+‖glideCutoffKernel S hS (x-X i)‖)):=by
      apply integral_mono (glideBandpassSum I X h R S hR hS).integrable.norm
        ((integrable_finsetSum _ (fun i _=>(hInt i R hR).add (hInt i S hS))).const_mul h)
      intro x
      dsimp only
      rw [glideBandpassSum_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>norm_sub_le _ _))) hh
    _ = _:=by
      rw [integral_const_mul,integral_finsetSum I (f:=fun i x=>‖glideCutoffKernel R hR (x-X i)‖+‖glideCutoffKernel S hS (x-X i)‖) (fun i _=>(hInt i R hR).add (hInt i S hS))]
      have hRow(i:ι):(∫x,‖glideCutoffKernel R hR (x-X i)‖+‖glideCutoffKernel S hS (x-X i)‖)=2*K:=by
        rw [integral_add (f:=fun x=>‖glideCutoffKernel R hR (x-X i)‖) (g:=fun x=>‖glideCutoffKernel S hS (x-X i)‖) (hInt i R hR) (hInt i S hS)]
        simp_rw [sub_eq_add_neg]
        rw [integral_add_right_eq_self (fun x=>‖glideCutoffKernel R hR x‖),integral_add_right_eq_self (fun x=>‖glideCutoffKernel S hS x‖),glideCutoffKernel_L1 hR,glideCutoffKernel_L1 hS]
        unfold K;ring
      simp_rw [hRow,Finset.sum_const,nsmul_eq_mul]
      unfold K;ring

theorem glideBandpassInput_weighted_L1 {ι:Type*}(I:Finset ι)(X:ι→ℝ){h R S:ℝ}(hh:0≤h)(hR:0<R)(hS:0<S)(s γ κ τ:ℝ):
    ‖(SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol s γ κ τ) (glideBandpassInput I X h R S hR hS s γ κ τ)).toLp 1‖≤
      2*h*(I.card:ℝ)*(∫x,‖glideCutoffKernel 1 (by norm_num) x‖):=by
  rw [glideBandpassInput_weighted]
  exact glideBandpassSum_L1 I X hh hR hS

end
end R532
