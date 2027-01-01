module
public import R604.HelperHilbertCompactFourier
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric FourierTransform
open scoped ENNReal ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def signApproxDelta (j:ℕ):ℝ:=((j:ℝ)+1)⁻¹
def realSignApprox (δ t:ℝ):ℝ:=t/Real.sqrt (t^2+δ^2)

theorem signApproxDelta_pos (j:ℕ):0<signApproxDelta j:=by unfold signApproxDelta;positivity

theorem signApproxDelta_tendsto:Tendsto signApproxDelta atTop (𝓝 0):=by
  unfold signApproxDelta
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem realSignApprox_contDiff (δ:ℝ)(hδ:0<δ):ContDiff ℝ ∞ (realSignApprox δ):=by
  unfold realSignApprox
  have h:ContDiff ℝ ∞ (fun t:ℝ=>t^2+δ^2):=by fun_prop
  exact contDiff_id.div (h.sqrt (fun t=>by positivity)) (fun t=>by positivity)

theorem realSignApprox_abs_le (δ t:ℝ)(hδ:0<δ):|realSignApprox δ t|≤1:=by
  unfold realSignApprox
  have h:0<Real.sqrt (t^2+δ^2):=by positivity
  rw [abs_div,abs_of_pos h]
  apply (div_le_one h).mpr
  exact (Real.sqrt_sq_eq_abs t) ▸ (Real.sqrt_le_sqrt (show t^2≤t^2+δ^2 by nlinarith [sq_nonneg δ]))

theorem actual_signApprox_tendsto (t:ℝ):
    Tendsto (fun j=>(realSignApprox (signApproxDelta j) t:ℂ)) atTop (𝓝 (actualComplexSign t)):=by
  by_cases ht:t=0
  · subst t
    simp [realSignApprox,actualComplexSign,tendsto_const_nhds]
  have hC:ContinuousAt (fun δ:ℝ=>realSignApprox δ t) 0:=by
    unfold realSignApprox
    apply continuousAt_const.div ((Real.continuous_sqrt.comp (by fun_prop)).continuousAt)
    simp [Real.sqrt_sq_eq_abs,ht]
  have hT: Tendsto (fun j=>realSignApprox (signApproxDelta j) t) atTop (𝓝 (realSignApprox 0 t)):=
    hC.tendsto.comp signApproxDelta_tendsto
  have hEq:(realSignApprox 0 t:ℂ)=actualComplexSign t:=by
    unfold realSignApprox actualComplexSign
    rw [zero_pow (by norm_num:2≠0),add_zero,Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne ht with h|h
    · rw [if_neg (not_lt.mpr h.le),if_pos h,abs_of_neg h]
      have hEq:t/(-t)=(-1:ℝ):=by field_simp [ht]
      rw [hEq];norm_num
    · rw [if_pos h,abs_of_pos h,div_self ht];norm_num
  rw [←hEq]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp hT

def compactHilbertApproxValue (j:ℕ)(t:ℝ):ℂ:=
  (-Complex.I)*(realSignApprox (signApproxDelta j) t:ℂ)*smoothExtraCutoff t

theorem compactHilbertApproxValue_smooth (j:ℕ):ContDiff ℝ ∞ (compactHilbertApproxValue j):=by
  unfold compactHilbertApproxValue
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (realSignApprox_contDiff _ (signApproxDelta_pos j)))).mul (smoothExtraCutoff.smooth ⊤)

theorem compactHilbertApproxValue_support (j:ℕ):HasCompactSupport (compactHilbertApproxValue j):=by
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:ℝ) 2) (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro t ht
  rw [mem_closedBall,Real.dist_eq,sub_zero]
  by_contra! h
  exact ht (by simp [compactHilbertApproxValue,smoothExtraCutoff_zero h.le])

def compactHilbertApprox (j:ℕ):LinePacket:=
  (compactHilbertApproxValue_support j).toSchwartzMap (compactHilbertApproxValue_smooth j)

theorem compactHilbertApprox_norm_le (j:ℕ)(t:ℝ):‖compactHilbertApprox j t‖≤‖smoothExtraCutoff t‖:=by
  change ‖compactHilbertApproxValue j t‖≤_
  unfold compactHilbertApproxValue
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (realSignApprox_abs_le _ _ (signApproxDelta_pos j))

theorem compactHilbertApprox_tendsto (t:ℝ):
    Tendsto (fun j=>compactHilbertApprox j t) atTop (𝓝 (compactHilbertSymbol t)):=by
  change Tendsto (fun j=>compactHilbertApproxValue j t) atTop (𝓝 (compactHilbertSymbol t))
  unfold compactHilbertApproxValue compactHilbertSymbol
  exact ((actual_signApprox_tendsto t).const_mul (-Complex.I)).mul_const _

theorem compactHilbertApprox_inverse_bound (j:ℕ)(t:ℝ):
    ‖(𝓕⁻ (compactHilbertApprox j)) t‖≤∫x,‖smoothExtraCutoff x‖:=by
  rw [←SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg]
  exact (Real.norm_fourier_le_integral_norm _ _).trans (integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) smoothExtraCutoff.integrable.norm (ae_of_all _ (compactHilbertApprox_norm_le j)))

theorem compactHilbertApprox_inverse_tendsto (t:ℝ):
    Tendsto (fun j=>(𝓕⁻ (compactHilbertApprox j)) t) atTop (𝓝 (compactHilbertSine t:ℂ)):=by
  rw [←compactHilbert_inverse_sine]
  simp_rw [←SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  apply tendsto_integral_of_dominated_convergence (fun x=>‖smoothExtraCutoff x‖)
  · intro j
    change AEStronglyMeasurable (fun x:ℝ=>Complex.exp ((↑(-2*Real.pi*x*(-t)):ℂ)*Complex.I)*(compactHilbertApprox j) x) volume
    exact (show Continuous (fun x:ℝ=>Complex.exp ((↑(-2*Real.pi*x*(-t)):ℂ)*Complex.I)*(compactHilbertApprox j) x) by fun_prop).aestronglyMeasurable
  · exact smoothExtraCutoff.integrable.norm
  · intro j
    filter_upwards [] with x
    simp only [smul_eq_mul,norm_mul,Complex.norm_exp]
    have hE:((↑(-2*Real.pi*x*(-t)):ℂ)*Complex.I).re=0:=by simp [Complex.mul_re,Complex.mul_im]
    rw [hE,Real.exp_zero,one_mul]
    exact compactHilbertApprox_norm_le j x
  · filter_upwards [] with x
    simpa only [smul_eq_mul] using (compactHilbertApprox_tendsto x).const_mul (Complex.exp ((↑(-2*Real.pi*x*(-t)):ℂ)*Complex.I))

end
end R604
