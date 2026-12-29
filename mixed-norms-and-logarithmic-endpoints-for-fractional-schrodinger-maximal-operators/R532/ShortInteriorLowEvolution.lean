module
public import R532.ShortInteriorLowDensity
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorLowEvolution_derivative {α A:ℝ}(hα:0<α)(hA:0<A)(t:ℝ)(f:GlideSchwartz)(x:ℝ):
    HasDerivAt (fun t=>shortDifferenceObserve α t (shortInteriorLowpass A hA f) x)
      ((Complex.I)*∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*((|2*Real.pi*η|^α:ℝ)*glidePhase α t η*(𝓕 (shortInteriorLowpass A hA f)) η)) t:=by
  let g:=shortInteriorLowpass A hA f
  let P:=fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)
  let F:=fun t η:ℝ=>P η*((glidePhase α t η-1)*(𝓕 g) η)
  let F':=fun t η:ℝ=>Complex.I*(P η*((|2*Real.pi*η|^α:ℝ)*glidePhase α t η*(𝓕 g) η))
  have hP:Continuous P:=by unfold P;fun_prop
  have hPn:∀η,‖P η‖=1:=by intro η;unfold P;rw [Complex.norm_exp];simp [Complex.mul_re]
  have hPhase:∀t,Continuous (glidePhase α t):=by intro t;unfold glidePhase;fun_prop
  have hFm:∀t,Measurable (F t):=fun t=>hP.measurable.mul (((hPhase t).sub continuous_const).measurable.mul (𝓕 g).continuous.measurable)
  have hF'm:Measurable (F' t):=by unfold F';have H:Measurable (fun η:ℝ=>((|2*Real.pi*η|^α:ℝ):ℂ)):=Complex.continuous_ofReal.measurable.comp ((continuous_abs.comp (continuous_const.mul continuous_id)).measurable.pow_const _);exact measurable_const.mul (hP.measurable.mul ((H.mul (hPhase t).measurable).mul (𝓕 g).continuous.measurable))
  have hFint:Integrable (F t):=by
    have H:Integrable (fun η=> (P η*(glidePhase α t η-1))*(𝓕 g) η):=(𝓕 g).integrable.bdd_mul (c:=2) (hP.measurable.mul ((hPhase t).sub continuous_const).measurable).aestronglyMeasurable
      (ae_of_all _ fun η=>by rw [norm_mul,hPn,one_mul];exact (norm_sub_le _ _).trans_eq (by rw [glidePhase_norm,norm_one];norm_num))
    convert H using 1;ext η;unfold F;ring
  have hBound:∀η τ,‖F' τ η‖≤(2*A)^α*‖(𝓕 f) η‖:=by
    intro η τ
    unfold F'
    rw [norm_mul,Complex.norm_I,one_mul,norm_mul,hPn,one_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),glidePhase_norm,mul_one]
    unfold g
    rw [shortInteriorLowpass_fourier hA,norm_mul]
    by_cases h:|2*Real.pi*η|≤2*A
    · have H:‖glideCutoffFn (A/(2*Real.pi)) η‖≤1:=by unfold glideCutoffFn;rw [Complex.norm_real,Real.norm_of_nonneg (glideCutoff_bounds _).1];exact (glideCutoff_bounds _).2
      exact (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) h hα.le) (mul_le_of_le_one_left (norm_nonneg _) H) (by positivity) (by positivity)).trans_eq (by ring)
    · have H:glideCutoffFn (A/(2*Real.pi)) η=0:=by
        unfold glideCutoffFn
        have he: 2≤|η/(A/(2*Real.pi))|:=by
          rw [show η/(A/(2*Real.pi))=(2*Real.pi*η)/A by field_simp [Real.pi_ne_zero] <;> ring,abs_div,abs_of_pos hA]
          exact (le_div_iff₀ hA).2 (by linarith [le_of_not_ge h])
        rw [glideCutoff_zero he,Complex.ofReal_zero]
      rw [H,norm_zero,zero_mul,mul_zero];positivity
  have hDiff:∀η τ,HasDerivAt (fun τ=>F τ η) (F' τ η) τ:=by
    intro η τ
    have H:=((((hasDerivAt_id τ).const_mul (|2*Real.pi*η|^α)).ofReal_comp).mul_const Complex.I).cexp
    have hHE: (fun τ:ℝ=>Complex.exp (↑(|2*Real.pi*η|^α*id τ)*Complex.I))=(fun τ=>glidePhase α τ η):=by funext τ;unfold glidePhase;congr 1;simp only [id_eq];push_cast;ring
    rw [hHE] at H
    have HD:=(((H.sub_const 1).mul_const ((𝓕 g) η)).const_mul (P η))
    change HasDerivAt (fun τ=>F τ η) _ τ at HD
    convert HD using 1
    unfold F' glidePhase
    simp only [id_eq,mul_one]
    push_cast;ring
  have hAint:Integrable (fun η=>(2*A)^α*‖(𝓕 f) η‖):=(𝓕 f).integrable.norm.const_mul _
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (show (Set.univ:Set ℝ)∈𝓝 t from univ_mem) (Eventually.of_forall (fun t=>(hFm t).aestronglyMeasurable)) hFint hF'm.aestronglyMeasurable
    (ae_of_all _ fun η τ _=>hBound η τ) hAint (ae_of_all _ fun η τ _=>hDiff η τ)
  have hEq:(fun t=>shortDifferenceObserve α t g x)=fun t=>∫η,F t η:=by funext t;exact shortDifferenceObserve_integral α t g x
  rw [hEq]
  rw [←integral_const_mul]
  exact H.2

theorem shortInteriorLowEvolution_crosswalk {α A:ℝ}(hα:0<α)(hA:0<A)(s γ t:ℝ)(f:GlideSchwartz)(x:ℝ):
    HasDerivAt (fun t=>shortDifferenceObserve α t (shortInteriorLowpass A hA f) x)
      (Complex.I*shortInteriorComplexMultiplier (fun u=>shortInteriorLowGeneratorSymbol α s γ A t (2*Real.pi*u)) (shortWeightedInput s γ f) x) t:=by
  have H:=shortInteriorLowEvolution_derivative hα hA t f x
  convert H using 1
  unfold shortInteriorComplexMultiplier
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ (fun η=>?_)
  dsimp only
  rw [shortInteriorLowpass_fourier hA,shortInteriorWeighted_fourier]
  have hAbs:2*Real.pi* |η|=|2*Real.pi*η|:=by rw [abs_mul,abs_of_pos (show 0<2*Real.pi by positivity)]
  have hJ:actualJapanese |2*Real.pi*η|=actualJapanese (2*Real.pi*η):=by unfold actualJapanese;rw [sq_abs]
  have hL:shortInteriorLog |2*Real.pi*η|=shortInteriorLog (2*Real.pi*η):=by change Real.log (Real.exp 1+actualJapanese |2*Real.pi*η|)=_;rw [hJ];rfl
  have hC:glideCutoff (|2*Real.pi*η|/A)=glideCutoff (η/(A/(2*Real.pi))):=by
    rw [show η/(A/(2*Real.pi))=(2*Real.pi*η)/A by field_simp [Real.pi_ne_zero] <;> ring]
    rw [show |2*Real.pi*η|/A=|2*Real.pi*η/A| by rw [abs_div,abs_of_pos hA]]
    rcases le_total (0:ℝ) (2*Real.pi*η/A) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,glideCutoff_even]
  have hJpos:0<actualJapanese (2*Real.pi*η):=zero_lt_one.trans_le (actualJapanese_ge_one _)
  have hLpos:0<shortInteriorLog (2*Real.pi*η):=shortInteriorLog_pos _
  unfold shortInteriorLowGeneratorSymbol shortInteriorLowAmplitude shortInteriorWeight shortInteriorLowPhaseCut shortInteriorLowCutoff shortInteriorLowPhase glideCutoffFn glidePhase
  rw [hAbs,hJ,show actualLogLevel 1 |2*Real.pi*η|=shortInteriorLog |2*Real.pi*η| by rfl,hL,hC]
  have J:actualJapanese (2*Real.pi*η)^(-s)*actualJapanese (2*Real.pi*η)^s=1:=by rw [←Real.rpow_add hJpos,neg_add_cancel,Real.rpow_zero]
  have L:shortInteriorLog (2*Real.pi*η)^(-γ)*shortInteriorLog (2*Real.pi*η)^γ=1:=by rw [←Real.rpow_add hLpos,neg_add_cancel,Real.rpow_zero]
  have J':((actualJapanese (2*Real.pi*η)^(-s):ℝ):ℂ)*(actualJapanese (2*Real.pi*η)^s:ℝ)=1:=by exact_mod_cast J
  have L':((shortInteriorLog (2*Real.pi*η)^(-γ):ℝ):ℂ)*(shortInteriorLog (2*Real.pi*η)^γ:ℝ)=1:=by exact_mod_cast L
  simp only [Complex.ofReal_mul] at J' L' ⊢
  calc
    _=Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(|2*Real.pi*η|^α:ℝ)*Complex.exp ((t* |2*Real.pi*η|^α:ℝ)*Complex.I)*(glideCutoff (η/(A/(2*Real.pi))):ℝ)*(𝓕 f) η*(((actualJapanese (2*Real.pi*η)^(-s):ℝ):ℂ)*(actualJapanese (2*Real.pi*η)^s:ℝ))*(((shortInteriorLog (2*Real.pi*η)^(-γ):ℝ):ℂ)*(shortInteriorLog (2*Real.pi*η)^γ:ℝ)):=by simp only [Complex.ofReal_mul];ring
    _=_:=by rw [J',L',mul_one,mul_one];simp only [Complex.ofReal_mul];ring

end
end R532
