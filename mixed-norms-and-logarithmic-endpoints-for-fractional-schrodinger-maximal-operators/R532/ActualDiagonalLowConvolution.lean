module
public import R532.ActualDiagonalLowKernel
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform SchwartzMap ContDiff BigOperators Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

def diagonalLowOutput (α s:ℝ)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ):ℂ:=
  ∫ξ,diagonalLow (2*ξ)*diagonalWeightedPhase α s T g x ξ

def diagonalLowSymbol (s:ℝ)(ξ:ℝ):ℂ:=diagonalLow (2*ξ)*diagonalWeight 1 1 (-s/2) ξ

theorem diagonalLowSymbol_continuous (s:ℝ):Continuous (diagonalLowSymbol s):=
  (diagonalLow_smooth.continuous.comp (continuous_const.mul continuous_id)).mul
    (diagonalWeight_smooth (by norm_num) 1 (-s/2)).continuous

theorem diagonalLowSymbol_integrable (s:ℝ):Integrable (diagonalLowSymbol s):=by
  apply (integrableOn_iff_integrable_of_support_subset (s:=Icc (-4:ℝ) 4) ?_).mp
    ((diagonalLowSymbol_continuous s).continuousOn.integrableOn_compact isCompact_Icc)
  intro ξ hξ
  by_contra hn
  apply hξ
  have H:3/2≤|(2:ℝ)*ξ|:=by
    rw[abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
    have h:4 < |ξ|:=lt_of_not_ge (fun h=>hn (abs_le.mp h))
    linarith
  simp[diagonalLowSymbol,diagonalLow_zero H]

theorem diagonalLowKernel_integral (α s t x:ℝ):
    diagonalLowKernel α s t x=∫ξ,diagonalLowSymbol s ξ*Complex.exp (Complex.I*↑(x*ξ+t*|ξ|^α))/(2*(Real.pi:ℂ)):=by
  unfold diagonalLowKernel actualSmoothTruncatedKernel
  rw[one_mul,intervalIntegral.integral_of_le (by norm_num:(-(4:ℝ))≤4),←integral_div]
  have hEq:∀ξ,(diagonalLowCutoff (ξ/1):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ=
      diagonalLowSymbol s ξ*Complex.exp (Complex.I*↑(x*ξ+t*|ξ|^α)):=by
    intro ξ
    have hL:actualLogWeight 0 0 0 ξ=1:=by simp[actualLogWeight]
    unfold actualFractionalPhysicalRayIntegrand actualPhaseExp diagonalLowSymbol diagonalLowCutoff diagonalLow diagonalWeight diagonalWeightBase actualJapanese
    rw[hL,div_one,div_one,one_mul,one_mul,Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity),
      show (1/(2:ℝ))*(-s)= -s/2 by ring]
    norm_num only[one_pow,one_mul]
    ring
  simp_rw[hEq]
  rw[←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    by_cases hξ:ξ∈Ioc (-(4:ℝ)) 4
    · simp[hξ]
    · rw[indicator_of_notMem hξ]
      have h:4≤|ξ|:=by
        rcases le_or_gt ξ (-4) with h|h
        · rw[abs_of_nonpos (by linarith)];linarith
        · have hh:4<ξ:=lt_of_not_ge (fun H=>hξ ⟨h,H⟩)
          rw[abs_of_nonneg (by linarith)];linarith
      have h':3/2≤|(2:ℝ)*ξ|:=by rw[abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)];linarith
      simp[diagonalLowSymbol,diagonalLow_zero h']

theorem diagonalLowOutput_convolution (α s:ℝ)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ):
    diagonalLowOutput α s T g x=∫y,diagonalLowKernel α s (T x) (x-y)*g y:=by
  let H:=fun ξ y:ℝ=>diagonalLowSymbol s ξ*Complex.exp (Complex.I*↑((x-y)*ξ+T x*|ξ|^α))/(2*(Real.pi:ℂ))*g y
  have hprod:Integrable (fun z:ℝ×ℝ=>diagonalLowSymbol s z.1*g z.2)
      ((volume:Measure ℝ).prod volume):=(diagonalLowSymbol_integrable s).mul_prod g.integrable
  have hH:Integrable (fun z:ℝ×ℝ=>H z.1 z.2) ((volume:Measure ℝ).prod volume):=by
    apply (hprod.norm.div_const (2*Real.pi)).mono
    · have hm:Measurable (fun z:ℝ×ℝ=>H z.1 z.2):=by
        unfold H
        have hE:Measurable (fun z:ℝ×ℝ=>Complex.exp (Complex.I*↑((x-z.2)*z.1+T x*|z.1|^α))):=by fun_prop
        exact ((((diagonalLowSymbol_continuous s).measurable.comp measurable_fst).mul hE).div_const _).mul (g.continuous.measurable.comp measurable_snd)
      exact hm.aestronglyMeasurable
    · exact ae_of_all _ fun z=>by
        dsimp[H]
        rw[norm_mul,norm_div,norm_mul,Complex.norm_exp]
        simp[Complex.mul_re,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,Real.norm_of_nonneg (div_nonneg (norm_nonneg _) Real.two_pi_pos.le),norm_mul]
        rw[div_mul_eq_mul_div];exact le_abs_self _
  calc
    diagonalLowOutput α s T g x=∫ξ,∫y,H ξ y:=by
      unfold diagonalLowOutput diagonalWeightedPhase physicalPhaseDensity fractionalPhase angularFourier
      apply integral_congr_ae
      exact ae_of_all _ fun ξ=>by
        dsimp only
        calc
          _=(diagonalLowSymbol s ξ*Complex.exp (Complex.I*↑(x*ξ+T x*|ξ|^α))/(2*(Real.pi:ℂ)))*
            (∫y,Complex.exp (↑(-y*ξ)*Complex.I)*g y):=by unfold diagonalLowSymbol;ring
          _=_:=by
            rw[←integral_const_mul]
            apply integral_congr_ae
            exact ae_of_all _ fun y=>by
              dsimp[H]
              rw[show (Complex.I*↑((x-y)*ξ+T x*|ξ|^α))=
                Complex.I*↑(x*ξ+T x*|ξ|^α)+↑(-y*ξ)*Complex.I by push_cast;ring,Complex.exp_add]
              ring
    _=∫y,∫ξ,H ξ y:=integral_integral_swap hH
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by
        dsimp only
        rw[diagonalLowKernel_integral,←integral_mul_const]
end
end R532
