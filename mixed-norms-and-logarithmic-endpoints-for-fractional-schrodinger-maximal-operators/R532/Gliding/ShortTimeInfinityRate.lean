module
public import R532.Gliding.ShortTimeTestAverage
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section

/-- The literal pointwise maximal of the actual Schrödinger difference. -/
def shortDifferenceMaximal (α T:ℝ)(f:GlideSchwartz)(x:ℝ):ℝ≥0∞:=
  ⨆t : {t:ℝ // |t|≤T}, ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖

/-- The literal essential supremum normalization for the (1,∞) endpoint. -/
def shortDifferenceInfinityNorm (α T:ℝ)(f:GlideSchwartz):ℝ≥0∞:=
  essSup (shortDifferenceMaximal α T f) volume

theorem shortDifferenceInfinity_point {α T t:ℝ}(ht: |t|≤T)(f:GlideSchwartz)(x:ℝ):
    ENNReal.ofReal ‖shortDifferenceObserve α t f x‖≤shortDifferenceInfinityNorm α T f:=by
  let M:=shortDifferenceInfinityNorm α T f
  have hAE:∀ᵐ y : ℝ ∂volume,ENNReal.ofReal ‖shortDifferenceObserve α t f y‖≤M:=by
    filter_upwards [ENNReal.ae_le_essSup (shortDifferenceMaximal α T f) (μ:=volume)] with y hy
    exact (le_iSup (fun t:{t:ℝ // |t|≤T}=>ENNReal.ofReal ‖shortDifferenceObserve α t.val f y‖) ⟨t,ht⟩).trans hy
  have hC:Continuous (shortDifferenceObserve α t f):=(glideObserve_continuous α t f).sub f.continuous
  have hClosed:IsClosed {y:ℝ|ENNReal.ofReal ‖shortDifferenceObserve α t f y‖≤M}:=
    isClosed_le (ENNReal.continuous_ofReal.comp hC.norm) continuous_const
  have H:= (hClosed.dense_iff).mp (Measure.dense_of_ae hAE)
  exact show x∈{y:ℝ|ENNReal.ofReal ‖shortDifferenceObserve α t f y‖≤M} by rw [H];exact mem_univ _

theorem shortDifferenceInfinity_upper {α γ:ℝ}(hα:0<α)(hγ:1<γ):
    ∃C>0,∀ᶠ A:ℝ in atTop,∀f:GlideSchwartz,
      shortDifferenceInfinityNorm α (A^(-α)) f≤
        ENNReal.ofReal (C*(actualLogLevel 1 A)^(1-γ)*‖(shortWeightedInput 1 γ f).toLp 1‖):=by
  obtain ⟨C,hC,hU⟩:=shortDifferenceObserve_upper hα hγ
  refine ⟨C,hC,?_⟩
  filter_upwards [hU] with A hU
  intro f
  unfold shortDifferenceInfinityNorm
  refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_of_le (ae volume) (fun _=>bot_le))
  apply ae_of_all _
  intro x
  unfold shortDifferenceMaximal
  exact iSup_le (fun t=>ENNReal.ofReal_le_ofReal (hU t.val t.property f x))

theorem shortDifferenceInfinity_lower {α γ:ℝ}(hα:0<α)(hγ:1<γ):
    ∃c>0,∃K>0,∀ᶠ A:ℝ in atTop,∃f:GlideSchwartz,∃t:ℝ,
      0<t ∧ t≤A^(-α) ∧ ‖(shortWeightedInput 1 γ f).toLp 1‖≤K ∧
      c*(actualLogLevel 1 A)^(1-γ)≤‖shortDifferenceObserve α t f 0‖ ∧
      ENNReal.ofReal (c*(actualLogLevel 1 A)^(1-γ))≤shortDifferenceInfinityNorm α (A^(-α)) f:=by
  obtain ⟨c,hc,hAvg⟩:=shortTimeTest_average_lower hα hγ
  let K:ℝ:=∫x,‖glideCutoffKernel 1 (by norm_num) x‖
  have hK:0≤K:=integral_nonneg (fun _=>norm_nonneg _)
  refine ⟨c,hc,K+1,by linarith,?_⟩
  filter_upwards [hAvg,eventually_ge_atTop (1:ℝ)] with A hAvg hA
  let T:=A^(-α)
  let R:=A^4/(2*Real.pi)
  have hT:0<T:=Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _
  have hR:0<R:=by unfold R;positivity
  let f:=shortTimeTest γ R hR
  let L:=c*(actualLogLevel 1 A)^(1-γ)
  have hL:0<L:=by unfold L;positivity [actualLogLevel_pos 1 A]
  let D:=fun t=>∫η in -2*R..2*R,shortTimeTestDensity α γ R t η
  have hDC:Continuous D:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (shortTimeTestDensity_continuous hα γ R) _ _
  have hTt:T/2≤T:=by linarith
  have hEx:∃t∈Icc (T/2) T,L≤D t:=by
    by_contra! hh
    have hE:(∫t in T/2..T,D t)≤(T/2)*L:=by
      calc
        _≤∫t in T/2..T,L:=intervalIntegral.integral_mono_on hTt (hDC.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (fun t ht=>(hh t ht).le)
        _=_:=by rw [intervalIntegral.integral_const,smul_eq_mul];ring
    have hA':T*L≤∫t in T/2..T,D t:=by
      change _≤_ at hAvg
      exact (show T*L=c*T*(actualLogLevel 1 A)^(1-γ) by unfold L;ring).le.trans hAvg
    have H:0<T*L:=mul_pos hT hL
    nlinarith only [hA',hE,H]
  obtain ⟨t,ht,hGood⟩:=hEx
  have ht₀:0<t:=(half_pos hT).trans_le ht.1
  have hNorm:‖(shortWeightedInput 1 γ f).toLp 1‖≤K+1:=(shortTimeTest_norm γ R hR).le.trans (by linarith)
  have hObs:L≤‖shortDifferenceObserve α t f 0‖:=by
    have HE:=shortTimeTest_observe (γ:=γ) hα hR t
    change -(shortDifferenceObserve α t f 0).re=D t at HE
    rw [←HE] at hGood
    exact hGood.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  refine ⟨f,t,ht₀,ht.2,hNorm,hObs,?_⟩
  exact (ENNReal.ofReal_le_ofReal hObs).trans (shortDifferenceInfinity_point (by rw [abs_of_pos ht₀];exact ht.2) f 0)

end
end R532
