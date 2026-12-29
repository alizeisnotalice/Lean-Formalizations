module
public import R532.Gliding.ShortTimeTest

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section

theorem shortTimeTest_average_swap {α γ R T:ℝ}(hα:0<α)(hR:0<R)(hT:0<T):
    (∫t in T/2..T,∫η in -2*R..2*R,shortTimeTestDensity α γ R t η)=
    ∫η in -2*R..2*R,((∫t in T/2..T,1-Real.cos (t*|2*Real.pi*η| ^α))*
      shortInverseWeight γ (2*Real.pi*η)*glideCutoff (η/R)):=by
  have hTl:T/2≤T:=by linarith
  have hRl:-2*R≤2*R:=by linarith
  have hC:=shortTimeTestDensity_continuous hα γ R
  let F:=fun p:ℝ×ℝ=>shortTimeTestDensity α γ R p.1 p.2
  have hInt:Integrable F ((volume.restrict (Ioc (T/2) T)).prod (volume.restrict (Ioc (-2*R) (2*R)))):=by
    rw [Measure.prod_restrict]
    have H:IntegrableOn F (Icc (T/2) T ×ˢ Icc (-2*R) (2*R)) (volume.prod volume):=hC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact H.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le hTl,intervalIntegral.integral_of_le hRl]
  rw [integral_integral_swap hInt]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro η hη
  unfold shortTimeTestDensity
  dsimp only
  rw [integral_mul_const,integral_mul_const]

theorem shortTimeTest_average_lower {α γ:ℝ}(hα:0<α)(hγ:1<γ):
    ∃c>0,∀ᶠ A:ℝ in atTop,
      let T:=A^(-α)
      let R:=A^4/(2*Real.pi)
      (∫t in T/2..T,∫η in -2*R..2*R,shortTimeTestDensity α γ R t η)≥
      c*T*(actualLogLevel 1 A)^(1-γ):=by
  obtain ⟨c,hc,hSeg⟩:=shortInverseWeight_segment_lower hγ
  let d:=c/(8*Real.pi)
  refine ⟨d,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1),(tendsto_rpow_atTop hα).eventually_ge_atTop 8] with A hA hAα
  dsimp only
  let T:=A^(-α)
  let R:=A^4/(2*Real.pi)
  let S:=A^2/(2*Real.pi)
  let f:=fun η:ℝ=>(∫t in T/2..T,1-Real.cos (t*|2*Real.pi*η| ^α))*
      shortInverseWeight γ (2*Real.pi*η)*glideCutoff (η/R)
  have hA₁:1<A:=(Real.one_lt_exp_iff.mpr (by norm_num:0<(1:ℝ))).trans_le hA
  have hA₀:0<A:=zero_lt_one.trans hA₁
  have hπ:0<2*Real.pi:=by positivity
  have hR:0<R:=by unfold R;positivity
  have hS:0<S:=by unfold S;positivity
  have hT:0<T:=Real.rpow_pos_of_pos hA₀ _
  have hSR:S≤R:=div_le_div_of_nonneg_right (by
    calc
      A^2≤A^2*A^2:=le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA₁.le)
      _=A^4:=by ring) hπ.le
  have hR':-2*R≤2*R:=by linarith
  have hTl:T/2≤T:=by linarith
  rw [shortTimeTest_average_swap hα hR hT]
  change c/(8*Real.pi)*T*(actualLogLevel 1 A)^(1-γ)≤∫η in -2*R..2*R,f η
  have hF:∀η,0≤f η:=fun η=>mul_nonneg (mul_nonneg (shortTimeAverage_cos_nonneg hT) (shortInverseWeight_pos γ _).le) (glideCutoff_bounds _).1
  have hFC:Continuous f:=by
    have hU:Continuous (fun η:ℝ=>∫t in T/2..T,1-Real.cos (t*|2*Real.pi*η| ^α)):=by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      fun_prop (disch:=positivity)
    exact (hU.mul ((shortInverseWeight_continuous γ).comp (by fun_prop))).mul (glideCutoff_smooth.continuous.comp (by fun_prop))
  have hFseg:(∫η in S..R,f η)≤∫η in -2*R..2*R,f η:=by
    rw [intervalIntegral.integral_of_le hSR,intervalIntegral.integral_of_le hR']
    exact setIntegral_mono_set (hFC.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun x=>hF x) (ae_of_all _ fun x hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hPt:∀η∈Icc S R,(T/4)*shortInverseWeight γ (2*Real.pi*η)≤f η:=by
    intro η hη
    have hη₀:0<η:=hS.trans_le hη.1
    have hCut:glideCutoff (η/R)=1:=glideCutoff_one (by rw [abs_div,abs_of_pos hR,abs_of_pos hη₀];exact (div_le_one hR).mpr hη.2)
    have hηA:A^2≤2*Real.pi*η:=by
      have H: A^2/(2*Real.pi)≤η:=hη.1
      linarith only [(div_le_iff₀ hπ).mp H]
    have hFreq:0< |2*Real.pi*η| ^α:=Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero hπ.ne' hη₀.ne')) _
    have hLarge:8≤T*|2*Real.pi*η| ^α:=by
      rw [abs_of_pos (mul_pos hπ hη₀)]
      have H: (A^2)^α≤(2*Real.pi*η)^α:=Real.rpow_le_rpow (by positivity) hηA hα.le
      have H':T*(A^2)^α=A^α:=by unfold T;rw [←Real.rpow_natCast,←Real.rpow_mul hA₀.le,←Real.rpow_add hA₀];congr 1;ring
      exact hAα.trans (H' ▸ mul_le_mul_of_nonneg_left H hT.le)
    unfold f
    rw [hCut,mul_one]
    exact mul_le_mul_of_nonneg_right (shortTimeAverage_cos_lower hT hFreq hLarge) (shortInverseWeight_pos γ _).le
  have hMain:(T/4)*(∫η in S..R,shortInverseWeight γ (2*Real.pi*η))≤∫η in S..R,f η:=by
    rw [←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hSR (((shortInverseWeight_continuous γ).comp (by fun_prop)).const_mul _ |>.intervalIntegrable _ _) (hFC.intervalIntegrable _ _) hPt
  have hScale:(∫η in S..R,shortInverseWeight γ (2*Real.pi*η))=
      (2*Real.pi)⁻¹*(∫x in A^2..A^4,shortInverseWeight γ x):=by
    rw [intervalIntegral.integral_comp_mul_left _ hπ.ne']
    unfold S R
    rw [mul_div_cancel₀ _ hπ.ne',mul_div_cancel₀ _ hπ.ne',smul_eq_mul]
  rw [hScale] at hMain
  calc
    _≤(T/4)*((2*Real.pi)⁻¹*(∫x in A^2..A^4,shortInverseWeight γ x)):=by
      have HH:=mul_le_mul_of_nonneg_left (hSeg A hA) (show 0≤T/4*(2*Real.pi)⁻¹ by positivity)
      exact (le_of_eq (by ring)).trans (HH.trans_eq (by ring))
    _≤_:=hMain.trans hFseg

end
end R532
