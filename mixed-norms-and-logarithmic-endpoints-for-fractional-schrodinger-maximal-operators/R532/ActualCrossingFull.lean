module
public import R532.ActualLorentzCrossingCombine

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualCrossingLow_maximal {α s p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3):
    ∃K:ℝ≥0∞,K≠⊤∧∀g:SchwartzMap ℝ ℂ,
      actualLorentzPower volume (fun x=>((actualRationalMax (fun t x=>actualCrossingLowMultiplier α s t x g) x).toReal:ℂ)) p
        ≤K*(∫⁻x,‖g x‖ₑ^p):=by
  obtain ⟨C,D,hC,hD,H⟩:=actualCrossingLow_max_data (s:=s) hα hα1 (by linarith:1<p)
  obtain ⟨J,hJ,HJ⟩:=actualLorentzLow_bound hp hp3
  refine ⟨J*(C+D),ENNReal.mul_ne_top hJ (ENNReal.add_ne_top.mpr ⟨hC,hD⟩),?_⟩
  intro g
  let F:=actualRationalMax (fun t x=>actualCrossingLowMultiplier α s t x g)
  let f:ℝ→ℂ:=fun x=>(F x).toReal
  let M:=∫⁻x,‖g x‖ₑ^p
  have hp0:0<p:=by linarith
  have hM':=lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hp0)
    ENNReal.ofReal_ne_top (g.memLp _ (ENNReal.ofReal_ne_zero_iff.mpr hp0) volume).eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp0.le] at hM'
  have hM:M≠⊤:=hM'.ne
  obtain ⟨hP,hS⟩:=H g
  have hFin(x:ℝ):F x≠⊤:=by
    intro hx
    have hh:=hS x
    change (F x)^p≤D*M at hh
    rw [hx,ENNReal.top_rpow_of_pos hp0] at hh
    exact ENNReal.mul_ne_top hD hM (top_unique hh)
  have he(x:ℝ):‖f x‖ₑ=F x:=by
    unfold f
    rw [←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hFin x)]
  have hF:Measurable F:=by
    unfold F actualRationalMax
    simp_rw [actualCrossingLowMultiplier_crosswalk α s 1]
    exact actualEndpointMaximal_measurable hα zero_lt_one 0 0 0 _
  have hf:Measurable f:=Complex.continuous_ofReal.measurable.comp hF.ennreal_toReal
  exact HJ f hf C D M hC hD hM (by simp_rw [he];exact hP) (fun x=>by rw [he];exact hS x)

/-- Uniform rational-time maximal Lorentz estimate on the original
crossing, including the genuine full Fourier multiplier and all low
frequencies. -/
theorem actualCrossing_full_lorentz {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3):
    ∃K:ℝ≥0∞,K≠⊤∧∀g:SchwartzMap ℝ ℂ,
      actualLorentzPower volume (fun x=>((actualEndpointMaximal α (actualCrossingOrder α p) 0 0 0 g x).toReal:ℂ)) p
        ≤K*(∫⁻x,‖g x‖ₑ^p):=by
  let s:=actualCrossingOrder α p
  have hs:0<s:=actualCrossingOrder_pos hα hα1 hp hp3
  obtain ⟨K,hK,HK⟩:=actualCrossingHigh_maximal hα hα1 hp hp3
  obtain ⟨L,hL,HL⟩:=actualCrossingLow_maximal (s:=s) hα hα1 hp hp3
  let J:=actualLorentzSumConstant p
  have hJ:J≠⊤:=by
    unfold J actualLorentzSumConstant
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)))) (by norm_num)
  refine ⟨J*(K+L),ENNReal.mul_ne_top hJ (ENNReal.add_ne_top.mpr ⟨hK,hL⟩),?_⟩
  intro g
  let A:=actualRationalMax (fun t x=>actualCrossingHighMultiplier α s t x g)
  let B:=actualRationalMax (fun t x=>actualCrossingLowMultiplier α s t x g)
  let C:=actualEndpointMaximal α s 0 0 0 g
  let F:ℝ→ℂ:=fun x=>(A x).toReal
  let G:ℝ→ℂ:=fun x=>(B x).toReal
  let H:ℝ→ℂ:=fun x=>(C x).toReal
  let R:=2*(∫ξ,‖actualEndpointFourier g ξ‖)/(2*Real.pi)
  have hR:0≤R:=div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _=>norm_nonneg _)) Real.two_pi_pos.le
  have hA(x:ℝ):A x≤ENNReal.ofReal R:=by
    apply actualRationalMax_le_ofReal
    intro t x ht
    rw [actualCrossingHigh_eq]
    exact actualCrossingCutoffMultiplier_bound hα hs _ actualCrossingHighBump_data.1 (by norm_num) actualCrossingHighBump_data.2 _ _ _
  have hB(x:ℝ):B x≤ENNReal.ofReal R:=by
    apply actualRationalMax_le_ofReal
    intro t x ht
    have he:actualCrossingLowMultiplier α s t x g=actualCrossingCutoffMultiplier α s (fun ξ=>actualCrossingLowCutoff (2*ξ)) t x g:=by
      unfold actualCrossingLowMultiplier actualCrossingCutoffMultiplier
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun ξ=>by ring
    rw [he]
    exact actualCrossingCutoffMultiplier_bound hα hs _ (actualCrossingLowCutoff_smooth.continuous.comp (continuous_const.mul continuous_id))
      (by norm_num) (fun ξ=>(actualCrossingLowCutoff_norm (2*ξ)).trans (by norm_num)) _ _ _
  have hC(x:ℝ):C x≤A x+B x:=by
    unfold C actualEndpointMaximal
    apply iSup_le
    intro t
    rw [actualCrossingHighLow_eq hα hs]
    refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact add_le_add (le_iSup (fun q:ℚ=>ENNReal.ofReal ‖actualCrossingHighMultiplier α s (actualEndpointTime (q:ℝ)) x g‖) t)
      (le_iSup (fun q:ℚ=>ENNReal.ofReal ‖actualCrossingLowMultiplier α s (actualEndpointTime (q:ℝ)) x g‖) t)
  have hAf(x:ℝ):A x≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hA x)
  have hBf(x:ℝ):B x≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB x)
  have hCf(x:ℝ):C x≠⊤:=ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hAf x,hBf x⟩) (hC x)
  have hAb(x:ℝ):‖F x‖≤R:=by
    unfold F;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA x)).trans_eq (ENNReal.toReal_ofReal hR)
  have hBb(x:ℝ):‖G x‖≤R:=by
    unfold G;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB x)).trans_eq (ENNReal.toReal_ofReal hR)
  have hCb(x:ℝ):‖H x‖≤2*R:=by
    unfold H;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAf x,hBf x⟩) (hC x)).trans (by
      rw [ENNReal.toReal_add (hAf x) (hBf x)]
      have h₁:=(ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA x)).trans_eq (ENNReal.toReal_ofReal hR)
      have h₂:=(ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB x)).trans_eq (ENNReal.toReal_ofReal hR)
      linarith)
  have hFm:Measurable F:=Complex.continuous_ofReal.measurable.comp (actualRationalMax_measurable _ (by
    simp_rw [actualCrossingHigh_eq];exact actualCrossingCutoffMultiplier_continuous hα hs _ actualCrossingHighBump_data.1 2 actualCrossingHighBump_data.2 g)).ennreal_toReal
  have hGm:Measurable G:=Complex.continuous_ofReal.measurable.comp (actualRationalMax_measurable _ (by
    simp_rw [actualCrossingLowMultiplier_crosswalk α s 1];exact actualEndpoint_multiplier_continuous hα zero_lt_one 0 0 0 _)).ennreal_toReal
  have hDom(x:ℝ):‖H x‖≤‖F x+G x‖:=by
    unfold H F G
    rw [Complex.norm_real,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg,abs_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ←ENNReal.toReal_add (hAf x) (hBf x)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAf x,hBf x⟩) (hC x)
  obtain ⟨_,HJ⟩:=actualLorentz_sum_bound volume F G H hFm hGm hDom
    (actualLorentz_vanishing_bounded volume F hR hAb)
    (actualLorentz_vanishing_bounded volume G hR hBb)
    (actualLorentz_vanishing_bounded volume H (by positivity) hCb) (p:=p) (by linarith)
  refine HJ.trans ?_
  exact (mul_le_mul_right (add_le_add (HK g) (HL g)) J).trans_eq (by rw [←add_mul,mul_assoc])

end
end R532
