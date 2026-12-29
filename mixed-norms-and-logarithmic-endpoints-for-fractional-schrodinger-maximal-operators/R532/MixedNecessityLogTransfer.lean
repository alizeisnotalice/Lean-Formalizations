module
public import R532.MixedNecessityLogTail

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 5000000

theorem mixedNecessityLogSymbol_integrable {D:ℝ}(hD:0<D)(γ:ℝ):
    IntegrableOn (shortInteriorTriangleDensity (mixedNecessityLogSymbol D γ)) (Ioi 0) ∧
    Tendsto (mixedNecessityLogSymbol D γ) atTop (𝓝 0) ∧
    Tendsto (fun u=>u*deriv (mixedNecessityLogSymbol D γ) u) atTop (𝓝 0):=by
  obtain ⟨C,hC,HT⟩:=mixedNecessityLogSymbol_tail hD γ
  let m:=mixedNecessityLogSymbol D γ
  have hCdiff:Continuous (shortInteriorTriangleDensity m):=by
    have h1:ContDiff ℝ ∞ (deriv m):=(mixedNecessityLogSymbol_smooth D γ).deriv'
    have h2:ContDiff ℝ ∞ (deriv (deriv m)):=h1.deriv'
    exact continuous_id.mul h2.continuous
  have hI:IntegrableOn (shortInteriorTriangleDensity m) (Icc 0 1):=hCdiff.continuousOn.integrableOn_compact isCompact_Icc
  have hI':IntegrableOn (shortInteriorTriangleDensity m) (Ioi 1):=by
    have H0:IntegrableOn (fun u:ℝ=>C*u^(-D/2-1)) (Ioi 1):=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -D/2-1 < -1) (by norm_num:0<(1:ℝ))).const_mul C
    apply H0.mono' hCdiff.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    have hu':1<u:=hu
    have hu0:0<u:=by linarith
    rw [Real.norm_eq_abs]
    unfold shortInteriorTriangleDensity
    have H:|u*deriv (deriv m) u| * u≤C*u^(-D/2):=by
      calc
        _=|u*deriv (deriv m) u| * |u|:=by rw [abs_of_pos hu0]
        _=|(u*deriv (deriv m) u)*u|:=(abs_mul _ _).symm
        _=|u^2*deriv (deriv m) u|:=by congr 1;ring
        _≤_:=(HT u hu'.le).2.2.2
    have H':|u*deriv (deriv m) u|≤C*u^(-D/2)/u:=(le_div_iff₀ hu0).2 H
    rw [Real.rpow_sub hu0,Real.rpow_one]
    exact H'.trans_eq (by ring)
  have hI0:IntegrableOn (shortInteriorTriangleDensity m) (Ioi 0):=
    (hI.union hI').mono_set (fun u hu=>by rcases le_total u 1 with h|h;exact Or.inl ⟨hu.le,h⟩;by_cases hh:u=1;exact Or.inl ⟨hu.le,hh.le⟩;exact Or.inr (lt_of_le_of_ne h (Ne.symm hh)))
  have hR:Tendsto (fun u:ℝ=>C*u^(-D/2)) atTop (𝓝 0):=by
    simpa only [neg_div,mul_zero] using (tendsto_rpow_neg_atTop (show 0<D/2 by positivity)).const_mul C
  refine ⟨hI0,?_,?_⟩
  · exact squeeze_zero' ((eventually_ge_atTop (1:ℝ)).mono fun u hu=>(HT u hu).1)
      ((eventually_ge_atTop (1:ℝ)).mono fun u hu=>(HT u hu).2.1) hR
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ((eventually_ge_atTop (1:ℝ)).mono fun u hu=>by
      rw [Real.norm_eq_abs];exact (HT u hu).2.2.1) hR

theorem mixedNecessityLogSymbol_physical (D γ:ℝ)(g:GlideSchwartz):
    (shortWeightedInput (-D) γ g:ℝ→ℂ)=shortInteriorMultiplier (mixedNecessityLogSymbol D γ) g:=by
  funext x
  let f:=shortWeightedInput (-D) γ g
  change f x=_
  conv_lhs=>rw [show f=𝓕⁻ (𝓕 f) by rw [fourierInv_fourier_eq],glideInverse_integral]
  unfold shortInteriorMultiplier
  apply integral_congr_ae
  refine ae_of_all _ (fun η=>?_ )
  dsimp only
  unfold f shortWeightedInput
  rw [SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,SchwartzMap.smulLeftCLM_apply_apply (glidePaperSymbol_temperate _ _ _ _),smul_eq_mul]
  have hE:shortInteriorWeight D (-γ) (2*Real.pi*η)=shortInteriorWeight D (-γ) (2*Real.pi*|η|):=by
    by_cases h:0≤η
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),show 2*Real.pi*(-η)=-(2*Real.pi*η) by ring]
      simp [shortInteriorWeight,glideJapanese_even,glideLogLevel_even]
  have H:=shortInteriorWeight_symbol D (-γ) η
  rw [neg_neg] at H
  rw [H,hE]
  rfl

theorem mixedNecessityLogTransfer_bound {D:ℝ}(hD:0<D)(γ:ℝ){p:ℝ≥0∞}(hp:2≤p):
    ∃C>0,∀g:GlideSchwartz,eLpNorm (shortWeightedInput (-D) γ g) p volume≤ENNReal.ofReal C*eLpNorm g p volume:=by
  let m:=mixedNecessityLogSymbol D γ
  let A:=4*shortInteriorKernelMass*(∫u in Ioi 0,|shortInteriorTriangleDensity m u|)
  let C:=A+1
  obtain ⟨hI,hL1,hL2⟩:=mixedNecessityLogSymbol_integrable hD γ
  have hm:ContDiffOn ℝ 2 m (Ioi 0):=((mixedNecessityLogSymbol_smooth D γ).of_le (by simp)).contDiffOn
  have hA:0≤A:=by unfold A;positivity [shortInteriorKernelMass_nonneg,integral_nonneg (μ:=volume.restrict (Ioi 0)) (fun u:ℝ=>abs_nonneg (shortInteriorTriangleDensity m u))]
  have hC:0<C:=by unfold C;linarith
  refine ⟨C,hC,?_⟩
  intro g
  have hAC:ENNReal.ofReal A≤ENNReal.ofReal C:=ENNReal.ofReal_le_ofReal (by unfold C;linarith)
  by_cases htop:p=⊤
  · rw [htop,eLpNorm_exponent_top (shortWeightedInput (-D) γ g).continuous.aestronglyMeasurable,eLpNorm_exponent_top g.continuous.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    apply ae_of_all
    intro x
    have H:=shortInteriorMultiplier_split m 0 hm hI hL1 hL2 g x
    rw [Complex.ofReal_zero,zero_mul,zero_add] at H
    rw [←ofReal_norm,mixedNecessityLogSymbol_physical D γ g,H]
    refine (shortInteriorTriangleMix_dominated m hI g x).trans ?_
    unfold shortInteriorConvolution
    let K:=shortInteriorTriangleEnvelope m
    have hK:Measurable K:=shortInteriorTriangleEnvelope_measurable m
    calc
      _≤∫⁻y,K (x-y)*eLpNormEssSup g volume:=by
        apply lintegral_mono_ae
        filter_upwards [ae_le_eLpNormEssSup (f:=g) (μ:=volume)] with y hy
        exact mul_le_mul_right hy _
      _=(∫⁻y,K y)*eLpNormEssSup g volume:=by
        have hKm:Measurable (fun y:ℝ=>K (x-y)):=hK.comp (by fun_prop)
        rw [lintegral_mul_const _ hKm,((volume:Measure ℝ).measurePreserving_sub_left x).lintegral_comp hK]
      _≤_:=mul_le_mul_left ((shortInteriorTriangleEnvelope_mass m hI).trans hAC) _
  · have hP:1<p.toReal:=by
      have H:=ENNReal.toReal_mono htop hp
      norm_num at H
      linarith
    have hP0:0<p.toReal:=by linarith
    have he:p=ENNReal.ofReal p.toReal:=(ENNReal.ofReal_toReal htop).symm
    rw [he,←shortInteriorLpNorm_eq_eLpNorm hP0,←shortInteriorLpNorm_eq_eLpNorm hP0,mixedNecessityLogSymbol_physical]
    have H:=shortInteriorMultiplier_bound m 0 hm hI hL1 hL2 hP g
    rw [abs_zero,zero_add] at H
    exact H.trans (mul_le_mul_left hAC _)

end
end R532
