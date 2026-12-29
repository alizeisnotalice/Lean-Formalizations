module
public import R532.Gliding.BandpassGram

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform Finset
open scoped Classical ENNReal Topology BigOperators FourierTransform SchwartzMap ContDiff ComplexConjugate
noncomputable section

theorem glideExponentialSum_measurable (I:Finset ℤ)(X:ℤ→ℝ):Measurable (glideExponentialSum I X):=
  Finset.measurable_fun_sum _ (fun i _=>(glideTranslateSymbol_temperate (X i)).1.continuous.measurable)

theorem glideGram_integrable {R:ℝ}(hR:0<R)(I:Finset ℤ)(X:ℤ→ℝ):
    Integrable (fun η=>glideCutoff (η/R)*‖glideExponentialSum I X η‖^2):=by
  have H:Integrable (fun η=>glideCutoff (η/R)):=(glideCutoffSchwartz R hR).integrable.norm.congr
    (ae_of_all _ (fun η=>by dsimp only;rw [glideCutoffSchwartz_apply,glideCutoffFn,Complex.norm_real,Real.norm_of_nonneg (glideCutoff_bounds _).1]))
  exact H.mul_bdd ((glideExponentialSum_measurable I X).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ (fun η=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) (glideExponentialSum_norm I X η) _))

theorem glideGram_bessel {R h:ℝ}(hR:0<R)(hh:0<h)(hScale:1≤R*h)
    (I:Finset ℤ)(Z:ℤ→ℝ)(hZ:∀i,Z i∈glideJitterInterval):
    (∫η,glideCutoff (η/R)*‖glideExponentialSum I (glideJitterLocations h Z) η‖^2)≤
      glideGramConstant*R*(I.card:ℝ):=by
  let X:=glideJitterLocations h Z
  have hN:0≤∫η,glideCutoff (η/R)*‖glideExponentialSum I X η‖^2:=
    integral_nonneg (fun η=>mul_nonneg (glideCutoff_bounds _).1 (sq_nonneg _))
  have H:=congrArg norm (glideGram_integral hR I X)
  rw [Complex.norm_real,Real.norm_of_nonneg hN] at H
  rw [H]
  calc
    _ ≤ ∑i∈I,‖∑j∈I,glideCutoffKernel R hR (X j-X i)‖:=norm_sum_le _ _
    _ ≤ ∑i∈I,∑j∈I,‖glideCutoffKernel R hR (X j-X i)‖:=Finset.sum_le_sum (fun i _=>norm_sum_le _ _)
    _ = ∑i∈I,∑j∈I,‖glideCutoffKernel R hR (X i-X j)‖:=Finset.sum_comm
    _ ≤ ∑_i∈I,(glideGramConstant*R):=Finset.sum_le_sum (fun i _=>glideCutoffKernel_row hh hR hScale Z hZ I i)
    _ = _:=by simp [nsmul_eq_mul];ring

theorem glideBessel_band {R h:ℝ}(hR:0<R)(hh:0<h)(hScale:1≤R*h)
    (I:Finset ℤ)(Z:ℤ→ℝ)(hZ:∀i,Z i∈glideJitterInterval):
    (∫η in Set.Icc (-R) R,‖glideExponentialSum I (glideJitterLocations h Z) η‖^2)≤
      glideGramConstant*R*(I.card:ℝ):=by
  let X:=glideJitterLocations h Z
  let B:=Set.Icc (-R) R
  let f:=fun η=>‖glideExponentialSum I X η‖^2
  have hB:MeasurableSet B:=measurableSet_Icc
  have hf:IntegrableOn f B:=IntegrableOn.of_bound
    (by unfold B;rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top)
    ((glideExponentialSum_measurable I X).norm.pow_const 2).aestronglyMeasurable _
    (ae_of_all _ (fun η=>by unfold f;rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) (glideExponentialSum_norm I X η) _))
  have hW:∀η,B.indicator f η≤glideCutoff (η/R)*f η:=by
    intro η
    by_cases h:η∈B
    · rw [indicator_of_mem h,glideCutoff_one (by rw [abs_div,abs_of_pos hR,div_le_one hR];exact abs_le.mpr h),one_mul]
    · rw [indicator_of_notMem h]
      exact mul_nonneg (glideCutoff_bounds _).1 (sq_nonneg _)
  have H:=integral_mono (hf.integrable_indicator hB) (glideGram_integrable hR I X) hW
  rw [integral_indicator hB] at H
  exact H.trans (glideGram_bessel hR hh hScale I Z hZ)

theorem glideSchwartzPlancherel (f:GlideSchwartz):‖f.toLp 2‖^2=∫η,‖(𝓕 f) η‖^2:=by
  have hNorm:‖f.toLp 2‖=‖(𝓕 f).toLp 2‖:=by
    rw [← SchwartzMap.toLp_fourier_eq,Lp.norm_fourier_eq]
  rw [hNorm]
  have H:=SchwartzMap.norm_toLp' (f:=𝓕 f) (μ:=(volume:Measure ℝ)) (p:=2) (by norm_num) (by norm_num)
  have H':‖(𝓕 f).toLp 2‖ = (∫η,‖(𝓕 f) η‖^2)^(1/2:ℝ):=by
    simpa only [ENNReal.toReal_ofNat,inv_eq_one_div,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] using H
  rw [H']
  let A:ℝ:=∫η,‖(𝓕 f) η‖^2
  have hI:0≤A:=integral_nonneg (fun _=>sq_nonneg _)
  change (A^(1/2:ℝ))^2=A
  rw [← Real.rpow_natCast,← Real.rpow_mul hI]
  norm_num

theorem glideBandpassInput_L2_sq_integral {ι:Type*}(I:Finset ι)(X:ι→ℝ)(h R S:ℝ)(hR:0<R)(hS:0<S)(s γ κ τ:ℝ):
    ‖(glideBandpassInput I X h R S hR hS s γ κ τ).toLp 2‖^2=
      ∫η,‖(𝓕 (glideBandpassInput I X h R S hR hS s γ κ τ)) η‖^2:=
  glideSchwartzPlancherel _

end
end R532
