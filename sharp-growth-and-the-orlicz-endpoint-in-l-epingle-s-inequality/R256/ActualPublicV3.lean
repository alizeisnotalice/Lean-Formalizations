module

public import R256.ActualR256NormStatements

/-! ## R256.ActualR256Final -/

@[expose] public section

/-! Original R256 v4 Theorems growth and endpoint, actual arbitrary
discrete filtered probability space (indeed finite measure), separable
real or complex Hilbert space, a.e. positive finite weights, exact A_p
power, critical and r-variation, actual weak-L1 norm. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω:Type*} [m0:MeasurableSpace Ω]

theorem actualCriticalStrongFactor_finite (p:ℝ) (hp:1<p) :
    actualCriticalStrongFactor p 1≠⊤ := by
  have hp0 : 0<p := by linarith
  have hpp : 0<p/(p-1) := div_pos hp0 (sub_pos.mpr hp)
  unfold actualCriticalStrongFactor actualSparseFactor
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0≤1/p) ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0≤1/(p/(p-1))) ENNReal.ofReal_ne_top))

def actualR256Cp (p:ℝ) : ℝ := (actualCriticalStrongFactor p 1).toReal

theorem actualR256Cp_eq (p:ℝ) (hp:1<p) : ENNReal.ofReal (actualR256Cp p)=actualCriticalStrongFactor p 1 :=
  ENNReal.ofReal_toReal (actualCriticalStrongFactor_finite p hp)

/-- Integral formula for finite positive exponents with the current convention off the
almost everywhere strongly measurable class. -/
theorem actual_R256_input_LpNorm_eq {H:Type*} [NormedAddCommGroup H]
    (μ:Measure Ω) (f:Ω→H) {p:ℝ} (hp:0<p) :
    (if AEStronglyMeasurable f μ then (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ) ^ (1/p) else ⊤) =
      eLpNorm f (ENNReal.ofReal p) μ := by
  by_cases hm : AEStronglyMeasurable f μ
  · rw [if_pos hm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le]
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
  · rw [if_neg hm, eLpNorm_of_not_aestronglyMeasurable hm]

section RealHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_R256_endpoint_weighted (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p:ℝ} (hp:1<p)
    (w:Ω→ℝ≥0∞) (hw:AEMeasurable w μ) (hwp:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤)
    (hAp:actualAp p μ filt w≠⊤) (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)≠⊤) :
    positiveStrongNorm p (μ.withDensity w) (fun x=>variationLux orliczPsi (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (actualR256Cp p)*(actualAp p μ filt w)^gammaP p*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)^(1/p) := by
  let Q:=(actualAp p μ filt w).toReal
  have hQ : ENNReal.ofReal Q=actualAp p μ filt w := ENNReal.ofReal_toReal hAp
  have h := actual_weighted_critical_ae μ filt hp ENNReal.toReal_nonneg w hw hwp
    (le_of_eq hQ.symm) f hf hfLp
  have hpow : ENNReal.ofReal (Q^gammaP p)=(actualAp p μ filt w)^gammaP p := by
    exact (ENNReal.ofReal_rpow_of_nonneg (show 0≤Q from ENNReal.toReal_nonneg)
      (show 0≤gammaP p from zero_le_one.trans (le_max_left _ _))).symm.trans (congrArg (fun q:ℝ≥0∞=>q^gammaP p) hQ)
  rw [hpow,←actualR256Cp_eq p hp] at h
  exact h

theorem actual_R256_growth_weighted (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p r:ℝ} (hp:1<p) (hr:2<r)
    (w:Ω→ℝ≥0∞) (hw:AEMeasurable w μ) (hwp:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤)
    (hAp:actualAp p μ filt w≠⊤) (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)≠⊤) :
    positiveStrongNorm p (μ.withDensity w) (fun x=>variationR r (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (allGrowthC*growthA r)*(ENNReal.ofReal (actualR256Cp p)*(actualAp p μ filt w)^gammaP p*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)^(1/p)) := by
  let Q:=(actualAp p μ filt w).toReal
  have hQ : ENNReal.ofReal Q=actualAp p μ filt w := ENNReal.ofReal_toReal hAp
  have h := actual_weighted_r_ae μ filt hr hp ENNReal.toReal_nonneg w hw hwp
    (le_of_eq hQ.symm) f hf hfLp
  have hpow : ENNReal.ofReal (Q^gammaP p)=(actualAp p μ filt w)^gammaP p := by
    exact (ENNReal.ofReal_rpow_of_nonneg (show 0≤Q from ENNReal.toReal_nonneg)
      (show 0≤gammaP p from zero_le_one.trans (le_max_left _ _))).symm.trans (congrArg (fun q:ℝ≥0∞=>q^gammaP p) hQ)
  rw [hpow,←actualR256Cp_eq p hp] at h
  exact h

theorem actual_R256_L1_norm_eq (μ:Measure Ω) (f:Ω→H) (hf:Integrable f μ) :
    ENNReal.ofReal (∫ x,‖f x‖ ∂μ)=eLpNorm f 1 μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.norm (Eventually.of_forall (fun _=>norm_nonneg _)),
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  simp_rw [ofReal_norm]

theorem actual_R256_endpoint_weak (μ:Measure Ω) [IsFiniteMeasure μ] (filt:Filtration ℕ m0)
    (f:Ω→H) (hf:Integrable f μ) :
    positiveWeakOne μ (fun x=>variationLux orliczPsi (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal actualCriticalWeakC*eLpNorm f 1 μ := by
  have h := actual_critical_weakNorm μ filt f hf
  have hC : 0≤actualCriticalWeakC := by unfold actualCriticalWeakC; linarith [binaryCriticalD_nonneg]
  rw [ENNReal.ofReal_mul hC,actual_R256_L1_norm_eq μ f hf] at h
  exact h

theorem actual_R256_growth_weak (μ:Measure Ω) [IsFiniteMeasure μ] (filt:Filtration ℕ m0)
    (f:Ω→H) (hf:Integrable f μ) {r:ℝ} (hr:2<r) :
    positiveWeakOne μ (fun x=>variationR r (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (actualCriticalWeakC*allGrowthC*growthA r)*eLpNorm f 1 μ := by
  have h := actual_r_weakNorm μ filt f hf hr
  have hC : 0≤actualCriticalWeakC := by unfold actualCriticalWeakC; linarith [binaryCriticalD_nonneg]
  have hG : 0≤allGrowthC := by unfold allGrowthC; exact mul_nonneg endpointGrowthC_pos.le (zero_le_one.trans (le_max_left _ _))
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC hG) (growthA_nonneg hr)),actual_R256_L1_norm_eq μ f hf] at h
  exact h
end RealHilbert

section ComplexHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_R256_complex_endpoint_weighted (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p:ℝ} (hp:1<p)
    (w:Ω→ℝ≥0∞) (hw:AEMeasurable w μ) (hwp:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤)
    (hAp:actualAp p μ filt w≠⊤) (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)≠⊤) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    positiveStrongNorm p (μ.withDensity w) (fun x=>variationLux orliczPsi (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (actualR256Cp p)*(actualAp p μ filt w)^gammaP p*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)^(1/p) := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact actual_R256_endpoint_weighted μ filt hp w hw hwp hAp f hf hfLp

theorem actual_R256_complex_growth_weighted (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p r:ℝ} (hp:1<p) (hr:2<r)
    (w:Ω→ℝ≥0∞) (hw:AEMeasurable w μ) (hwp:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤)
    (hAp:actualAp p μ filt w≠⊤) (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)≠⊤) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    positiveStrongNorm p (μ.withDensity w) (fun x=>variationR r (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (allGrowthC*growthA r)*(ENNReal.ofReal (actualR256Cp p)*(actualAp p μ filt w)^gammaP p*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)^(1/p)) := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact actual_R256_growth_weighted μ filt hp hr w hw hwp hAp f hf hfLp

theorem actual_R256_complex_endpoint_weak (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) (f:Ω→H) (hf:Integrable f μ) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    positiveWeakOne μ (fun x=>variationLux orliczPsi (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal actualCriticalWeakC*eLpNorm f 1 μ := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact actual_R256_endpoint_weak μ filt f hf

theorem actual_R256_complex_growth_weak (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) (f:Ω→H) (hf:Integrable f μ) {r:ℝ} (hr:2<r) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    positiveWeakOne μ (fun x=>variationR r (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (actualCriticalWeakC*allGrowthC*growthA r)*eLpNorm f 1 μ := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact actual_R256_growth_weak μ filt f hf hr
end ComplexHilbert
end
end R256.Actual

end

/-! ## R256.ActualPublicV3 -/

@[expose] public section

/-! Explicit unweighted specialization and nonvacuous Gaussian witnesses
for the two unchanged numbered statements of the public v3 manuscript. -/
namespace R256.Actual
open MeasureTheory ProbabilityTheory Set Real TopologicalSpace
open scoped ENNReal NNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_R256_endpoint_unweighted (μ:Measure Ω) [IsProbabilityMeasure μ]
    (filt:Filtration ℕ (inferInstance : MeasurableSpace Ω))
    {p:ℝ} (hp:1<p) (f:Ω→H) (hf:Integrable f μ) (hfp:MemLp f (ENNReal.ofReal p) μ) :
    positiveStrongNorm p μ (fun x=>variationLux orliczPsi (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (actualR256Cp p)*eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0:0<p:=by linarith
  have hinput := actual_R256_input_LpNorm_eq μ f hp0
  rw [if_pos hfp.aestronglyMeasurable] at hinput
  have hI:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun _=>1))≠⊤:=by
    rw [withDensity_const,one_smul]
    intro he
    have H := hinput
    rw [he,ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at H
    exact hfp.eLpNorm_ne_top H.symm
  have hW:∀ᵐ x ∂μ,0<(1:ℝ≥0∞) ∧ (1:ℝ≥0∞)≠⊤:=ae_of_all _ (fun _=>⟨zero_lt_one,ENNReal.one_ne_top⟩)
  have h := actual_R256_endpoint_weighted μ filt hp (fun _=>1) measurable_const.aemeasurable hW
      (by rw [actualAp_one];exact ENNReal.one_ne_top) f hf hI
  rw [withDensity_const,one_smul,actualAp_one,ENNReal.one_rpow,mul_one,hinput] at h
  exact h

theorem actual_R256_growth_unweighted (μ:Measure Ω) [IsProbabilityMeasure μ]
    (filt:Filtration ℕ (inferInstance : MeasurableSpace Ω))
    {p r:ℝ} (hp:1<p) (hr:2<r) (f:Ω→H) (hf:Integrable f μ) (hfp:MemLp f (ENNReal.ofReal p) μ) :
    positiveStrongNorm p μ (fun x=>variationR r (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (allGrowthC*growthA r)*(ENNReal.ofReal (actualR256Cp p)*eLpNorm f (ENNReal.ofReal p) μ) := by
  have hp0:0<p:=by linarith
  have hinput := actual_R256_input_LpNorm_eq μ f hp0
  rw [if_pos hfp.aestronglyMeasurable] at hinput
  have hI:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun _=>1))≠⊤:=by
    rw [withDensity_const,one_smul]
    intro he
    have H := hinput
    rw [he,ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at H
    exact hfp.eLpNorm_ne_top H.symm
  have hW:∀ᵐ x ∂μ,0<(1:ℝ≥0∞) ∧ (1:ℝ≥0∞)≠⊤:=ae_of_all _ (fun _=>⟨zero_lt_one,ENNReal.one_ne_top⟩)
  have h := actual_R256_growth_weighted μ filt hp hr (fun _=>1) measurable_const.aemeasurable hW
      (by rw [actualAp_one];exact ENNReal.one_ne_top) f hf hI
  rw [withDensity_const,one_smul,actualAp_one,ENNReal.one_rpow,mul_one,hinput] at h
  exact h

lemma standardGaussian_eLpNorm_pos {p:ℝ≥0∞} (hp:p≠0):
    0<eLpNorm id p (gaussianReal 0 1):=by
  by_contra! h
  have heq:eLpNorm id p (gaussianReal 0 1)=0:=le_antisymm h bot_le
  have hae:(id:ℝ→ℝ)=ᵐ[gaussianReal 0 1] 0:=
    (eLpNorm_eq_zero_iff hp).mp heq
  have hvol:(id:ℝ→ℝ)=ᵐ[volume] 0:=(gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hae
  have hnull:volume {x:ℝ|x≠0}=0:=by
    simpa only [Filter.EventuallyEq,ae_iff,id_eq,Pi.zero_apply] using hvol
  have hc:volume (Ioo (1:ℝ) 2)=0:=le_antisymm
    ((measure_mono (show Ioo (1:ℝ) 2⊆{x:ℝ|x≠0} from fun x hx=>ne_of_gt (zero_lt_one.trans hx.1))).trans_eq hnull) bot_le
  rw [Real.volume_Ioo] at hc
  norm_num at hc

lemma gaussian_terminal_eLpNorm_nonzero {N:ℕ} (hN:0<N) {p:ℝ≥0∞} (hp:p≠0):
    0<eLpNorm (gPartial N N) p (gMeasure N 1):=by
  rw [gaussian_terminal_eLpNorm]
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN : 0<(N:ℝ))),standardGaussian_eLpNorm_pos hp⟩

lemma gaussian_terminal_eLpNorm_finite (N:ℕ) {p:ℝ≥0∞} (hp:p≠⊤):
    eLpNorm (gPartial N N) p (gMeasure N 1)≠⊤:=by
  rw [gaussian_terminal_eLpNorm]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp_id_gaussianReal' (μ:=0) (v:=1) _ hp).eLpNorm_ne_top

/-- Nontrivial matching Gaussian lower norm statements, including explicit
strictly positive finite denominators and the genuine finite time model. -/
theorem actual_public_growth_lower (r p:ℝ) (hr:2<r) (hp:1<p)
    (hnear:Real.exp 16+201≤1/(r-2)) :
    let N:ℕ:=2^(Nat.floor (1/(r-2)))
    0<N ∧
    0<eLpNorm (gPartial N N) (ENNReal.ofReal p) (gMeasure N 1) ∧
    eLpNorm (gPartial N N) (ENNReal.ofReal p) (gMeasure N 1)≠⊤ ∧
    0<eLpNorm (gPartial N N) 1 (gMeasure N 1) ∧
    eLpNorm (gPartial N N) 1 (gMeasure N 1)≠⊤ ∧
    ENNReal.ofReal (gaussianGrowthLowerC p*growthA r)*
      eLpNorm (gPartial N N) (ENNReal.ofReal p) (gMeasure N 1)≤
        positiveStrongNorm p (gMeasure N 1)
          (fun x=>variationR r (actualConditionalPath (gMeasure N 1) (gFiltration N) (gPartial N N) x)) ∧
    ENNReal.ofReal (gaussianGrowthLowerC 1*growthA r)*
      eLpNorm (gPartial N N) 1 (gMeasure N 1)≤
        positiveWeakOne (gMeasure N 1)
          (fun x=>variationR r (actualConditionalPath (gMeasure N 1) (gFiltration N) (gPartial N N) x)):=by
  dsimp only
  have hN:0<(2:ℕ)^(Nat.floor (1/(r-2))):=by positivity
  have hpp:0<p:=by linarith
  exact ⟨hN,gaussian_terminal_eLpNorm_nonzero hN (ENNReal.ofReal_ne_zero_iff.mpr hpp),
    gaussian_terminal_eLpNorm_finite _ ENNReal.ofReal_ne_top,
    gaussian_terminal_eLpNorm_nonzero hN one_ne_zero,gaussian_terminal_eLpNorm_finite _ ENNReal.one_ne_top,
    actual_gaussian_growth_norm_lower r p hr hp.le hnear⟩

end
end R256.Actual

end
