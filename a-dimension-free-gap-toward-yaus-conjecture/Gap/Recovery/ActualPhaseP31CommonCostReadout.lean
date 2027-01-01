module
public import Gap.Recovery.ActualPhaseP31CommonJet
public import Gap.Geometry.CommonGradientLawM6
public import Gap.Geometry.CommonChargeDefectM10

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s c C T : ℝ} {hn:0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

theorem actual_P31_common_jet_fisher_time (B : Transport.Range S c C T)
    {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    (hF : ∀ x,|f x|≤1) (hsupp : ∀ x∉Icc c C,f x=0)
    {D : ℝ} (hDeriv : ∀ x,|deriv f x|≤D) (W : ActualP31CommonJet B f) :
    (∫⁻ t,∫⁻ x,ENNReal.ofReal (⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x)
      ∂weighted ρ ∂logTime T)≤
        2*ENNReal.ofReal (commonBandLength c C)*
          ENNReal.ofReal (∑ i∈S.indices,S.c i*∫ x,componentFisherBase (S.component i) x∂weighted ρ)+
        8*ENNReal.ofReal (D^2)*commonScaleGradientBudget B := by
  unfold commonScaleGradientBudget
  refine le_trans ?_ (actual_common_scale_fisher_time B hF hsupp hDeriv)
  apply lintegral_mono_ae
  filter_upwards [Comparison.ae_time T] with t ht
  apply lintegral_mono_ae
  filter_upwards [(actual_P31_common_jet_fisher B hf hfC hF hsupp W ht).2.2] with x hx
  exact ENNReal.ofReal_le_ofReal hx

theorem actual_P31_common_jet_intrinsic_le_fisher (B : Transport.Range S c C T)
    {f : ℝ→ℝ} (W : ActualP31CommonJet B f) :
    (∫⁻ t,∫⁻ x,ENNReal.ofReal (⟪A x (W.grad t x),W.grad t x⟫_ℝ)∂weighted ρ∂logTime T)≤
      2*(∫⁻ t,∫⁻ x,ENNReal.ofReal (⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x)
        ∂weighted ρ∂logTime T) := by
  rw [←lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠⊤)]
  apply lintegral_mono_ae
  filter_upwards [Comparison.ae_time T] with t ht
  rw [←lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠⊤)]
  apply lintegral_mono_ae
  have hZ := (Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le (W.zero t ht)
  filter_upwards [hZ,pair.2.2.1.2.1] with x hx hr
  have hB := W.bounded t x
  have hE : 0≤⟪A x (W.grad t x),W.grad t x⟫_ℝ := (pair.2.2.2 x hr).2.1.2.2.1 _
  have hL : ⟪A x (W.grad t x),W.grad t x⟫_ℝ≤2*(⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x) := by
    rcases hB.1.eq_or_lt with h0|hp
    · simp [hx h0.symm,←h0]
    · rw [←mul_div_assoc,le_div_iff₀ hp,mul_comm 2]
      exact mul_le_mul_of_nonneg_left hB.2 hE
  exact (ENNReal.ofReal_le_ofReal hL).trans_eq (by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat])

theorem actual_P31_common_jet_defect_time (B : Transport.Range S c C T)
    {f : ℝ→ℝ} (hF : ∀ x,|f x|≤1)
    (hUpper : ∀ᵐ x∂round n,S.weight x≤2)
    (W : ActualP31CommonJet B f) :
    (∫⁻ t,∫⁻ x,ENNReal.ofReal (chargeDefectDensity ρ (W.val t) A x) ∂round n∂logTime T)≤
      ENNReal.ofReal (commonBandLength c C*2*(∑ i∈S.indices,S.c i*(S.component i).M^2*
        ∫ x,chargeDefectDensity ρ (weightedH2Value p (S.component i).q) A x∂round n)) := by
  apply actual_common_charge_defect_time B (by norm_num) hUpper
  filter_upwards [Comparison.ae_time T] with t ht
  have h := (Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le (W.val_eq t ht)
  filter_upwards [h] with x hx
  have hV := W.bounded t x
  refine ⟨?_,fun hx=>(W.support t ht x hx).1⟩
  rw [abs_of_nonneg hV.1,hx]
  apply mul_le_of_le_one_right ((S.weight_bounded B.hs.le).1 x)
  change (f (S.scale t x/s))^2≤1
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF _) 2

end YauGap.Recovery
