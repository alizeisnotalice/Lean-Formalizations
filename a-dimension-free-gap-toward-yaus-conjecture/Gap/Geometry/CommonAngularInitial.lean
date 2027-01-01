module

public import Gap.Geometry.PhysicalAngularBoundary
public import Gap.Geometry.CommonChargeDefectM10

/-! # Initial angular boundary estimate for the actual common weight -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint
  YauGap.Moving YauGap.Comparison YauGap.Transfer
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1000000 in
theorem actual_common_angular_initial_budget (B : Transport.Range S c C T)
    {M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H) (hUpper : ∀ᵐ x ∂round n, S.weight x ≤ M)
    (G W' : ℝ → Amb n → ℝ)
    (hInputs : ∀ᵐ t ∂logTime T, Charge (G t) ∧ Charge (W' t) ∧
      (∀ᵐ x ∂round n, G t x ≤ H*S.weight x ∧ W' t x ≤ S.weight x ∧
        (x ∉ centralBand c C s S.scale t → G t x = 0))) :
    (∫⁻ t,ENNReal.ofReal (physicalAngularBoundary hn ρ A 0 (G t) (W' t)) ∂logTime T) ≤
      ENNReal.ofReal (H*(commonBandLength c C*M*(∑ i ∈ S.indices,S.c i*(S.component i).M^2*
        ∫ x,chargeDefectDensity ρ (weightedH2Value p (S.component i).q) A x ∂round n))) := by
  let g (t : ℝ) := (centralBand c C s S.scale t).indicator S.weight
  have hw₀ (x : Amb n) : 0 ≤ S.weight x := (S.weight_bounded B.hs.le).1 x
  have hAC : round n ≪ weighted ρ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hgLp (t : ℝ) : MemLp (g t) 2 (round n) := by
    have hB := hAC ((S.weight_bounded B.hs.le).2.2)
    have hm := ((S.weight_bounded B.hs.le).2.1.mono_ac hAC).indicator
      (Transport.band_measurable S B.hs.le c C t)
    refine MemLp.of_bound hm (∑ i ∈ S.indices,S.c i*(S.component i).M^4) ?_
    filter_upwards [hB] with x hx
    by_cases hS : x ∈ centralBand c C s S.scale t
    · rw [show g t x = S.weight x from indicator_of_mem hS _,Real.norm_of_nonneg (hw₀ x)]
      exact hx
    · rw [show g t x = 0 from indicator_of_notMem hS _,norm_zero]
      exact (hw₀ x).trans hx
  have hG : ∀ᵐ t ∂logTime T, ∀ᵐ x ∂round n, |g t x| ≤ S.weight x ∧
      (x ∉ centralBand c C s S.scale t → g t x = 0) := ae_of_all _ fun t =>
    ae_of_all _ fun x => by
      by_cases hS : x ∈ centralBand c C s S.scale t
      · rw [show g t x = S.weight x from indicator_of_mem hS _,abs_of_nonneg (hw₀ x)]
        exact ⟨le_rfl,fun h => (h hS).elim⟩
      · rw [show g t x = 0 from indicator_of_notMem hS _,abs_zero]
        exact ⟨hw₀ x,fun _ => rfl⟩
  have hDef := actual_common_charge_defect_time B hM hUpper g hG
  have hPt : ∀ᵐ t ∂logTime T, ENNReal.ofReal (physicalAngularBoundary hn ρ A 0 (G t) (W' t)) ≤
      ENNReal.ofReal H * ∫⁻ x,ENNReal.ofReal (chargeDefectDensity ρ (g t) A x) ∂round n := by
    filter_upwards [hInputs] with t ht
    have hi : Integrable (chargeDefectDensity ρ (g t) A) (round n) :=
      chargeDefectDensity_integrable pair (hgLp t)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (chargeDefectDensity_nonneg hn pair _),
      ← ENNReal.ofReal_mul hH,← integral_const_mul,
      physicalAngularBoundary_eq_angularI hn p pair 0 ht.1 ht.2.1,
      actual_rotation_angle_zero hn p pair ht.1 ht.2.1]
    apply ENNReal.ofReal_le_ofReal
    refine integral_mono_ae (angularDefect_integrable hn pair p ht.1 ht.2.1) (hi.const_mul H) ?_
    filter_upwards [ht.2.2,round_support n] with x hx hR
    have hP : 0 ≤ 1-hsSq (complement A x) :=
      sub_nonneg.mpr (complement_hsSq_le_one hn hR (pair.2.2.2 x hR).2.1)
    by_cases hB : x ∈ centralBand c C s S.scale t
    · have hF : G t x*W' t x ≤ (H*S.weight x)*S.weight x :=
        mul_le_mul hx.1 hx.2.1 (ht.2.1.pos x hR) (mul_nonneg hH (hw₀ x))
      have hh := mul_le_mul_of_nonneg_right hF (mul_nonneg (sq_nonneg (ρ x)) hP)
      rwa [show G t x*W' t x*(ρ x^2*(1-hsSq (complement A x))) =
        (ρ x*G t x)*(ρ x*W' t x)*(1-hsSq (complement A x)) by ring,
        show (H*S.weight x)*S.weight x*(ρ x^2*(1-hsSq (complement A x))) =
          H*chargeDefectDensity ρ (g t) A x by
          unfold chargeDefectDensity
          rw [show g t x = S.weight x from indicator_of_mem hB _]
          ring] at hh
    · rw [hx.2.2 hB]
      simp only [chargeDefectDensity,show g t x = 0 from indicator_of_notMem hB _,
        zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_mul,le_refl]
  refine (lintegral_mono_ae hPt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hH]
  exact mul_le_mul_right hDef _

end YauGap.Geometry
