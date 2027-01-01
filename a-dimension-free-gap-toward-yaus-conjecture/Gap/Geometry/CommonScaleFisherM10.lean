module

public import Gap.Geometry.CommonScaleVolumeJet
public import Gap.Geometry.CommonFisherBaseBudget

/-! # The Fisher estimate in (M10) from the actual common scale gradient -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

theorem common_scale_factor_zero (B : Transport.Range S c C T) {t : ℝ}
    (ht : t ∈ Ioc 0 T) {f : ℝ → ℝ} (hSupp : ∀ r ∉ Icc c C, f r = 0) {x : Amb n}
    (hx : x ∉ centralBand c C s S.scale t) :
    commonScaleFactor S f t x = 0 ∧ commonScaleFactorGrad S f t x = 0 := by
  let V := S.scale t x/s
  have hV : V ∉ Icc c C := fun h => hx ⟨(le_div_iff₀ B.hs).mp h.1,(div_le_iff₀ B.hs).mp h.2⟩
  have h0 : f V = 0 := hSupp V hV
  have ho : ∀ᶠ r in 𝓝 V, r ∉ Icc c C := isClosed_Icc.isOpen_compl.mem_nhds hV
  have he : f =ᶠ[𝓝 V] fun _ => (0 : ℝ) := ho.mono fun r hr => hSupp r hr
  have hd : deriv f V = 0 := he.deriv_eq.trans (deriv_const _ _)
  have htU : t ∈ Ioc 0 S.U := ⟨ht.1,by linarith only [ht.1,(B.time ht).1]⟩
  refine ⟨h0,?_⟩
  change (if t ∈ Ioc 0 S.U then deriv f V • (s⁻¹ • gradS (S.scale t) x) else 0) = 0
  rw [ite_eq_left htU,hd,zero_smul]

def commonScaleGradientEnergy (S : CommonPhysicalSources hn p pair s ι) (t : ℝ) (x : Amb n) :=
  commonCutoffRootCost S (fun x => s⁻¹ • gradS (S.scale t) x) x

set_option maxHeartbeats 1100000 in
theorem actual_common_scale_root_cost (B : Transport.Range S c C T)
    {f : ℝ → ℝ} (hSupp : ∀ r ∉ Icc c C, f r = 0)
    {D : ℝ} (hDeriv : ∀ r, |deriv f r| ≤ D) :
    (∫⁻ t,∫⁻ x, ENNReal.ofReal (commonCutoffRootCost S (commonScaleFactorGrad S f t) x)
        ∂weighted ρ ∂logTime T) ≤
      ENNReal.ofReal (D^2)*(∫⁻ t,∫⁻ x in centralBand c C s S.scale t,
          ENNReal.ofReal (commonScaleGradientEnergy S t x) ∂weighted ρ ∂logTime T) := by
  let τ := weighted ρ
  let ν := logTime T
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [Comparison.ae_time T] with t ht
  let U := centralBand c C s S.scale t
  have hU : MeasurableSet U := Transport.band_measurable S B.hs.le c C t
  have htU : t ∈ Ioc 0 S.U := ⟨ht.1,by linarith only [ht.1,(B.time ht).1]⟩
  rw [← lintegral_indicator hU,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [pair.2.2.1.2.1] with x hx
  by_cases hxU : x ∈ U
  · rw [Set.indicator_of_mem hxU,← ENNReal.ofReal_mul (sq_nonneg D)]
    apply ENNReal.ofReal_le_ofReal
    have hE : 0 ≤ commonScaleGradientEnergy S t x :=
      mul_nonneg ((S.weight_bounded B.hs.le).1 x) ((pair.2.2.2 x hx).2.1.2.2.1 _)
    have he : deriv f (S.scale t x/s)^2 ≤ D^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hDeriv _) 2
    have hEq : commonCutoffRootCost S (commonScaleFactorGrad S f t) x =
        deriv f (S.scale t x/s)^2*commonScaleGradientEnergy S t x := by
      unfold commonScaleGradientEnergy commonCutoffRootCost commonScaleFactorGrad
      rw [ite_eq_left htU,map_smul,real_inner_smul_left,real_inner_smul_right]
      ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right he hE
  · rw [Set.indicator_of_notMem hxU]
    unfold commonCutoffRootCost
    rw [(common_scale_factor_zero B ht hSupp hxU).2]
    simp

set_option maxHeartbeats 1200000 in
theorem actual_common_scale_fisher_time (B : Transport.Range S c C T)
    {f : ℝ → ℝ} (hF : ∀ r, |f r| ≤ 1) (hSupp : ∀ r ∉ Icc c C, f r = 0)
    {D : ℝ} (hDeriv : ∀ r, |deriv f r| ≤ D) :
    (∫⁻ t,∫⁻ x, ENNReal.ofReal
        (commonCutoffFisher S (commonScaleFactor S f t) (commonScaleFactorGrad S f t) x)
        ∂weighted ρ ∂logTime T) ≤
      2*ENNReal.ofReal (commonBandLength c C)*
        ENNReal.ofReal (∑ i ∈ S.indices, S.c i*∫ x,componentFisherBase (S.component i) x ∂weighted ρ) +
      8*ENNReal.ofReal (D^2)*
        (∫⁻ t,∫⁻ x in centralBand c C s S.scale t,
          ENNReal.ofReal (commonScaleGradientEnergy S t x) ∂weighted ρ ∂logTime T) := by
  let τ := weighted ρ
  let ν := logTime T
  have hSup : ∀ᵐ t ∂ν, ∀ᵐ x ∂τ,
      x ∉ centralBand c C s S.scale t → commonScaleFactor S f t x = 0 ∧ commonScaleFactorGrad S f t x = 0 :=
    (Comparison.ae_time T).mono fun t ht => ae_of_all _ fun _ hx => common_scale_factor_zero B ht hSupp hx
  have hBound := common_square_cutoff_fisher_time B (commonScaleFactor S f) (commonScaleFactorGrad S f)
    (ae_of_all _ fun t => ae_of_all _ fun x => hF _) hSup
  obtain ⟨hBaseI,hBase⟩ := common_fisher_base_budget S B.hs
  have hBase₀ : 0 ≤ᵐ[τ] commonFisherBase S := pair.2.2.1.2.1.mono fun x hx =>
    add_nonneg ((S.weight_bounded B.hs.le).1 x) (div_nonneg ((pair.2.2.2 x hx).2.1.2.2.1 _)
      ((S.weight_bounded B.hs.le).1 x))
  rw [← ofReal_integral_eq_lintegral_ofReal hBaseI hBase₀] at hBound
  refine hBound.trans (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal hBase) _) ?_)
  rw [mul_assoc]
  exact mul_le_mul_right (actual_common_scale_root_cost B hSupp hDeriv) _

end YauGap.Geometry
