module

public import Gap.Angular.CommonProfileW16

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery YauGap.Comparison

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}

theorem common_W16_profile_root_eq_inner (Q : CommonPhysicalSources hn p h s ι)
    {c C a b T : ℝ} (B : Transport.Range Q c C T)
    (ha : 0 < a) (hab : a ≤ b) (hca : c ≤ a/4) (hbC : 96*b ≤ C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hSupp : ∀ z ∉ Icc a b, f z = 0)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    commonW16RootCost Q c C f t = commonW16RootCost Q (a/4) (96*b) f t := by
  let U := centralBand c C s Q.scale t
  let V := centralBand (a/4) (96*b) s Q.scale t
  let R := commonCutoffRootCost Q (commonProfileDerivative Q f t)
  have hV : V ⊆ U := fun x hx ↦ ⟨(mul_le_mul_of_nonneg_right hca B.hs.le).trans hx.1,
    hx.2.trans (mul_le_mul_of_nonneg_right hbC B.hs.le)⟩
  have hUm : MeasurableSet U := Transport.band_measurable Q B.hs.le c C t
  have hVm : MeasurableSet V := Transport.band_measurable Q B.hs.le (a/4) (96*b) t
  have hOrd : a/4 ≤ 96*b := by linarith only [ha,hab]
  have hCeil : (a/4)*s ≤ scaleCeiling s t/(2^52 : ℝ) :=
    (mul_le_mul_of_nonneg_right (hOrd.trans hbC) B.hs.le).trans
      (common_central_ceiling B.hs ht.1 (B.hc.trans_le B.hcc).le (B.time ht).2)
  change ∫ x in U,R x ∂weighted ρ = ∫ x in V,R x ∂weighted ρ
  rw [← integral_indicator hUm,← integral_indicator hVm]
  apply integral_congr_ae
  filter_upwards [h.2.2.1.2.1] with x hx
  by_cases hs : x ∈ V
  · rw [Set.indicator_of_mem hs,Set.indicator_of_mem (hV hs)]
  · have he := (actual_common_primitive_cutoff_support Q B.hs ht.1 (B.time ht).1 ha hab hCeil hf hSupp hx hs).2
    have hz : R x = 0 := by
      change Q.weight x * ⟪A x (commonProfileDerivative Q f t x),commonProfileDerivative Q f t x⟫_ℝ = 0
      dsimp only [commonProfileDerivative]
      rw [he,zero_div,zero_smul,map_zero,inner_zero_left,mul_zero]
    rw [Set.indicator_of_notMem hs]
    exact Set.indicator_apply_eq_zero.mpr (fun _ ↦ hz)

/-- The root cost in W16 is controlled by the W19 profile energy on the
same physical weighted law, including when W16 uses a larger test band. -/
theorem common_W16_profile_root_budget (Q : CommonPhysicalSources hn p h s ι)
    {c C a b T L₀ D : ℝ} (B : Transport.Range Q c C T)
    (ha : 0 < a) (hab : a ≤ b) (hca : c ≤ a/4) (hbC : 96*b ≤ C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hRange : ∀ z, f z ∈ Icc (0:ℝ) 1)
    (hSupp : ∀ z ∉ Icc a b, f z = 0) (hL₀ : 0 ≤ L₀) (hDeriv : ∀ z,(deriv f z)^2 ≤ L₀*f z)
    (hD : 0 ≤ D) (hDf : ∀ z, |deriv f z| ≤ D)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] Q.weight)
    {E : ℝ} (hE : 0 ≤ E) :
    let ν := volume.restrict (Iic (Real.log T))
    let U r x := commonProfileMask Q f (Real.exp r) x*
      movingPrimitiveEnergy A Q.scale (Real.exp r) x/Q.scale (Real.exp r) x
    (∫⁻ r,∫⁻ x,ENNReal.ofReal (U r x) ∂Q.law ∂ν) ≤ ENNReal.ofReal E →
    Integrable (commonW16RootCost Q c C f) (logTime T) ∧
    s*(∫ t,commonW16RootCost Q c C f t ∂logTime T) ≤ L₀*(96*b)*E := by
  intro ν U hU
  have hB : Transport.Range Q (a/4) (96*b) T :=
    ⟨B.hs,by positivity,by linarith only [ha,hab],B.hT,B.hU,
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbC (Real.exp_nonneg _)) (by positivity : 0 ≤ (2:ℝ)^52))
        (by positivity : 0 ≤ T^48)).trans B.small⟩
  obtain ⟨hi,hb⟩ := common_w16_profile_cost Q ha hab hB hf hfC hRange hSupp hL₀ hDeriv hD hDf hW hWL hE hU
  have he : commonW16RootCost Q (a/4) (96*b) f =ᵐ[logTime T] commonW16RootCost Q c C f :=
    (Comparison.ae_time T).mono fun t ht ↦ (common_W16_profile_root_eq_inner Q B ha hab hca hbC hf hSupp ht).symm
  exact ⟨hi.congr he,(le_of_eq (congrArg (s*·) (integral_congr_ae he).symm)).trans hb⟩

end YauGap.Geometry
