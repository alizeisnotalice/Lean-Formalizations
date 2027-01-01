module
public import Gap.Core.Mixed.Polar
public import Gap.Endpoint.ProjectionPairing

/-! # Co-closed pairings from the corrected divergence without a volume potential -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {F G : Amb n → V}
theorem integral_inner_cs (hF : Continuous F) (hG : Continuous G) :
    |∫ x, ⟪F x,G x⟫_ℝ ∂round n| ≤ Real.sqrt (∫ x, ‖F x‖^2 ∂round n) *
      Real.sqrt (∫ x, ‖G x‖^2 ∂round n) := by
  have hf := Moving.memLp_roundSupport (round_support n) hF
  have hg := Moving.memLp_roundSupport (round_support n) hG
  let v := hf.toLp F
  let w := hg.toLp G
  have he : ⟪v,w⟫_ℝ = ∫ x, ⟪F x,G x⟫_ℝ ∂round n := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with y hy hz
    change ⟪hf.toLp F y,hg.toLp G y⟫_ℝ = _
    rw [hy,hz]
  rw [← he,← lp_norm_sq_eq_of_ae v F hf.coeFn_toLp,← lp_norm_sq_eq_of_ae w G hg.coeFn_toLp,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm v w
end

theorem CoClosed.current (hn : 0 < n) (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfg : Charge ρ s f g) (hη : CoClosed η) :
    mixedStressPair (weighted ρ) A g η =
      ∫ x, ⟪Geometry.tensorCoordinates (correctedTensor ρ A s f g x),
        Geometry.tensorCoordinates (covD η x)⟫_ℝ ∂round n := by
  have he := first_projection_weak_pairing hn h hf hg (M := 1) hfg
    (m := fun _ => 1) contDiff_const hη.smooth hη.tangent
  have h0 := hη.ortho hn hf
  unfold mixedRoundPair at h0
  simp only [inv_one,one_smul,one_mul,h0,mul_zero,add_zero] at he
  rw [mixedStressPair,weighted_integral_eq_mul h]
  exact he

theorem CoClosed.pair_bound (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfg : Charge ρ s f g) (hη : CoClosed η)
    (hcurl : covMass η + formMass η = curlSq α) :
    |mixedStressPair (weighted ρ) A g η| ≤
      2 * Real.sqrt (B ρ A f g) * (Real.sqrt s * Real.sqrt (curlSq α)) := by
  let J : End n →ₗ[ℝ] TensorCoordinates n := Geometry.tensorCoordinates
  have hJ : Continuous J := LinearMap.continuous_of_finiteDimensional _
  have hc : Continuous (fun x => J (correctedTensor ρ A s f g x)) :=
    hJ.comp (((contDiff_covD (contDiff_gradS hf)).const_smul s).add
      ((h.1.mul hg).smul (contDiff_proj.sub h.2.1))).continuous
  have hd : Continuous (fun x => J (covD η x)) :=
    hJ.comp (contDiff_covD hη.smooth).continuous
  rw [hη.current hn h hf hg hfg]
  apply (integral_inner_cs hc hd).trans
  have hB := hfg.nonneg hn h hs hf hg
  have hu : (∫ x, ‖J (correctedTensor ρ A s f g x)‖^2 ∂round n) ≤
      2*s*B ρ A f g := by
    change (∫ x, hsSq (correctedTensor ρ A s f g x) ∂round n) ≤ _
    unfold B
    linarith only [corrected_square hn h hs hf hg hfg,normalDefect_nonneg hn h g]
  have hv : (∫ x, ‖J (covD η x)‖^2 ∂round n) ≤ curlSq α :=
    le_trans (le_add_of_nonneg_right (show 0 ≤ formMass η from integral_nonneg fun _ =>
      sq_nonneg _)) hcurl.le
  have hle := mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  apply hle.trans
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num)]
  have he : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  nlinarith only [mul_le_mul_of_nonneg_right he
    (show 0 ≤ Real.sqrt s * Real.sqrt (B ρ A f g) * Real.sqrt (curlSq α) by positivity)]

end YauGap.Mixed
