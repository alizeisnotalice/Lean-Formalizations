module

public import Gap.Angular.RankThreeMultiplierLength
public import Gap.Selection.RankThreeTangentDual

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Selection YauGap.Moving YauGap.Recovery

variable {n : ℕ}

/-- The true covariant gradient and value costs are bounded by the squared
actual rotation jet norm. -/
theorem rankThree_covariant_energy_le_jet (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (F : SmoothRankThreeFields n) (hF : TangentRankThree F.val) :
    (∫ x,t⁻¹*‖F.val x‖^2+rankThreeGradientSq F.val x ∂round n) ≤ ‖rankThreeSobolevJet n t F‖^2 := by
  change (∫ x,t⁻¹*‖F.val x‖^2+rankThreeGradientSq F.val x ∂round n) ≤ ‖rankThreeScaledFullJetLp t F‖^2
  rw [hilbert_Lp_normSq]
  apply integral_mono_ae
  · exact (isotropic_round_stress hn).integrable
      ((((smoothRankThree F).continuous.norm.pow 2).const_mul _).add
        (rankThreeGradientSq_continuous (smoothRankThree F)))
  · exact (Lp.memLp (rankThreeScaledFullJetLp t F)).integrable_norm_pow (by norm_num)
  filter_upwards [round_support n,rankThreeScaledFullJetLp_ae t F] with x hx hFx
  rw [hFx,add_comm]
  simpa only [rankThreeScaledFullJet,one_pow,one_mul] using
    (rankThreeScaledCutJet_covariant hn (smoothRankThree F) hF ht ht₁ (fun _ ↦ 1) hx).1

/-- Smooth multiplication by a bounded cutoff with controlled scaled
gradient costs at most a dimension-free factor on the local wedge test. -/
theorem rankThree_band_wedge_jet_bound (hn : 0 < n) {t G : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hG : 0 ≤ G) {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1)
    (hχ₁ : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS χ x‖ ≤ G)
    (F : SmoothRankThreeFields n) (hF : TangentRankThree F.val) :
    (∫ x,(t⁻¹*(χ x)^2+2*‖gradS χ x‖^2)*‖F.val x‖^2+
      2*(χ x)^2*rankThreeGradientSq F.val x ∂round n) ≤
      (2+2*t*G^2)*‖rankThreeSobolevJet n t F‖^2 := by
  let μ := round n
  let E x := t⁻¹*‖F.val x‖^2+rankThreeGradientSq F.val x
  have hVol := isotropic_round_stress hn
  have hDF := rankThreeGradientSq_continuous (smoothRankThree F)
  have hFs := (smoothRankThree F).continuous.norm.pow 2
  have hχs := hχ.continuous.pow 2
  have hχG := (contDiff_gradS hχ).continuous.norm.pow 2
  have hEI : Integrable E μ := hVol.integrable ((hFs.const_mul _).add hDF)
  have hJ := hVol.integrable (((((hχs.const_mul t⁻¹).add (hχG.const_mul 2))).mul hFs).add
    ((hχs.const_mul 2).mul hDF))
  calc
    _ ≤ ∫ x,(2+2*t*G^2)*E x ∂μ := by
      apply integral_mono_ae hJ (hEI.const_mul _)
      filter_upwards [round_support n] with x hx
      have hχx : (χ x)^2 ≤ 1 := by
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hχ₀ x hx) 2
      have hGx := pow_le_pow_left₀ (norm_nonneg _) (hχ₁ x hx) 2
      have hg : 0 ≤ rankThreeGradientSq F.val x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχx (inv_nonneg.mpr ht.le))
        (sq_nonneg ‖F.val x‖)
      have h₂ := mul_le_mul_of_nonneg_right hGx (sq_nonneg ‖F.val x‖)
      have h₃ := mul_le_mul_of_nonneg_right hχx hg
      have h₄ := mul_nonneg (mul_nonneg ht.le (sq_nonneg G)) hg
      have h₅ := mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg ‖F.val x‖)
      have he : (2+2*t*G^2)*E x =
          2*(t⁻¹*‖F.val x‖^2)+2*(G^2*‖F.val x‖^2)+
            2*rankThreeGradientSq F.val x+2*(t*G^2*rankThreeGradientSq F.val x) := by
        dsimp [E]
        field_simp [ht.ne']
        ring
      rw [he]
      change (t⁻¹*(χ x)^2+2*‖gradS χ x‖^2)*‖F.val x‖^2+2*(χ x)^2*rankThreeGradientSq F.val x ≤ _
      nlinarith only [h₁,h₂,h₃,h₄,h₅]
    _ = (2+2*t*G^2)*(∫ x,E x ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (rankThree_covariant_energy_le_jet hn ht ht₁ F hF) (by positivity)

end YauGap.Geometry
