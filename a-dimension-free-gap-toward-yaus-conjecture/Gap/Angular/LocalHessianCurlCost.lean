module

public import Gap.Angular.LocalCurlHeatPair
public import Gap.Recovery.HessianCurl

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery

variable {n : ℕ}

theorem round_hessian_curl_local_cost (hn : 0 < n)
    {y : Amb n → ℝ} (hy : ContDiff ℝ ∞ y)
    {Y : Amb n → RankThree n} (hY : Continuous Y) (S : Set (Amb n))
    {ξ : Amb n → ℝ} (hξ : AEStronglyMeasurable ξ ((round n).restrict S)) {B : ℝ}
    (hB : 0 ≤ B) (hξB : ∀ᵐ x ∂(round n).restrict S, |ξ x| ≤ B) :
    let μ := (round n).restrict S
    |∫ x, ξ x*⟪roundCurlRankThree (hessS y) x,Y x⟫_ℝ ∂μ| ≤
      (3*B)*Real.sqrt (∫ x,‖gradS y x‖^2 ∂μ)*Real.sqrt (∫ x,‖Y x‖^2 ∂μ) := by
  let μ := (round n).restrict S
  let T := roundCurlRankThree (hessS y)
  let N x := ‖gradS y x‖
  let M x := ‖Y x‖
  have hμ := ae_restrict_of_ae (s := S) (round_support n)
  have hT : Continuous T := (roundCurlRankThree_contDiff (contDiff_covD (contDiff_gradS hy))).continuous
  have hI : Integrable (fun x ↦ ξ x*⟪T x,Y x⟫_ℝ) μ := by
    have hC : Integrable (fun x ↦ ⟪T x,Y x⟫_ℝ) μ :=
      Integrable.mono_measure ((isotropic_round_stress hn).integrable (hT.inner hY)) Measure.restrict_le_self
    exact hC.bdd_mul hξ (hξB.mono fun _ hx ↦ by simpa only [Real.norm_eq_abs])
  have hN : MemLp N 2 μ := memLp_roundSupport hμ (contDiff_gradS hy).continuous.norm
  have hM : MemLp M 2 μ := memLp_roundSupport hμ hY.norm
  have hNorm : ∀ᵐ x ∂μ, ‖T x‖ ≤ 3*N x := hμ.mono fun x hx ↦ by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
    unfold T
    rw [roundCurlRankThree_normSq]
    have hh := round_hessS_halfCurlSq_le hn hy hx
    nlinarith only [hh,sq_nonneg ‖gradS y x‖]
  have hF : Integrable (fun x ↦ (3*B)*(N x*M x)) μ := ((hN.integrable_mul hM).const_mul _)
  have hCmp : (∫ x, |ξ x*⟪T x,Y x⟫_ℝ| ∂μ) ≤ ∫ x,(3*B)*(N x*M x) ∂μ := by
    apply integral_mono_ae hI.abs hF
    filter_upwards [hNorm,hξB] with x hx hxb
    rw [abs_mul]
    calc
      _ ≤ B*(‖T x‖*‖Y x‖) :=
        mul_le_mul hxb (abs_real_inner_le_norm _ _) (abs_nonneg _) hB
      _ ≤ B*((3*N x)*M x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) hB
      _ = _ := by ring
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hN hM
  simp only [N,M,abs_of_nonneg (norm_nonneg _)] at hCS
  refine abs_integral_le_integral_abs.trans (hCmp.trans ?_)
  rw [integral_const_mul]
  simpa only [N,M,← mul_assoc] using
    (mul_le_mul_of_nonneg_left hCS ((by positivity) : (0 : ℝ) ≤ 3*B))

end YauGap.Geometry
