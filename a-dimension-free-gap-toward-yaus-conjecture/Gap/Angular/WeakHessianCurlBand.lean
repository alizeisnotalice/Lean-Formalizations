module

public import Gap.Angular.PhysicalCurlGraph
public import Gap.Geometry.TensorGradientTrace
public import Gap.Angular.LocalHessianCurlCost

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

/-- The actual weak Hessian curl is a curvature term controlled by its
first-order jet on the physical sphere. -/
theorem round_weak_hessian_curl_norm_le (hn : 2 ≤ n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (d : Amb n) :
    ‖(-(n:ℝ)⁻¹) • wedgeRankThree d (proj x)‖ ≤ 2*‖d‖ := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hnR : (0:ℝ) < n := by exact_mod_cast hn₀
  have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt (hsSq (proj x)) ≤ n := by
    apply (Real.sqrt_le_iff).2
    rw [hsSq_proj_eq hn₀ hx]
    refine ⟨hnR.le,?_⟩
    nlinarith only [hn₂,mul_nonneg (sub_nonneg.mpr hn₂) (show 0 ≤ (n:ℝ)+1 by positivity)]
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (inv_nonneg.mpr hnR.le),← div_eq_inv_mul,
    div_le_iff₀ hnR]
  exact (wedgeRankThree_norm_le d (proj x)).trans (mul_le_mul_of_nonneg_left hs (by positivity))

/-- The localized true (W14) curvature term for a graph-domain Hessian. -/
theorem round_weak_hessian_curl_local_cost (hn : 2 ≤ n) (y : RoundDomain n)
    {Y : Amb n → RankThree n} (hY : Continuous Y) (S : Set (Amb n))
    {ξ : Amb n → ℝ} (hξ : AEStronglyMeasurable ξ ((round n).restrict S)) {B : ℝ}
    (hB : 0 ≤ B) (hξB : ∀ᵐ x ∂(round n).restrict S, |ξ x| ≤ B) :
    let μ := (round n).restrict S
    let C x := (-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x)
    |∫ x, ξ x*⟪C x,Y x⟫_ℝ ∂μ| ≤
      (2*B)*Real.sqrt (∫ x,‖roundH2Gradient y x‖^2 ∂μ)*Real.sqrt (∫ x,‖Y x‖^2 ∂μ) := by
  let μ := (round n).restrict S
  let T x := (-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x)
  let N x := ‖roundH2Gradient y x‖
  let M x := ‖Y x‖
  have hμ := ae_restrict_of_ae (s := S) (round_support n)
  have hT : MemLp T 2 μ := ((memLp_congr_ae (roundHessianCurlLp_ae y)).mp
    (Lp.memLp (roundHessianCurlLp y))).mono_measure Measure.restrict_le_self
  have hYlp : MemLp Y 2 μ := memLp_roundSupport hμ hY
  have hI : Integrable (fun x ↦ ξ x*⟪T x,Y x⟫_ℝ) μ := by
    let T' := hT.toLp T
    let Y' := hYlp.toLp Y
    have hPair : Integrable (fun x ↦ ⟪T x,Y x⟫_ℝ) μ := by
      refine (L2.integrable_inner (𝕜 := ℝ) T' Y').congr ?_
      filter_upwards [hT.coeFn_toLp,hYlp.coeFn_toLp] with x hx hy
      change ⟪T' x,Y' x⟫_ℝ = ⟪T x,Y x⟫_ℝ
      rw [show T' x = T x from hx,show Y' x = Y x from hy]
    exact hPair.bdd_mul hξ (hξB.mono fun _ hx ↦ by simpa only [Real.norm_eq_abs])
  have hN : MemLp N 2 μ := ((Lp.memLp (roundH2Gradient y)).mono_measure Measure.restrict_le_self).norm
  have hM : MemLp M 2 μ := hYlp.norm
  have hF : Integrable (fun x ↦ (2*B)*(N x*M x)) μ := ((hN.integrable_mul hM).const_mul _)
  have hCmp : (∫ x, |ξ x*⟪T x,Y x⟫_ℝ| ∂μ) ≤ ∫ x,(2*B)*(N x*M x) ∂μ := by
    apply integral_mono_ae hI.abs hF
    filter_upwards [hμ,hξB] with x hx hxb
    rw [abs_mul]
    calc
      _ ≤ B*(‖T x‖*‖Y x‖) := mul_le_mul hxb (abs_real_inner_le_norm _ _) (abs_nonneg _) hB
      _ ≤ B*((2*N x)*M x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (round_weak_hessian_curl_norm_le hn hx _) (norm_nonneg _)) hB
      _ = _ := by ring
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hN hM
  simp only [N,M,abs_of_nonneg (norm_nonneg _)] at hCS
  refine abs_integral_le_integral_abs.trans (hCmp.trans ?_)
  rw [integral_const_mul]
  simpa only [N,M,← mul_assoc] using
    (mul_le_mul_of_nonneg_left hCS ((by positivity) : (0 : ℝ) ≤ 2*B))

end YauGap.Geometry
