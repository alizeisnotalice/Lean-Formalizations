module

public import Gap.Endpoint.WeakVolumeGreen
public import Gap.Angular.BoundedSobolevApprox

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

/-- A physical weak volume Laplacian with an L¹ right-hand side can
be paired with a bounded test in the strong round H¹ graph. -/
theorem round_weak_green_bounded (hn : 0 < n)
    {u : Amb n → ℝ} {du : Amb n → Amb n} {Lu : Amb n → ℝ}
    (hu : VolumeHOne u du) (hLu : Integrable Lu (round n))
    (hWeak : ∀ f : Amb n → ℝ, ContDiff ℝ ∞ f →
      (∫ x, u x*lapS f x ∂round n) = ∫ x, Lu x*f x ∂round n)
    {g : Amb n → ℝ} {dg : Amb n → Amb n} (hg : VolumeHOne g dg)
    {M : ℝ} (hM : 0 ≤ M) (hgb : ∀ᵐ x ∂round n, |g x| ≤ M) :
    (∫ x, Lu x*g x ∂round n) = -(∫ x, ⟪du x,dg x⟫_ℝ ∂round n) := by
  let μ := round n
  obtain ⟨B,_,F,hF,hFb,hFp,_,hFgrad⟩ := volumeHOne_bounded_approx hg hM hgb
  have hIL : Tendsto (fun j => ∫ y, Lu y*F j y ∂μ) atTop (𝓝 (∫ y, Lu y*g y ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖Lu y‖*B)
    · exact fun j => hLu.aestronglyMeasurable.mul (hF j).continuous.aestronglyMeasurable
    · apply (hLu.norm).mul_const
    · exact fun j => Eventually.of_forall fun y => by
        rw [norm_mul,Real.norm_eq_abs (F j y)]
        exact mul_le_mul_of_nonneg_left (hFb j y) (norm_nonneg _)
    · exact hFp.mono fun y hy => hy.const_mul (Lu y)
  let D := hu.2.1.toLp du
  let G := hg.2.1.toLp dg
  let hf (j : ℕ) := memLp_roundSupport (round_support n) (contDiff_gradS (hF j)).continuous
  let P j := (hf j).toLp (gradS (F j))
  have hLP : Tendsto P atTop (𝓝 G) := tendsto_toLp_of_norm_sq_difference hf hg.2.1 hFgrad
  have hI {q : Amb n → Amb n} {hq : MemLp q 2 μ} :
      ⟪D,hq.toLp q⟫_ℝ = ∫ y, ⟪du y,q y⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.2.1.coeFn_toLp,hq.coeFn_toLp] with y hy hqy
    change ⟪hu.2.1.toLp du y,hq.toLp q y⟫_ℝ = _
    rw [hy,hqy]
  have hEq (j : ℕ) : (∫ y, Lu y*F j y ∂μ) = -⟪D,P j⟫_ℝ := by
    change (∫ y, Lu y*F j y ∂μ) = -⟪D,(hf j).toLp (gradS (F j))⟫_ℝ
    rw [hI,← hWeak _ (hF j)]
    exact volumeHOne_round_green hn hu (hF j)
  have hR := ((tendsto_const_nhds (x := D)).inner (𝕜 := ℝ) hLP).neg
  have hLimit := tendsto_nhds_unique hIL (hR.congr fun j => (hEq j).symm)
  change (∫ y, Lu y*g y ∂μ) = -⟪D,hg.2.1.toLp dg⟫_ℝ at hLimit
  rw [hI] at hLimit
  exact hLimit

end YauGap.Endpoint
