module

public import Gap.Angular.WeakOuterHOne

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

theorem roundLp_sq_error_of_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℕ → Lp E 2 (round n)} {G : Lp E 2 (round n)}
    {f : ℕ → Amb n → E} {g : Amb n → E}
    (hF : Tendsto F atTop (𝓝 G)) (hf : ∀ j, F j =ᵐ[round n] f j) (hg : G =ᵐ[round n] g) :
    Tendsto (fun j ↦ ∫ x, ‖f j x-g x‖^2 ∂round n) atTop (𝓝 0) := by
  have he (j : ℕ) : F j-G =ᵐ[round n] fun x ↦ f j x-g x := by
    filter_upwards [Lp.coeFn_sub (F j) G,hf j,hg] with x hx hx₁ hx₂
    simp only [hx,Pi.sub_apply,hx₁,hx₂]
  have hEq (j : ℕ) : ‖F j-G‖^2 = ∫ x, ‖f j x-g x‖^2 ∂round n :=
    lp_norm_sq_eq_of_ae _ _ (he j)
  simpa only [hEq,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
    ((hF.sub (tendsto_const_nhds (x := G))).norm.pow 2)

/-- Bounded almost everywhere convergence of a scalar multiplier and
strong L² convergence of its vector factor imply strong L² convergence
of the product. -/
theorem strongLTwo_smul_convergence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℕ → Amb n → ℝ} {g : Amb n → ℝ}
    (hf : ∀ j, AEStronglyMeasurable (f j) (round n)) (hg : AEStronglyMeasurable g (round n))
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ j, ∀ᵐ x ∂round n, |f j x| ≤ M)
    (hgB : ∀ᵐ x ∂round n, |g x| ≤ M)
    (hfg : ∀ᵐ x ∂round n, Tendsto (fun j ↦ f j x) atTop (𝓝 (g x)))
    {u : ℕ → Amb n → E} {v : Amb n → E}
    (hu : ∀ j, MemLp (u j) 2 (round n)) (hv : MemLp v 2 (round n))
    (huv : Tendsto (fun j ↦ ∫ x, ‖u j x-v x‖^2 ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, ‖f j x • u j x-g x • v x‖^2 ∂round n) atTop (𝓝 0) := by
  let μ := round n
  let A j x := f j x • ContinuousLinearMap.id ℝ E
  let B x := g x • ContinuousLinearMap.id ℝ E
  have hA (j : ℕ) : AEStronglyMeasurable (A j) μ := (hf j).smul aestronglyMeasurable_const
  have hB₀ : AEStronglyMeasurable B μ := hg.smul aestronglyMeasurable_const
  have hb (j : ℕ) : ∀ᵐ x ∂μ, ‖A j x‖ ≤ M := (hB j).mono fun x hx ↦ by
    simp only [A,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans
      (by simpa only [mul_one])
  have hb₀ : ∀ᵐ x ∂μ, ‖B x‖ ≤ M := hgB.mono fun x hx ↦ by
    simp only [B,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans
      (by simpa only [mul_one])
  have hAB : ∀ᵐ x ∂μ, Tendsto (fun j ↦ A j x) atTop (𝓝 (B x)) :=
    hfg.mono fun x hx ↦ hx.smul tendsto_const_nhds
  let U j := (hu j).toLp (u j)
  let V := hv.toLp v
  have hUv : Tendsto U atTop (𝓝 V) := tendsto_toLp_of_norm_sq_difference hu hv huv
  let F j := lpFiber (A j) (hA j) M (hb j) (U j)
  let G := lpFiber B hB₀ M hb₀ V
  have hFj (j : ℕ) : F j =ᵐ[μ] fun x ↦ f j x • u j x := by
    filter_upwards [lpFiber_ae (A j) (hA j) M (hb j) (U j),(hu j).coeFn_toLp] with x hx hy
    change F j x = f j x • u j x
    rw [show F j x = A j x (U j x) from hx,show U j x = u j x from hy]
    rfl
  have hGj : G =ᵐ[μ] fun x ↦ g x • v x := by
    filter_upwards [lpFiber_ae B hB₀ M hb₀ V, hv.coeFn_toLp] with x hx hy
    change G x = g x • v x
    rw [show G x = B x (V x) from hx,show V x = v x from hy]
    rfl
  exact roundLp_sq_error_of_limit (tendsto_lpFiber A B hA hB₀ hM hb hb₀ hAB U V hUv) hFj hGj

end YauGap.Geometry
