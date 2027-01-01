module

public import Gap.Endpoint.WeakActivationEnergy
public import Gap.Angular.WeakSobolevProduct

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal

/-- The normal defect is controlled under multiplication by a bounded
weak factor, without charging any derivative of the multiplier. -/
theorem normal_defect_product_le {n : ℕ} (hn : 0 < n)
    {ρ e m : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {B : ℝ} (he : MemLp (ρ*e) 2 (round n))
    (hm : AEStronglyMeasurable m (round n)) (hmB : ∀ᵐ x ∂round n, |m x| ≤ B) :
    normalDefect ρ A (m*e) ≤ B^2*normalDefect ρ A e := by
  let μ := round n
  let D x := 1-hsSq (complement A x)
  have hD : Continuous D :=
    continuous_const.sub (((tensorCoordinatesCLM n).continuous.comp
      (continuous_proj.sub h.2.1.continuous)).norm.pow 2)
  have hDb : ∀ᵐ x ∂μ, D x ∈ Icc 0 1 :=
    (round_support n).mono fun x hx => ⟨sub_nonneg.mpr
      (complement_hsSq_le_one hn hx (h.2.2.2 x hx).2.1),sub_le_self _ (sq_nonneg _)⟩
  have hDNorm : ∀ᵐ x ∂μ, ‖D x‖ ≤ 1 := hDb.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  have hI : Integrable (fun x => (ρ x*e x)^2*D x) μ :=
    he.integrable_sq.mul_bdd hD.aestronglyMeasurable hDNorm
  have hMe : MemLp (fun x => m x*(ρ x*e x)) 2 μ :=
    memLp_round_bdd_smul hm he hmB
  have hMI : Integrable (fun x => (ρ x*(m*e) x)^2*D x) μ :=
    (hMe.integrable_sq.mul_bdd hD.aestronglyMeasurable hDNorm).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  unfold normalDefect
  rw [← integral_const_mul]
  apply integral_mono_ae hMI (hI.const_mul _)
  filter_upwards [hDb,hmB] with x hx hy
  have hm₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hm₂
  have hl := mul_le_mul_of_nonneg_right hm₂ (mul_nonneg (sq_nonneg (ρ x*e x)) hx.1)
  refine le_trans ?_ hl
  apply le_of_eq
  change (ρ x*(m x*e x))^2*D x = (m x)^2*((ρ x*e x)^2*D x)
  ring

/-- The actual graph normal-defect norm is the original scalar
geometric defect once the charge equation is used. -/
theorem weak_graph_normalDefect_eq {n : ℕ} (hn : 0 < n)
    {ρ e : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (s : ℝ) (y : RoundDomain n)
    (he : ∀ᵐ x ∂round n, s*roundH2D n y x = ρ x*e x) :
    ‖roundGraphNormalDefect A h.2.1.continuous s y‖^2 = normalDefect ρ A e := by
  rw [lp_norm_sq_eq_of_ae _ _ (roundGraphNormalDefect_ae h.2.1.continuous s y),normalDefect]
  apply integral_congr_ae
  filter_upwards [he,round_support n] with x hx hxS
  have h₀ : 0 ≤ 1-hsSq (complement A x) :=
    sub_nonneg.mpr (complement_hsSq_le_one hn hxS (h.2.2.2 x hxS).2.1)
  change ‖(s*roundH2D n y x)*Real.sqrt (1-hsSq (complement A x))‖^2 = _
  rw [hx,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt h₀]

end YauGap.Endpoint
