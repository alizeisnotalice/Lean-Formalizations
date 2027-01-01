module

public import Gap.Geometry.LocalScalarChargeCost
public import Gap.Core.RankOne.CovMeasure
public import Gap.Recovery.PositiveTraceVector

/-! # Localized gradient-source cost from the intrinsic Fisher integral -/

@[expose] public noncomputable section

open Filter MeasureTheory InnerProductSpace YauGap.Recovery YauGap.Moving YauGap.Heat
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Geometry

variable {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}

theorem common_restricted_vector_trace (hn : 0 < n)
    {μ : Measure (Amb n)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (hTan : RankOne.Tangent Y)
    {D s t h : ℝ} (hD : 0 ≤ D) (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hDensity : ∀ l > 0, l ≤ t → ∀ y, ‖y‖ = Real.sqrt n →
      (∫ x, kernel n l x y ∂μ) ≤ D*(s/t)*(t/l)^(51/100 : ℝ)) :
    (∫ x, ‖Y x‖^2 ∂μ) ≤ localTraceConstant*D*s*h^(49/100 : ℝ)*(RankOne.hOne (h*t) Y)^2 := by
  have hMetric (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (v : Amb n) :
      ⟪Y x,fderiv ℝ Y x (proj x v)⟫_ℝ = ⟪Y x,covD Y x v⟫_ℝ := by
    change _ = ⟪Y x,proj x (fderiv ℝ Y x (proj x v))⟫_ℝ
    rw [← proj_inner_swap x,proj_eq_self_of_tangent (hTan x hx)]
  have hL := (contDiff_covD hY).continuous
  have hT := common_restricted_trace hn hμ hY (covD Y) hL hMetric hD hs ht hh hh₁ hDensity
  have hi₁ : Integrable (fun x => (h*t)⁻¹*‖Y x‖^2) (round n) :=
    (round_integrable_of_continuous (hY.continuous.norm.pow 2)).const_mul _
  have hi₂ : Integrable (fun x => hsSq (covD Y x)) (round n) :=
    round_integrable_of_continuous (RankOne.cont_hsSq hY)
  have hR : 0 ≤ (∫ x,hsSq (covD Y x) ∂round n)+(h*t)⁻¹*(∫ x,‖Y x‖^2 ∂round n) :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg (inv_nonneg.mpr (mul_nonneg hh.le ht.le)) (integral_nonneg fun _ => sq_nonneg _))
  have hM : 0 ≤ localTraceConstant*D*s*h^(49/100 : ℝ) := by
    positivity [localTraceConstant_nonneg]
  rw [RankOne.hOne,Real.sq_sqrt hR,← integral_const_mul]
  rw [add_comm (∫ x,hsSq (covD Y x) ∂round n),← integral_add hi₁ hi₂]
  refine hT.trans (mul_le_mul_of_nonneg_left ?_ hM)
  exact integral_mono (hi₁.add (round_integrable_of_continuous (hL.norm.pow 2))) (hi₁.add hi₂)
    (fun x => add_le_add_right (round_opNorm_sq_le_hsSq (covD Y x)) _)

end YauGap.Geometry
