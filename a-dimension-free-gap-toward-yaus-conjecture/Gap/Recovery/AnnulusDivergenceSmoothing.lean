module

public import Gap.Recovery.AnnulusResidualHeat
public import Gap.Recovery.VectorHeatAdjoint

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval

variable {n : ℕ}

theorem round_heat_divergence_sq_le (hn : 0 < n) {t l D : ℝ} (ht : 0 < t) (hl : 0 < l)
    (hD : 0 ≤ D) {R : Amb n → Amb n} (hR : ContDiff ℝ ∞ R)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪R x,x⟫_ℝ = 0)
    (hDual : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n R Y)^2 ≤ D*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n)) :
    (∫ x, (heatApply (Heat.kernel n) t (divS R) x)^2 ∂round n) ≤
      D*(l⁻¹*(2*t)⁻¹+(t^2)⁻¹) := by
  let v := heatApply (Heat.kernel n) t (divS R)
  let u := heatApply (Heat.kernel n) t v
  let Y := gradS u
  let X := ∫ x, v x^2 ∂round n
  have hv : ContDiff ℝ ∞ v := (heat_solves hn (contDiff_divS hR)).2.1 t ht
  have hu : ContDiff ℝ ∞ u := (heat_solves hn hv).2.1 t ht
  have hY : ContDiff ℝ ∞ Y := contDiff_gradS hu
  have hYT (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ⟪Y x,x⟫_ℝ = 0 :=
    proj_tangent hn hx _
  have hPair : roundVectorPair n R Y = -X := by
    rw [roundVectorPair_comm,roundVectorPair,round_grad_div_green hn hu hR hTan]
    congr 1
    have he : (∫ x, u x*divS R x ∂round n) = (∫ x, v x*v x ∂round n) :=
      round_scalar_heat_pair hn ht hv.continuous (contDiff_divS hR).continuous
    change (∫ x, u x * divS R x ∂round n) = _
    simp only [← pow_two] at he
    exact he
  have hG := round_heat_gradL2_smoothing hn ht hv
  have hL := round_laplacian_heat_sq_le hn ht hv
  have hB := round_bochner hn hu
  have hG₀ : 0 ≤ ∫ x, ‖Y x‖^2 ∂round n := integral_nonneg fun _ => sq_nonneg _
  have hH : (∫ x, hsSq (covD Y x) ∂round n) ≤ (t^2)⁻¹*X := by
    change (∫ x, hsSq (hessS u x) ∂round n) ≤ _
    linarith only [hB,hL,hG₀]
  have hInt : (∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n) =
      l⁻¹*(∫ x, ‖Y x‖^2 ∂round n)+(∫ x,hsSq (covD Y x) ∂round n) := by
    have h₁ := round_integrable_of_continuous (hY.continuous.norm.pow 2)
    have h₂ := round_integrable_of_continuous
      (continuous_hsSq.comp (contDiff_covD hY).continuous)
    have he := integral_add (h₁.const_mul l⁻¹) h₂
    change (∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n) = _ at he
    simpa only [Pi.pow_apply,Function.comp_apply,integral_const_mul] using he
  have hIle : (∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n) ≤
      (l⁻¹*(2*t)⁻¹+(t^2)⁻¹)*X := by
    rw [hInt,add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hl.le)) hH
  have hSq := hDual Y hY hYT
  rw [hPair,neg_sq] at hSq
  have hBnd := hSq.trans (mul_le_mul_of_nonneg_left hIle hD)
  rw [← mul_assoc] at hBnd
  change X ≤ _
  have hX : 0 ≤ X := integral_nonneg fun _ => sq_nonneg _
  rcases hX.eq_or_lt with he | he
  · rw [← he]
    positivity
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hBnd) he

end YauGap.Recovery
