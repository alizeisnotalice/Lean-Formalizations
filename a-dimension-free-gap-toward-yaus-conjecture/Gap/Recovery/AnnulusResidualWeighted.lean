module

public import Gap.Recovery.AnnulusResidualBound

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval

variable {n : ℕ}

/-- The signed divergence correction in the time-integrated normal score
has the true scale (d s^2 E(e)/l) under its physical positive weight. -/
theorem actual_annulus_weighted_residual (hn : 0 < n) {ρ V e : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hV : ContDiff ℝ ∞ V) (he : ContDiff ℝ ∞ e)
    (hV₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x) {l s d C₀ : ℝ} (hl : 0 < l) (hs : 0 < s)
    (hd : 0 ≤ d) (hC : 0 ≤ C₀)
    (hVJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ C₀*s)
    (heJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (fun y => ρ y*e y^2) x ≤ d*s) :
    let R := chargeCurrent ρ A (fun x => e x^2)
    let U := weightedAnnulusHeat n (l/4) (2*l) (annulusTimeWeight l) (divS R)
    (∫ x, U x^2*V x ∂weighted ρ) ≤
      (5440*C₀/(1-Real.exp (-1))^2) * (d*s^2*energy (weighted ρ) A e/l) := by
  let R := chargeCurrent ρ A (fun x => e x^2)
  let U := weightedAnnulusHeat n (l/4) (2*l) (annulusTimeWeight l) (divS R)
  let c := 1-Real.exp (-1)
  let E := energy (weighted ρ) A e
  let D := 4*(d*s)/c*E
  have hc : 0 < c := by dsimp [c]; rw [sub_pos,Real.exp_lt_one_iff]; norm_num
  have hE : 0 ≤ E := integral_nonneg_of_ae (h.2.2.1.2.2.2.1.mono fun _ hx => hx.2.2.1 _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hR : ContDiff ℝ ∞ R := chargeCurrent_smooth h (he.pow 2)
  have hTan (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ⟪R x,x⟫_ℝ = 0 :=
    chargeCurrent_tangent h hx
  have hDual := actual_annulus_square_charge_dual hn h he hl (mul_nonneg hd hs.le) heJ
  have hEbound := annulus_residual_round_energy hn hl hD hR hTan hDual
  have hU : ContDiff ℝ ∞ U :=
    weightedAnnulusHeat_smooth hn (by positivity) (by linarith)
      (annulusTimeWeight_smooth l) (contDiff_divS hR)
  have hρ : ∀ᵐ x ∂round n, 0 ≤ ρ x := (round_support n).mono fun x hx => (h.2.2.2 x hx).1.le
  have hVac : ∀ᵐ x ∂round n, 0 ≤ V x := (round_support n).mono hV₀
  have hTrace := actual_round_weighted_positive_trace hn h.1.continuous hV.continuous hU hl
    (mul_nonneg hC hs.le) hρ hVac hVJ
  change (∫ x,U x^2*V x ∂weighted ρ) ≤ _
  refine hTrace.trans ((mul_le_mul_of_nonneg_left hEbound (div_nonneg (mul_nonneg hC hs.le) hc.le)).trans_eq ?_)
  change C₀*s/c*(1360*D/l) = (5440*C₀/c^2)*(d*s^2*E/l)
  rw [div_eq_mul_inv (5440*C₀),← inv_pow]
  dsimp only [D]
  ring

end YauGap.Recovery
