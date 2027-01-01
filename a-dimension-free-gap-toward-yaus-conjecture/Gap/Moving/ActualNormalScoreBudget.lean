module

public import Gap.Moving.ActualCentralLinear
public import Gap.Moving.ActiveScoreSplit

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The raw weight's positive logarithmic derivative absorbs the true
normal score and the derivatives of both sources. -/
theorem actual_weight_normal_score (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {l : ℝ} (hl : 0 < l) (hlU : l ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let C := auxiliaryCorrectionCoeff ε
    let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q| l
    let W := obstacleWeight b (weightedH2Value p u)
    let R := auxiliaryQuartic C l p G
    let H := fun r => actualMovingDensity hn p pair hε b u q r x
    let w := fun r => r*H r
    let N := ∫ y, normalHeatScore A l x y * (W+R) y ∂weighted ρ
    DifferentiableAt ℝ w l ∧ 0 ≤ N ∧ l^2*N ≤ l*deriv w l-(1/4)*w l := by
  let C := auxiliaryCorrectionCoeff ε
  let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q| l
  let W := obstacleWeight b (weightedH2Value p u)
  let R := auxiliaryQuartic C l p G
  let H := fun r => actualMovingDensity hn p pair hε b u q r x
  let w := fun r => r*H r
  let N := ∫ y, normalHeatScore A l x y * (W+R) y ∂weighted ρ
  let Ew := obstacleRelativeEnergy b p A u
  let Er := auxiliaryQuartic_E C l p A G
  let Rt := auxiliaryQuartic_dot C l p pair G
  have hC : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hR (y : Amb n) : 0 ≤ R y := mul_nonneg (mul_nonneg hC (pow_nonneg hl.le _))
    (obstacleWeight_nonneg _ _ _)
  have hN : 0 ≤ N := by
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hAy
    exact mul_nonneg (div_nonneg (complement_pos hn hy hAy _) (kernel_positive hn hl hx hy).le)
      (add_nonneg (obstacleWeight_nonneg _ _ _) (hR y))
  have hEw : 0 ≤ᵐ[weighted ρ] Ew := obstacleRelativeEnergy_nonneg p pair u b
  have hEr : 0 ≤ᵐ[weighted ρ] Er := by
    filter_upwards [obstacleRelativeEnergy_nonneg p pair G 0] with y hy
    exact mul_nonneg (mul_nonneg hC (pow_nonneg hl.le _)) hy
  have hRt : 0 ≤ᵐ[weighted ρ] Rt := by
    filter_upwards [auxiliaryQuartic_dot_lower hn p pair (pow_pos hε 2)
      (abs_nonneg (weightedH2Value p q)) hC hl] with y hy
    have hp : 0 ≤ 4/l-8/(ε^2) := by
      apply sub_nonneg.mpr
      rw [div_le_div_iff₀ (pow_pos hε 2) hl]
      linarith only [hlU,pow_pos hε 2]
    exact (mul_nonneg hp (mul_nonneg (mul_nonneg hC (pow_nonneg hl.le _))
      (obstacleWeight_nonneg _ _ _))).trans hy
  have hQ : 0 ≤ᵐ[weighted ρ] Ew+Er+Rt := by
    filter_upwards [hEw,hEr,hRt] with y hy₁ hy₂ hy₃
    exact add_nonneg (add_nonneg hy₁ hy₂) hy₃
  have hP : 0 ≤ stressHeatApply (weighted ρ) (Ew+Er+Rt) l x :=
    stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1 hQ
  have h := actual_moving_normal_score hn p pair hs.le hε hb hM u q hq hu hl hlU hx
  have hHpos : 0 < H l := actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl hx
  have hD := (hasDerivAt_id l).mul h.1.1.hasDerivAt
  change HasDerivAt w (1*H l+l*deriv H l) l at hD
  change DifferentiableAt ℝ w l ∧ 0 ≤ N ∧ l^2*N ≤ l*deriv w l-(1/4)*w l
  refine ⟨hD.differentiableAt,hN,?_⟩
  rw [hD.deriv]
  have hh := h.2
  change N+(1/2)*stressHeatApply (weighted ρ) (Ew+Er+Rt) l x ≤
      deriv H l+(5/8)*H l/l at hh
  have he : N ≤ deriv H l+(5/8)*H l/l := by linarith only [hh,hP]
  have he' := mul_le_mul_of_nonneg_left he (sq_nonneg l)
  have hEq : l^2*(deriv H l+(5/8)*H l/l) =
      l*(1*H l+l*deriv H l)-(1/4)*w l-(1/8)*l*H l := by
    dsimp only [w]
    field_simp [hl.ne']
    <;> ring
  rw [hEq] at he'
  linarith only [he',mul_nonneg hl.le hHpos.le]

end YauGap.Moving
