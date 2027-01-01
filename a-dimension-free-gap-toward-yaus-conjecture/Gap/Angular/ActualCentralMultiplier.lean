module

public import Gap.Angular.ActualPrimitiveCaccioppoli
public import Gap.Angular.DyadicObstacleMultiplier

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Limit YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The last multiplier bound in (W15) for the true central primitive on an
admissible dyadic band. The constant depends on its fixed central height
and the numerical short-heat trace constant. -/
theorem actual_primitive_dyadic_multiplier (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t C : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    (htSmall : (2^53 : ℝ)*Real.exp 1920000*t^24 ≤ 1)
    (hCen : C*s ≤ scaleCeiling s t/(2^52 : ℝ))
    {j : ℤ} (hj : (2 : ℝ)^j ≤ (t^24)⁻¹) (hjC : (2 : ℝ)^(j+1) ≤ C)
    {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let D x := s⁻¹ • scalePrimitiveGradient v t x
    let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(48*Real.exp 1935000)
    (∀ x, x ∉ dyadicBand s v j t → η x = 0) →
    (∫ x, η x^2*‖D x‖^2 ∂round n) ≤
      (8*C*K*(2:ℝ)^j+408*C^2)*(∫ x,t⁻¹*η x^2+‖gradS η x‖^2 ∂round n) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let D x := s⁻¹ • scalePrimitiveGradient v t x
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(48*Real.exp 1935000)
  let W := obstacleWeight b (weightedH2Value p u)
  let σ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  let E := ∫ x,t⁻¹*η x^2+‖gradS η x‖^2 ∂round n
  change (∀ x, x ∉ dyadicBand s v j t → η x = 0) →
    (∫ x, η x^2*‖D x‖^2 ∂round n) ≤ (8*C*K*(2:ℝ)^j+408*C^2)*E
  intro hSupp
  have hC : 0 ≤ C := (zpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _).trans hjC
  have hSupp' (x : Amb n) (hx : C*s < v t x) : η x = 0 := by
    apply hSupp x
    intro hBand
    exact ((div_lt_iff₀ hs).mp hBand.2).not_ge ((mul_le_mul_of_nonneg_right hjC hs.le).trans hx.le)
  have hEst := actual_primitive_central_caccioppoli hn p h hs hε hb hM u q hq hq₀ hu ht htU hC hCen hη hSupp'
  have hTrace := actual_dyadic_band_trace hn p h hs hε hb hM u q hq hq₀ hu ht htU htSmall hj hη
  change (∫ x in dyadicBand s v j t,η x^2 ∂σ) ≤ K*(2:ℝ)^j*s*E at hTrace
  have hWhole : (∫ x in dyadicBand s v j t,η x^2 ∂σ) = ∫ x,W x*η x^2 ∂weighted ρ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hSupp x hx]; norm_num)]
    exact obstacleMeasure_integral (weighted ρ) b (Lp.aestronglyMeasurable _).aemeasurable _
  rw [hWhole] at hTrace
  refine hEst.trans ((add_le_add (mul_le_mul_of_nonneg_left hTrace (by positivity : 0 ≤ 8*C/s))
    (le_refl (408*C^2*E))).trans_eq ?_)
  field_simp [hs.ne']

end YauGap.Geometry
