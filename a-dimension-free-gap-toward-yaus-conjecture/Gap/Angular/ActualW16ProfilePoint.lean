module

public import Gap.Angular.ActualW16ProfileEnergy
public import Gap.Moving.ActualTimeEnergyMeasurable
public import Gap.Core.Comparison.Band

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology TensorProduct

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Comparison YauGap.Heat

set_option maxHeartbeats 900000 in
/-- Pointwise profile cost, resolved with the actual fixed normal samples. -/
theorem actual_profile_angle_pointwise {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T)
    (hsmall : (768*C)*(2^52:ℝ)*T^48 ≤ 1)
    {D : ℝ} (hD : 0 ≤ D) (hD' : ∀ y, (deriv (actualCentralProfile c C) y)^2 ≤ D*actualCentralProfile c C y)
    {ι : Type*} [Fintype ι] {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (r : ι → ℝ) (ν : ι → Amb n) (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∑ i,r i = 1)
    (hν : ∀ i, ‖ν i‖ = 1 ∧ ⟪x,ν i⟫_ℝ = 0)
    (hB : ∑ i,r i • rankOne ℝ (ν i) (ν i) = complement A x)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value B.p B.u)
    let h := actualCentralProfile c C
    let dH := actualProfileGradient c C s B.scale t x
    let E i := r i*(movingTimeEnergyValue τ A W B.scale h s t x (sphereBivector n x (ν i))).1
    s*⟪A x dH,dH⟫_ℝ ≤ (D*(768*C))*(∑ i,E i) := by
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value B.p B.u)
  let h := actualCentralProfile c C
  let dH := actualProfileGradient c C s B.scale t x
  let e i := sphereBivector n x (ν i)
  let E i := r i*(movingTimeEnergyValue τ A W B.scale h s t x (e i)).1
  have he (i : ι) : ‖e i‖ = 1 := norm_sphereBivector hn hx (hν i).1 (hν i).2
  have hC := hc.trans_le hcC
  let u := scalePrimitiveGradient B.scale t x
  let R := scalePrimitive B.scale t x/s
  let P i := ‖lineComplement (e i) (sphereBivector n x u)‖^2
  let Q := ∑ i,E i
  have htU := (B.small ht).1
  have hh₀ : 0 ≤ h R := (movingCentralProfile_bounds _ _ _ _ _).1
  change s*⟪A x dH,dH⟫_ℝ ≤ (D*(768*C))*(∑ i,E i)
  by_cases hZ : h R = 0
  · have hDZ : deriv h R = 0 := by
      have hhD := hD' R
      change deriv h R ^ 2 ≤ D*h R at hhD
      rw [hZ,mul_zero] at hhD
      nlinarith only [hhD, sq_nonneg (deriv h R)]
    have hE (i : ι) : E i = 0 := by
      unfold E movingTimeEnergyValue
      change r i*(h R*_) = 0
      rw [hZ,zero_mul,mul_zero]
    change s*⟪A x (deriv h R • (s⁻¹ • u)),deriv h R • (s⁻¹ • u)⟫_ℝ ≤ _
    simp [hDZ,hE]
  have hSm := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
    (show 0 ≤ (768*C)*(2^52:ℝ) by positivity)).trans hsmall
  have hv := (actual_moving_log_scale hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu ht.1 htU hx).1
  have hvU := ((actual_central_profile_band hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu
    ht.1 htU hc hcC hSm hx).2 (lt_of_le_of_ne hh₀ (Ne.symm hZ))).2
  have hu : ⟪u,x⟫_ℝ = 0 := by
    have he := (actual_primitive_radial_gradient hn B.p pair B.hs B.hε B.hb B.hM
      B.u B.q B.hq B.hq₀ B.hu ht.1 htU hx).2
    change gradS (fun y => scalePrimitive B.scale t (physicalRadial n y)) x = u at he
    rw [← he]
    exact proj_tangent hn hx _
  have hEqP : ∑ i,r i*P i = ⟪A x u,u⟫_ℝ :=
    sampled_stress_energy hn hx hu r ν hν hr₁ hB
  have hA (i : ι) : 0 ≤ movingTimePositiveScore τ A W B.scale t x (e i) := by
    unfold movingTimePositiveScore
    apply add_nonneg _ (div_nonneg (by positivity) hv.le)
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
    have hp : 0 < l := ht.1.trans hl.1
    have hpK (y : Amb n) (hy : ‖y‖ = Real.sqrt n) := (kernel_positive hn hp hx hy).le
    apply mul_nonneg (by unfold movingHeatTimeDensity; positivity)
    unfold weakMovingHeatedAngle
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (hpK y hy) (obstacleWeight_nonneg _ _ _))
      (projectedLineGap_and_normal_CS hn pair hy (he i) 0).1
  have hQB : h R*⟪A x u,u⟫_ℝ/(B.scale t x) ≤ Q := by
    rw [← hEqP]
    calc
      _ = ∑ i, r i*(h R*(P i/(B.scale t x))) := by
        simp_rw [Finset.mul_sum,Finset.sum_div]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ Q := by
        apply Finset.sum_le_sum
        intro i _
        change r i*(h R*(P i/B.scale t x)) ≤
          r i*(h R*(movingTimePositiveScore τ A W B.scale t x (e i)+P i/B.scale t x))
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hA i)) hh₀) (hr₀ i)
  have hp := moving_profile_stress_cost (v := B.scale t x) (dV := u) (h := h R) (h' := deriv h R)
    ((pair.2.2.2 x hx).2.1)
    B.hs hv (show 0 ≤ 768*C by positivity) hD hh₀ hvU (hD' R)
  have hsEq : (deriv h R/s) • u = dH := by
    unfold dH actualProfileGradient
    change (deriv h R/s) • u = deriv h R • (s⁻¹ • u)
    rw [smul_smul,div_eq_mul_inv]
  rw [hsEq] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left hQB (by positivity))

end YauGap.Geometry
