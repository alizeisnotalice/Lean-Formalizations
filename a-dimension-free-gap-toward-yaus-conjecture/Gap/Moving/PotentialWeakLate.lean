module

public import Gap.Moving.WeakHeatInitial
public import Gap.Moving.PotentialTestGreen
public import Gap.Moving.TruncatedPotentialLaplacian
public import Gap.Recovery.RoundJointHeat

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat YauGap.Endpoint YauGap.Recovery

set_option maxRecDepth 1500 in
set_option maxHeartbeats 700000 in
/-- The central primitive's exact late tail has a uniformly bounded
round Laplacian as a distribution. -/
theorem actual_late_potential_weak_test {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    {ψ : Amb n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₀ : ∀ᵐ x ∂round n, 0 ≤ ψ x) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    Integrable (fun x => v t x*(-lapS ψ x)) (round n) ∧
    (1/96:ℝ)*(∫ x, v t x*(-lapS ψ x) ∂round n) ≤
      ((99/2:ℝ)/t)*(∫ x, v t x*ψ x ∂round n) := by
  let μ := round n
  let U := ε^2/32
  let H := actualMovingDensity hn p pair hε b u q
  let d := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff d
  let D := fun x => -lapS ψ x
  change Integrable (fun x => v t x*D x) μ ∧ (1/96:ℝ)*(∫ x, v t x*D x ∂μ) ≤
    ((99/2:ℝ)/t)*(∫ x, v t x*ψ x ∂μ)
  have htU' : t < U := by unfold U; linarith only [ht,htU]
  have hD : Continuous D := (YauGap.Geometry.contDiff_lapS hψ).continuous.neg
  have hTest := isotropic_round_stress hn
  have hDi : Integrable D μ := hTest.integrable hD
  have hvC : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    exact (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU'.le
      (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hvi : Integrable (fun x => v t x*ψ x) μ := hTest.integrable (hvC.mul hψ.continuous)
  have hvDi : Integrable (fun x => v t x*D x) μ := hTest.integrable (hvC.mul hD)
  let G := fun l y => activeSaturation s H l y/l^97
  let β := ∫ l in Ioi U, scaleCeiling s l/l^97
  have hVf : v t = fun y => (96*t^96)*((∫ l in t..U, G l y)+β) :=
    actual_spatial_scale_formula hn p pair (b := b) hs hε hM u q hq hu ht htU'.le
  have hJG := actual_cutoff_spatial_jets hn p pair (b := b) hs hε hM u q hq hu ht
  have hGjet : ContinuousOn (fun r : Amb n × ℝ => fderiv ℝ (gradS (G r.2)) r.1)
      (univ ×ˢ Icc t U) := hJG.2.2.2
  have hJGΔ := round_lap_joint_continuous (H := G) hGjet
  have hLate (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      t^96*(-(∫ l in t..U, lapS (G l) x)) ≤ ((99/2 : ℝ)/t)*v t x := by
    have hZ := (actual_spatial_moving_scale_with_budget hn p pair hs hε hb hM u q hq hq₀ hu ht htU'.le hx).2
    change (96*t^96)*t*(∫ l in t..U, |lapS (G l) x|) ≤ 4752*v t x at hZ
    have hc := hJGΔ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun l (hl : l ∈ Icc t U) => ⟨mem_univ x,hl⟩)
    have hI : IntervalIntegrable (fun l => lapS (G l) x) volume t U :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le htU'.le])
    have hI₂ := hI.abs
    have hAbs := intervalIntegral.integral_mono_on htU'.le hI.neg hI₂ (fun _ _ => neg_le_abs _)
    change (∫ l in t..U, -lapS (G l) x) ≤ _ at hAbs
    rw [intervalIntegral.integral_neg] at hAbs
    have hA := mul_le_mul_of_nonneg_left hAbs (pow_nonneg ht.le 96)
    have hW := mul_le_mul_of_nonneg_right hA ht.le
    have h' : (t^96*(-(∫ l in t..U, lapS (G l) x)))*t ≤ (99/2:ℝ)*v t x := by
      nlinarith only [hW,hZ]
    exact ((le_div_iff₀ ht).mpr h').trans_eq (by ring)
  have hLateGlobal : (1/96:ℝ)*(∫ x, v t x*D x ∂μ) ≤ ((99/2:ℝ)/t)*(∫ x, v t x*ψ x ∂μ) := by
    have hGint : Integrable (fun x => (∫ l in t..U, G l x)*D x) μ := by
      obtain ⟨K,hK⟩ := norm_ae_bounded_round (round_support n) hD.continuousOn
      exact (round_interval_integrable htU'.le hJG.2.1).mul_bdd hD.aestronglyMeasurable hK
    have hGΔint : Integrable (fun x => (-(∫ l in t..U, lapS (G l) x))*ψ x) μ := by
      obtain ⟨K,hK⟩ := norm_ae_bounded_round (round_support n) hψ.continuous.continuousOn
      exact (round_interval_integrable htU'.le hJGΔ).neg.mul_bdd hψ.continuous.aestronglyMeasurable hK
    have hDz : (∫ x, D x ∂μ) = 0 := by
      have hh := round_lap_pair_symm hn (contDiff_const (c := (1:ℝ))) hψ
      have hg : gradS (fun _ : Amb n => (1:ℝ)) = fun _ => (0:Amb n) := by
        funext x
        simp [gradS,gradient]
      have hZ : lapS (fun _ : Amb n => (1:ℝ)) = 0 := by
        funext x
        simp [lapS,divS,covD,hg]
      simpa only [D,hZ,Pi.zero_apply,zero_mul,integral_zero,one_mul,integral_neg,neg_zero] using congrArg Neg.neg hh.symm
    have hGGreen := round_interval_laplacian_test hn htU'.le hJG.1 hJG.2.1 hJGΔ hψ
    have hAll : (∫ x, v t x*D x ∂μ) =
      (96*t^96)*(∫ x, (-(∫ l in t..U, lapS (G l) x))*ψ x ∂μ) := by
      rw [hVf]
      change (∫ x, (96*t^96)*((∫ l in t..U, G l x)+β)*D x ∂μ) = _
      have he : (fun x => (96*t^96)*((∫ l in t..U, G l x)+β)*D x) =
        fun x => (96*t^96)*((∫ l in t..U, G l x)*D x+β*D x) := by funext x; ring
      rw [he,integral_const_mul,integral_add hGint (hDi.const_mul _),integral_const_mul,
        hDz,mul_zero,add_zero,hGGreen]
    rw [hAll,← mul_assoc,show (1/96:ℝ)*(96*t^96)=t^96 by ring,← integral_const_mul,← integral_const_mul]
    apply integral_mono_ae (hGΔint.const_mul _) (hvi.const_mul _)
    filter_upwards [round_support n,hψ₀] with x hx h₀
    change t^96*((-(∫ l in t..U, lapS (G l) x))*ψ x) ≤ ((99/2:ℝ)/t)*(v t x*ψ x)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hLate x hx) h₀
  exact ⟨hvDi,hLateGlobal⟩

end YauGap.Moving
