module

public import Gap.Moving.PotentialWeakEarly
public import Gap.Moving.PotentialWeakLate
public import Gap.Core.Entropy.Positive

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat YauGap.Endpoint YauGap.Recovery

set_option maxRecDepth 1400 in
set_option maxHeartbeats 350000 in
/-- The distribution upper bound for the true central moving potential.
The test and its Laplacian vanish outside the active central enlargement. -/
theorem actual_primitive_weak_laplacian_upper {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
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
    let V := scalePrimitive v t
    let W := obstacleWeight b (weightedH2Value p u)
    (∀ᵐ x ∂round n, scaleCeiling s t/(2^52 : ℝ) < v t x → ψ x = 0 ∧ lapS ψ x = 0) →
    (∫ x, V x*(-lapS ψ x) ∂round n) ≤
      (∫ x, ψ x*W x ∂weighted ρ)+(51/t)*(∫ x, v t x*ψ x ∂round n) := by
  let μ := round n
  let U := ε^2/32
  let H := actualMovingDensity hn p pair hε b u q
  let d := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff d
  let V := scalePrimitive v t
  let W := obstacleWeight b (weightedH2Value p u)
  let P := fun a x => ∫ l in a..t, H l x
  let D := fun x => -lapS ψ x
  change (∀ᵐ x ∂μ, scaleCeiling s t/(2^52:ℝ) < v t x → ψ x = 0 ∧ lapS ψ x = 0) →
    (∫ x, V x*D x ∂μ) ≤ (∫ x, ψ x*W x ∂weighted ρ)+(51/t)*(∫ x, v t x*ψ x ∂μ)
  intro hOut
  obtain ⟨hPi,hEarlyLimit⟩ := actual_early_potential_weak_test hn p pair hs hε hb hM
    u q hq hq₀ hu ht htU hψ hψ₀ (hOut.mono fun x hx hh => (hx hh).1)
  obtain ⟨hvDi,hLateGlobal⟩ := actual_late_potential_weak_test hn p pair hs hε hb hM
    u q hq hq₀ hu ht htU hψ hψ₀
  have hScalar : (∫ x, V x*D x ∂μ) = (∫ x, P 0 x*D x ∂μ)+(1/96:ℝ)*(∫ x, v t x*D x ∂μ) := by
    have hE : (fun x => V x*D x) =ᵐ[μ] fun x => P 0 x*D x+(1/96:ℝ)*(v t x*D x) := by
      filter_upwards [round_support n,hOut] with x hx hxOut
      by_cases hCen : v t x ≤ scaleCeiling s t/(2^52:ℝ)
      · have h := (actual_central_primitive_split hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx hCen).2
        change V x = (∫ l in Ioo 0 t, H l x)+v t x/96 at h
        have hP0 : P 0 x = ∫ l in Ioo 0 t, H l x := by
          dsimp only [P]
          rw [intervalIntegral.integral_of_le ht.le,restrict_Ioo_eq_restrict_Ioc]
        change V x*D x = _
        rw [h,hP0]
        ring
      · have hzero : D x = 0 := by dsimp only [D]; rw [(hxOut (lt_of_not_ge hCen)).2,neg_zero]
        change V x*D x = _
        rw [hzero]
        ring
    rw [integral_congr_ae hE,integral_add hPi (hvDi.const_mul _),integral_const_mul]
  rw [hScalar]
  have hh := add_le_add hEarlyLimit hLateGlobal
  refine hh.trans_eq ?_
  ring


/-- The test's Laplacian support follows from its ambient support. -/
theorem actual_primitive_weak_laplacian_upper_of_support {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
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
    let V := scalePrimitive v t
    let W := obstacleWeight b (weightedH2Value p u)
    (∀ x, scaleCeiling s t/(2^52 : ℝ) < v t x → ψ x = 0) →
    (∫ x, V x*(-lapS ψ x) ∂round n) ≤
      (∫ x, ψ x*W x ∂weighted ρ)+(51/t)*(∫ x, v t x*ψ x ∂round n) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  change (∀ x, scaleCeiling s t/(2^52:ℝ) < v t x → ψ x = 0) → _
  intro hSupport
  have hv : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
      (Real.sqrt_nonneg _)
    exact (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht
      (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  apply actual_primitive_weak_laplacian_upper hn p pair hs hε hb hM u q hq hq₀ hu ht htU hψ hψ₀
  exact ae_of_all _ fun x hx => by
    refine ⟨hSupport x hx,?_⟩
    have he : ψ =ᶠ[𝓝 x] (fun _ : Amb n => (0:ℝ)) :=
      (hv.continuousAt.eventually (lt_mem_nhds hx)).mono (fun y hy => hSupport y hy)
    rw [YauGap.Entropy.lap_local he]
    have hZ : gradS (fun _ : Amb n => (0:ℝ)) = fun _ => (0:Amb n) := by
      funext y
      simp [gradS,gradient]
    simp [lapS,divS,covD,hZ]

end YauGap.Moving
