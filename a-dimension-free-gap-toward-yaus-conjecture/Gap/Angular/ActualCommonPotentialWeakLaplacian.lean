module

public import Gap.Angular.CommonPotentialWeakEarly
public import Gap.Angular.CommonCentralPrimitiveSplit
public import Gap.Angular.CommonPotentialWeakLate
public import Gap.Core.Entropy.Positive

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace YauGap.Geometry

open YauGap.Moving YauGap.Heat YauGap.Endpoint YauGap.Recovery YauGap.Selection

set_option maxRecDepth 1400 in
set_option maxHeartbeats 350000 in
/-- The original distribution upper bound for the actual common central
moving potential. -/
theorem actual_common_primitive_weak_laplacian_upper {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}
    (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U)
    {ψ : Amb n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₀ : ∀ᵐ x ∂round n, 0 ≤ ψ x) :
    let v := Q.scale
    let V := scalePrimitive v t
    let W := Q.weight
    (∀ᵐ x ∂round n, scaleCeiling s t/(2^52 : ℝ) < v t x → ψ x = 0 ∧ lapS ψ x = 0) →
    (∫ x, V x*(-lapS ψ x) ∂round n) ≤
      (∫ x, ψ x*W x ∂weighted ρ)+(51/t)*(∫ x, v t x*ψ x ∂round n) := by
  let μ := round n
  let U := Q.U
  let H := Q.density
  let v := Q.scale
  let V := scalePrimitive v t
  let W := Q.weight
  let P := fun a x => ∫ l in a..t, H l x
  let D := fun x => -lapS ψ x
  change (∀ᵐ x ∂μ, scaleCeiling s t/(2^52:ℝ) < v t x → ψ x = 0 ∧ lapS ψ x = 0) →
    (∫ x, V x*D x ∂μ) ≤ (∫ x, ψ x*W x ∂weighted ρ)+(51/t)*(∫ x, v t x*ψ x ∂μ)
  intro hOut
  obtain ⟨hPi,hEarlyLimit⟩ := common_early_potential_weak_test Q hs ht htU hψ hψ₀ (hOut.mono fun x hx hh => (hx hh).1)
  obtain ⟨hvDi,hLateGlobal⟩ := common_late_potential_weak_test Q hs ht htU hψ hψ₀
  have hScalar : (∫ x, V x*D x ∂μ) = (∫ x, P 0 x*D x ∂μ)+(1/96:ℝ)*(∫ x, v t x*D x ∂μ) := by
    have hE : (fun x => V x*D x) =ᵐ[μ] fun x => P 0 x*D x+(1/96:ℝ)*(v t x*D x) := by
      filter_upwards [round_support n,hOut] with x hx hxOut
      by_cases hCen : v t x ≤ scaleCeiling s t/(2^52:ℝ)
      · have h := (actual_common_central_primitive_split Q hs ht htU hx hCen).2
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


/-- The support condition on the test Laplacian follows from ambient
support and continuity of the true common scale. -/
theorem actual_common_primitive_weak_laplacian_upper_of_support {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}
    (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U)
    {ψ : Amb n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₀ : ∀ᵐ x ∂round n, 0 ≤ ψ x) :
    let v := Q.scale
    let V := scalePrimitive v t
    let W := Q.weight
    (∀ x, scaleCeiling s t/(2^52 : ℝ) < v t x → ψ x = 0) →
    (∫ x, V x*(-lapS ψ x) ∂round n) ≤
      (∫ x, ψ x*W x ∂weighted ρ)+(51/t)*(∫ x, v t x*ψ x ∂round n) := by
  let v := Q.scale
  change (∀ x, scaleCeiling s t/(2^52:ℝ) < v t x → ψ x = 0) → _
  intro hSupport
  have hv : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
      (Real.sqrt_nonneg _)
    exact (Q.spatial hs ht
      (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  apply actual_common_primitive_weak_laplacian_upper Q hs ht htU hψ hψ₀
  exact ae_of_all _ fun x hx => by
    refine ⟨hSupport x hx,?_⟩
    have he : ψ =ᶠ[𝓝 x] (fun _ : Amb n => (0:ℝ)) :=
      (hv.continuousAt.eventually (lt_mem_nhds hx)).mono (fun y hy => hSupport y hy)
    rw [YauGap.Entropy.lap_local he]
    have hZ : gradS (fun _ : Amb n => (0:ℝ)) = fun _ => (0:Amb n) := by
      funext y
      simp [gradS,gradient]
    simp [lapS,divS,covD,hZ]

end YauGap.Geometry
