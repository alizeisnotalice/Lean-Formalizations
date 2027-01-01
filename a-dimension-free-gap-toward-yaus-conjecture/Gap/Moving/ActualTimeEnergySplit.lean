module

public import Gap.Moving.ActualSampledTimeError
public import Gap.Moving.ActualW3Extraction
public import Gap.Core.Comparison.Band

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace TensorProduct ENNReal

namespace YauGap.Moving

open YauGap.Heat YauGap.Comparison YauGap.Geometry YauGap.Selection

/-- The actual projected primitive energy obtained from the same finite
normal law used in the time identity. -/
def movingPrimitiveEnergy {n : ℕ} (A : Amb n → End n) (v : ℝ → Amb n → ℝ) (t : ℝ) (x : Amb n) : ℝ :=
  ⟪A x (scalePrimitiveGradient v t x),scalePrimitiveGradient v t x⟫_ℝ

set_option maxHeartbeats 2000000 in
/-- Split the true signed (W19) energy at one physical point into the
kept angular part, the positive error reserve and the derivative term. -/
theorem actual_time_energy_split {n : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Amb n → ℝ} {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A}
    {s ε b M c C T : ℝ} (B : Band hn pair s ε b M c C T)
    {t : ℝ} (ht : t ∈ Ioc 0 T) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (h : ℝ → ℝ)
    (r : {x : Amb n // ‖x‖ = Real.sqrt n} → ι → ℝ)
    (ν : {x : Amb n // ‖x‖ = Real.sqrt n} → ι → Amb n)
    (hr : ∑ i, r ⟨x,hx⟩ i = 1)
    (hν : ∀ i, ‖ν ⟨x,hx⟩ i‖ = 1 ∧ ⟪x,ν ⟨x,hx⟩ i⟫_ℝ = 0)
    (hB : ∑ i, r ⟨x,hx⟩ i • rankOne ℝ (ν ⟨x,hx⟩ i) (ν ⟨x,hx⟩ i) = complement A x) :
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value B.p B.u)
    let V := scalePrimitive B.scale t x/s
    let H := h V
    let e i := sphereBivector n x (ν ⟨x,hx⟩ i)
    let L := cutoffTime t
    let J := ∑ i,r ⟨x,hx⟩ i*(∫ l in Ioc t L,movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x (e i))
    let R := ∑ i,r ⟨x,hx⟩ i*‖movingBivectorError n τ A W B.scale t L x (e i)‖^2
    let E := movingPrimitiveEnergy A B.scale t x
    (∑ i, r ⟨x,hx⟩ i*(movingTimeEnergyValue τ A W B.scale h s t x (e i)).1) =
        H*J+(8*H/B.scale t x)*R+H*E/B.scale t x ∧
    (∑ i, r ⟨x,hx⟩ i*(movingTimeEnergyValue τ A W B.scale h s t x (e i)).2) =
        H*J+(8*H/B.scale t x)*R+(deriv h V/s)*E := by
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value B.p B.u)
  let V := scalePrimitive B.scale t x/s
  let H := h V
  let e i := sphereBivector n x (ν ⟨x,hx⟩ i)
  let L := cutoffTime t
  let J i := ∫ l in Ioc t L,movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x (e i)
  let R i := ‖movingBivectorError n τ A W B.scale t L x (e i)‖^2
  let P i := ‖lineComplement (e i) (sphereBivector n x (scalePrimitiveGradient B.scale t x))‖^2
  let v := B.scale t x
  let E := movingPrimitiveEnergy A B.scale t x
  have hV : ⟪scalePrimitiveGradient B.scale t x,x⟫_ℝ = 0 := by
    have hh := (actual_primitive_radial_gradient hn B.p pair B.hs B.hε B.hb B.hM B.u B.q
      B.hq B.hq₀ B.hu ht.1 (B.small ht).1 hx).2
    change gradS (fun y => scalePrimitive B.scale t (physicalRadial n y)) x =
      scalePrimitiveGradient B.scale t x at hh
    rw [← hh]
    exact proj_tangent hn hx _
  have hP : ∑ i,r ⟨x,hx⟩ i*P i = E :=
    sampled_stress_energy hn hx hV (r ⟨x,hx⟩) (ν ⟨x,hx⟩) hν hr hB
  have hOne (i : ι) :
      (movingTimeEnergyValue τ A W B.scale h s t x (e i)).1 =
        H*J i+(8*H/v)*R i+(H/v)*P i := by
    change H*(J i+8*R i/v+P i/v) = _
    ring
  have hTwo (i : ι) :
      (movingTimeEnergyValue τ A W B.scale h s t x (e i)).2 =
        H*J i+(8*H/v)*R i+(deriv h V/s)*P i := by
    change H*(J i+8*R i/v)+(deriv h V/s)*P i = _
    ring
  have hSum (k : ℝ) :
      (∑ i,r ⟨x,hx⟩ i*(H*J i+(8*H/v)*R i+k*P i)) =
        H*(∑ i,r ⟨x,hx⟩ i*J i)+(8*H/v)*(∑ i,r ⟨x,hx⟩ i*R i)+k*E := by
    simp_rw [mul_add,mul_left_comm (r _ _),Finset.sum_add_distrib,← Finset.mul_sum,hP]
  change (∑ i, r ⟨x,hx⟩ i*(movingTimeEnergyValue τ A W B.scale h s t x (e i)).1) =
      H*(∑ i,r ⟨x,hx⟩ i*J i)+(8*H/v)*(∑ i,r ⟨x,hx⟩ i*R i)+H*E/v ∧
    (∑ i, r ⟨x,hx⟩ i*(movingTimeEnergyValue τ A W B.scale h s t x (e i)).2) =
      H*(∑ i,r ⟨x,hx⟩ i*J i)+(8*H/v)*(∑ i,r ⟨x,hx⟩ i*R i)+(deriv h V/s)*E
  constructor
  · simp_rw [hOne]
    rw [hSum]
    congr 1
    ring
  · simp_rw [hTwo]
    exact hSum _

theorem weakMovingHeatedAngle_congr_ae {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}
    {W H : Amb n → ℝ} (h : W =ᵐ[τ] H) (l : ℝ) (x : Amb n) (e : Amb n ⊗[ℝ] Amb n) :
    weakMovingHeatedAngle n τ A W l x e = weakMovingHeatedAngle n τ A H l x e := by
  apply integral_congr_ae
  exact h.mono fun y hy => by
    change kernel n l x y*W y*projectedLineGap n A e y = kernel n l x y*H y*projectedLineGap n A e y
    rw [hy]

end YauGap.Moving
