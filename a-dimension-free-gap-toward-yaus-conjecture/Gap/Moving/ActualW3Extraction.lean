module

public import Gap.Moving.ActualTimeEnergyMeasurable
public import Gap.Moving.ActualCentralProfileBand
public import Gap.Moving.SampledStressEnergy
public import Gap.Moving.ActualBandHeatMoments

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace TensorProduct
open scoped ContDiff InnerProductSpace TensorProduct

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry

set_option maxHeartbeats 1500000 in
/-- The single time-identity energy controls both original stress
gradients and the kept bivector angle on the original central band. -/
theorem actual_W3_extraction {n : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t c C : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (htU : 2*t ≤ ε^2/32) (hCut : 4*cutoffTime t ≤ ε^2/32)
    (hc : 0 < c) (hcc : c ≤ C) (hsmall : (768*C)*(2^52:ℝ)*t^48 ≤ 1)
    (hSmall : C*(2^196:ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (r : ι → ℝ) (ν : ι → Amb n) (hν : ∀ i, ‖ν i‖ = 1 ∧ ⟪x,ν i⟫_ℝ = 0)
    (hr₀ : ∀ i, 0 ≤ r i) (hr : ∑ i, r i = 1)
    (hB : ∑ i, r i • rankOne ℝ (ν i) (ν i) = complement A x) :
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value p u)
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let h := actualCentralProfile c C
    let e := fun i => sphereBivector n x (ν i)
    let dV := scalePrimitiveGradient v t x
    let dv := gradS (v t) x
    x ∈ centralBand c C s v t →
      (⟪A x dV,dV⟫_ℝ+⟪A x dv,dv⟫_ℝ)/s+
        ∑ i, r i*(∫ l in Ioc t (cutoffTime t),
          movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x (e i)) ≤
      (1+97*C)*(∑ i, r i*(movingTimeEnergyValue τ A W v h s t x (e i)).1) := by
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let h := actualCentralProfile c C
  let e := fun i => sphereBivector n x (ν i)
  let dV := scalePrimitiveGradient v t x
  let dv := gradS (v t) x
  let P := fun i => ‖lineComplement (e i) (sphereBivector n x dV)‖^2
  let Q := fun i => ‖lineComplement (e i) (sphereBivector n x dv)‖^2
  let J := fun i => ∫ l in Ioc t (cutoffTime t),
    movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x (e i)
  let I := fun i => movingTimePositiveScore τ A W v t x (e i)
  let R := t*deriv (fun l => v l x) t-v t x/8
  change (x ∈ centralBand c C s v t) →
    (⟪A x dV,dV⟫_ℝ+⟪A x dv,dv⟫_ℝ)/s+∑ i, r i*J i ≤
      (1+97*C)*(∑ i, r i*(movingTimeEnergyValue τ A W v h s t x (e i)).1)
  intro hBand
  have hC := hc.trans_le hcc
  have hv := (actual_moving_log_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).1
  have hV : h (scalePrimitive v t x/s) = 1 :=
    (actual_central_profile_band hn p pair hs hε hb hM u q hq hq₀ hu ht htU hc hcc hsmall hx).1 hBand
  have hsm : C*(2^52:ℝ)*t^48 ≤ 1 := by
    have h₀ : C*(2^52:ℝ)*t^48 ≤ (768*C)*(2^52:ℝ)*t^48 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hC]) (by norm_num))
        (pow_nonneg ht.le _)
    exact h₀.trans hsmall
  have htU' : t < ε^2/32 := by linarith only [ht,htU]
  have hD := actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu ht htU' hx
  have hD' : HasDerivAt (fun l => v l x) (deriv (fun l => v l x) t) t :=
    hD.differentiableAt.hasDerivAt
  have hL := (hD'.log hv.ne').deriv
  have hR : R ≤ 96*v t x := by
    have hu₀ := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).2.1.2
    change t*deriv (fun l => Real.log (v l x)) t ≤ 96 at hu₀
    rw [hL,← mul_div_assoc] at hu₀
    have hu₁ := (div_le_iff₀ hv).mp hu₀
    unfold R
    linarith only [hu₁,hv]
  have hSq (i : ι) : 0 ≤ I i ∧ Q i/s ≤ 96*C*I i := by
    have he := norm_sphereBivector hn hx (hν i).1 (hν i).2
    have hL := cutoffTime_ge ht ht₁
    have hL₀ : cutoffTime t ≤ 2*cutoffTime t := by linarith only [ht.trans_le hL]
    have hId := actual_moving_time_identity hn p pair hs hε hb hM u q hq hq₀ hu ht hC
      hL hL₀ htU hCut hsm hSmall hx he (h := fun _ => 1) (h' := fun _ => 0)
      hBand.2 (hasDerivAt_const _ _)
    have hR₀ : 0 < R := hId.1
    have h₂ : Q i ≤ I i*R := hId.2.1
    have hI : 0 ≤ I i := by
      have hp : 0 ≤ I i*R := (sq_nonneg _).trans h₂
      rw [mul_comm] at hp
      exact nonneg_of_mul_nonneg_right hp hR₀
    refine ⟨hI,(div_le_iff₀ hs).mpr ?_⟩
    have hh := mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul_of_nonneg_left hBand.2 (by norm_num))) hI
    exact (h₂.trans hh).trans_eq (by ring)
  have hPoint (i : ι) : (P i+Q i)/s+J i ≤
      (1+97*C)*(movingTimeEnergyValue τ A W v h s t x (e i)).1 := by
    have hP (i : ι) : P i/s ≤ C*(P i/v t x) := by
      apply (div_le_iff₀ hs).mpr
      calc
        _ = (P i/v t x)*v t x := (div_mul_cancel₀ _ hv.ne').symm
        _ ≤ (P i/v t x)*(C*s) := mul_le_mul_of_nonneg_left hBand.2
          (div_nonneg (sq_nonneg _) hv.le)
        _ = _ := by ring
    have hJ : J i ≤ I i := le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg _)) hv.le)
    have hFi : (movingTimeEnergyValue τ A W v h s t x (e i)).1 = I i+P i/v t x := by
      change h (scalePrimitive v t x/s)*(I i+P i/v t x) = _
      rw [hV,one_mul]
    rw [hFi,add_div]
    have hQI := (hSq i).2
    have hI₀ := (hSq i).1
    have hP₀ : 0 ≤ P i/v t x := div_nonneg (sq_nonneg _) hv.le
    nlinarith only [hP i,hQI,hI₀,hP₀,hJ,hC,mul_nonneg hC.le hI₀,mul_nonneg hC.le hP₀]
  have hV₀ : ⟪dV,x⟫_ℝ = 0 := by
    have he := (actual_primitive_radial_gradient hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).2
    change gradS (fun y => scalePrimitive v t (physicalRadial n y)) x = dV at he
    rw [← he]
    exact proj_tangent hn hx _
  have hv₀ : ⟪dv,x⟫_ℝ = 0 := proj_tangent hn hx _
  have heP : ∑ i, r i*P i = ⟪A x dV,dV⟫_ℝ :=
    sampled_stress_energy hn hx hV₀ r ν hν hr hB
  have heQ : ∑ i, r i*Q i = ⟪A x dv,dv⟫_ℝ :=
    sampled_stress_energy hn hx hv₀ r ν hν hr hB
  change _/s+∑ i, r i*J i ≤ _
  rw [← heP,← heQ]
  calc
    _ = ∑ i, r i*((P i+Q i)/s+J i) := by
      simp_rw [add_div,mul_add,← mul_div_assoc]
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div]
    _ ≤ ∑ i, r i*((1+97*C)*(movingTimeEnergyValue τ A W v h s t x (e i)).1) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hPoint i) (hr₀ i))
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)

end YauGap.Moving
