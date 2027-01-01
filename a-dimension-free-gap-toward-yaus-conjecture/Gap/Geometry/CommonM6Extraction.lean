module

public import Gap.Geometry.CommonTimeComponentBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace TensorProduct YauGap.Moving YauGap.Endpoint
  YauGap.Heat YauGap.Comparison
open scoped ContDiff InnerProductSpace TensorProduct ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι κ : Type*} [Fintype κ]

set_option maxHeartbeats 1500000 in
theorem common_m6_gradient_point (X : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t c C : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (htU : 2*t ≤ X.U) (hCut : 4*cutoffTime t ≤ X.U)
    (hc : 0 < c) (hcc : c ≤ C) (hsmall : C*(2^52:ℝ)*t^48 ≤ 1)
    (hSmall : C*(2^196:ℝ)*t^36 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (h : ℝ → ℝ)
    (hPlateau : x ∈ centralBand c C s X.scale t → h (scalePrimitive X.scale t x/s) = 1)
    (r : κ → ℝ) (ν : κ → Amb n) (hν : ∀ i, ‖ν i‖ = 1 ∧ ⟪x,ν i⟫_ℝ = 0)
    (hr₀ : ∀ i, 0 ≤ r i) (hr : ∑ i, r i = 1)
    (hB : ∑ i, r i • rankOne ℝ (ν i) (ν i) = complement A x) :
    let τ := weighted ρ
    let W := X.weight
    let v := X.scale
    let e := fun i => sphereBivector n x (ν i)
    let dV := scalePrimitiveGradient v t x
    let dv := gradS (v t) x
    x ∈ centralBand c C s v t →
      (⟪A x dV,dV⟫_ℝ+⟪A x dv,dv⟫_ℝ)/s+
        ∑ i, r i*(∫ l in Ioc t (cutoffTime t),
          movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x (e i)) ≤
      (1+97*C)*(∑ i, r i*(commonMovingTimeEnergyValue X h t x (e i)).1) := by
  let τ := weighted ρ
  let W := X.weight
  let v := X.scale
  let e := fun i => sphereBivector n x (ν i)
  let dV := scalePrimitiveGradient v t x
  let dv := gradS (v t) x
  let P := fun i => ‖lineComplement (e i) (sphereBivector n x dV)‖^2
  let Q := fun i => ‖lineComplement (e i) (sphereBivector n x dv)‖^2
  let J := fun i => ∫ l in Ioc t (cutoffTime t),
    movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x (e i)
  let I := fun i => commonPositiveTimeScore X t x (e i)
  let R := 96*(v t x-saturatedScale s X.U heatCutoff X.density t x)-(49/200:ℝ)*v t x
  change (x ∈ centralBand c C s v t) →
    (⟪A x dV,dV⟫_ℝ+⟪A x dv,dv⟫_ℝ)/s+∑ i, r i*J i ≤
      (1+97*C)*(∑ i, r i*(commonMovingTimeEnergyValue X h t x (e i)).1)
  intro hBand
  have hC := hc.trans_le hcc
  have hv := (X.temporal hs hx ht htU).1
  have hV := hPlateau hBand
  have hL := cutoffTime_ge ht ht₁
  have hL₀ : cutoffTime t ≤ 2*cutoffTime t := by linarith only [ht.trans_le hL]
  have hR : R ≤ 96*v t x := by
    have hD (l : ℝ) (hl : l ∈ Ioc 0 X.U) : 0 ≤ X.density l x :=
      (X.raw_eq_density hl ▸ (X.raw_pos hs hx hl)).le
    have htU' : t ≤ X.U := by linarith only [ht,htU]
    have hC := (scaleCeiling_pos hs ht).le
    have h : 0 ≤ saturatedScale s X.U heatCutoff X.density t x := by
      rw [saturatedScale,ite_eq_left htU']
      exact mul_nonneg hC (heatCutoff_nonneg (div_nonneg (mul_nonneg ht.le (hD t ⟨ht,htU'⟩)) hC))
    change 0 ≤ saturatedScale s X.U heatCutoff X.density t x at h
    dsimp only [R]
    linarith only [h,hv]
  have hSq (i : κ) : 0 ≤ I i ∧ Q i/s ≤ 96*C*I i := by
    have he := norm_sphereBivector hn hx (hν i).1 (hν i).2
    obtain ⟨hI,hR₀,h₂⟩ := actual_common_projected_time_score X hs ht hC
      hL hL₀ htU hCut hsmall hSmall hx he hBand.2
    change 0 ≤ I i at hI
    change Q i ≤ I i*R at h₂
    refine ⟨hI,(div_le_iff₀ hs).mpr ?_⟩
    have hh := mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul_of_nonneg_left hBand.2 (by norm_num))) hI
    exact (h₂.trans hh).trans_eq (by ring)
  have hPoint (i : κ) : (P i+Q i)/s+J i ≤
      (1+97*C)*(commonMovingTimeEnergyValue X h t x (e i)).1 := by
    have hP (i : κ) : P i/s ≤ C*(P i/v t x) := by
      apply (div_le_iff₀ hs).mpr
      calc
        _ = (P i/v t x)*v t x := (div_mul_cancel₀ _ hv.ne').symm
        _ ≤ (P i/v t x)*(C*s) := mul_le_mul_of_nonneg_left hBand.2
          (div_nonneg (sq_nonneg _) hv.le)
        _ = _ := by ring
    have hJ : J i ≤ I i := le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg _)) hv.le)
    have hFi : (commonMovingTimeEnergyValue X h t x (e i)).1 = I i+P i/v t x := by
      change h (scalePrimitive v t x/s)*(I i+P i/v t x) = _
      rw [hV,one_mul]
    rw [hFi,add_div]
    have hQI := (hSq i).2
    have hI₀ := (hSq i).1
    have hP₀ : 0 ≤ P i/v t x := div_nonneg (sq_nonneg _) hv.le
    nlinarith only [hP i,hQI,hI₀,hP₀,hJ,hC,mul_nonneg hC.le hI₀,mul_nonneg hC.le hP₀]
  have hV₀ : ⟪dV,x⟫_ℝ = 0 := scalePrimitiveGradient_tangent hn v t hx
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
    _ ≤ ∑ i, r i*((1+97*C)*(commonMovingTimeEnergyValue X h t x (e i)).1) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hPoint i) (hr₀ i))
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)

end YauGap.Geometry
