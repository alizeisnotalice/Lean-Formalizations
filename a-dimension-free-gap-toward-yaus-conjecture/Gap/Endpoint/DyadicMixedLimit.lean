module

public import Gap.Endpoint.DyadicMixedForms

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Mixed Moving Geometry Selection
open scoped ENNReal Topology InnerProductSpace

/-- At each fixed approximation order the physical angular form has a
vanishing stress pairing if its scaled volume budget is bounded by
the shrinking time horizon. The two other norms may have any
fixed-order bounded constant. -/
theorem selected_dyadic_mixed_limits (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (indices : ℕ → Finset ℕ)
    (T : ℕ → ℝ) (hT : Tendsto T atTop (𝓝 0)) (hT₁ : ∀ i, T i ≤ 1)
    (F : ∀ i, DyadicExteriorFamily (I i).dim (indices i) (T i))
    (S : ∀ i, Set (Amb (I i).dim × (ℕ × ℝ))) (hS : ∀ i, MeasurableSet (S i))
    {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hO : ∀ i, ∀ᵐ x ∂round (I i).dim,
      dyadicLogTime (indices i) (T i) {t | (x,t) ∈ S i} ≤ ENNReal.ofReal L)
    (hFS : ∀ i, ∀ᵐ z ∂(round (I i).dim).prod (dyadicLogTime (indices i) (T i)),
      z ∉ S i → (F i).form z=0)
    (hDS : ∀ i, ∀ᵐ z ∂(round (I i).dim).prod (dyadicLogTime (indices i) (T i)),
      z ∉ S i → (F i).derivative z=0)
    (hV : ∀ i, r.s i*(∫ z,‖(F i).form z‖^2 ∂(round (I i).dim).prod
      (dyadicLogTime (indices i) (T i))) ≤ K*T i)
    (hD : ∀ i, r.s i*(∫ z,‖(F i).derivative z‖^2 ∂(round (I i).dim).prod
      (dyadicLogTime (indices i) (T i))) ≤ K)
    (hA : ∀ i, (∫ z,⟪(I i).A z.1 ((F i).form z),(F i).form z⟫_ℝ
      ∂(weighted (I i).ρ).prod (dyadicLogTime (indices i) (T i))) ≤ K) :
    Tendsto (fun i => ∑ j ∈ indices i,∫ t,mixedStressPair (weighted (I i).ρ) (I i).A (r.a i)
      ((F i).formSlice (j,t)) ∂logTime (T i)) atTop (𝓝 0) ∧
    Tendsto (fun i => (r.s i/2)*(∑ j ∈ indices i,∫ t,mixedRoundPair (r.a i)
      ((F i).formSlice (j,t)) ∂logTime (T i))) atTop (𝓝 0) := by
  choose q d hG hVol hExt hStress hSrc hR using fun i =>
    dyadic_mixed_forms (I i).pair (r.smooth i).2.1 (F i) (S i) (hS i) hL (hO i) (hFS i) (hDS i)
  have hVol' (i : ℕ) : r.s i*‖q i‖^2 ≤ L*K*T i := by
    calc
      _ ≤ r.s i*(L*(∫ z,‖(F i).form z‖^2 ∂(round (I i).dim).prod
          (dyadicLogTime (indices i) (T i)))) :=
        mul_le_mul_of_nonneg_left (hVol i) (r.scale_pos i).le
      _ = L*(r.s i*(∫ z,‖(F i).form z‖^2 ∂(round (I i).dim).prod
          (dyadicLogTime (indices i) (T i)))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hV i) hL).trans_eq (by ring)
  have hExt' (i : ℕ) : r.s i*‖d i‖^2 ≤ L*K := by
    calc
      _ ≤ r.s i*(L*(∫ z,‖(F i).derivative z‖^2 ∂(round (I i).dim).prod
          (dyadicLogTime (indices i) (T i)))) :=
        mul_le_mul_of_nonneg_left (hExt i) (r.scale_pos i).le
      _ = L*(r.s i*(∫ z,‖(F i).derivative z‖^2 ∂(round (I i).dim).prod
          (dyadicLogTime (indices i) (T i)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hD i) hL
  have hBound (i : ℕ) : bound (I i).ρ (I i).A (r.s i) (q i) (d i) ≤
      2*Real.sqrt (L*K)+Real.sqrt (L*K/2) := by
    have hs := (r.scale_pos i).le
    have he : Real.sqrt (r.s i)*‖q i‖ = Real.sqrt (r.s i*‖q i‖^2) := by
      rw [Real.sqrt_mul hs,Real.sqrt_sq (norm_nonneg _)]
    rw [bound,mul_add,dNorm,he,← Real.sqrt_mul hs,show r.s i*(1/2*‖d i‖^2)=r.s i*‖d i‖^2/2 by ring]
    have h₁ := Real.sqrt_le_sqrt ((hStress i).trans (mul_le_mul_of_nonneg_left (hA i) hL))
    have h₂ := Real.sqrt_le_sqrt ((hVol' i).trans
      (by simpa using mul_le_mul_of_nonneg_left (hT₁ i) (mul_nonneg hL hK)))
    have h₃ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hExt' i) (by norm_num : (0:ℝ)≤2))
    linarith only [h₁,h₂,h₃]
  have hSmall : Tendsto (fun i => r.s i*‖q i‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun i => mul_nonneg (r.scale_pos i).le (sq_nonneg _)) hVol'
      (by simpa only [mul_zero] using hT.const_mul (L*K))
  have hRound := selected_small_volume_mixed_round I r q hSmall
  have hDiff := common_limit r q d hG hBound
  refine ⟨?_,?_⟩
  · have hSum := hDiff.add hRound
    simpa only [sub_add_cancel,hSrc,zero_add] using hSum
  · simpa only [hR] using hRound

end YauGap.Endpoint
