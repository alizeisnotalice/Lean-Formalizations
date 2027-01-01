module

public import Gap.Endpoint.PositivePrimitiveReal
public import Gap.Recovery.ActualPositiveWeakClosed

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery
open scoped ContDiff ENNReal InnerProductSpace

/-- The physical weak (M:39) estimate gives the precise small-time
power in (P:27). The same constant covers every individual heat
fraction (r≤h), with an independent second-marker regularization. -/
theorem marker_weak_angular_subtime {n : ℕ} (hn : 2 ≤ n)
    {ρ v : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {dv : Amb n → Amb n} (hv : VolumeHOne v dv) (hvm : Measurable v)
    {M s t r H δ C β E D : ℝ} (hM : 0 ≤ M) (hs : 0 < s)
    (ht : t ∈ Ioc 0 1) (hr : r ∈ Ioc 0 H) (hH : H ≤ 1)
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hδH : δ ≤ H^β)
    (hC : 0 < C) (hSmall : 2*C*H^β ≤ 1)
    (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hVb : ∀ x, ‖x‖ = Real.sqrt n → v x ∈ Icc 0 M)
    (hVJ : ∀ᵐ x ∂round n, positiveHeatPrimitive n (r*t) (fun y => ρ y*v y/s) x ≤
      ENNReal.ofReal (C*(r^β+δ)))
    (hF : Integrable (weakFisherDensity A v dv) (weighted ρ))
    (hDiv : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (weakChargeCurrent ρ A dv) Y)^2 ≤
        E*(∫ x,(r*t)⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n))
    (hCurl : let K := weakAnnulusNormalCurl (by omega : 0 < n) h (hv.1.toLp v) (hv.2.1.toLp dv)
      ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
        (roundRankThreePair n K Y)^2 ≤ D*
          (∫ x,(r*t)⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) :
    s⁻¹*RoundNormal.angularI n (by omega : 0 < n) ρ A (r*t)
      (v ∘ radial n) (v ∘ radial n) ≤
        perturbationDefectBudget s (normalDefect ρ A v) (2*E) (2*D)+
        (2*perturbationFisherConstant*Real.sqrt (2*C))*H^(β/2)*
          ((∫ x,v x ∂weighted ρ)+(∫ x,weakFisherDensity A v dv x ∂weighted ρ)) := by
  let q := C*(r^β+δ)
  let l := r*t
  let J := (∫ x,v x ∂weighted ρ)+(∫ x,weakFisherDensity A v dv x ∂weighted ρ)
  have hn₀ : 0 < n := by omega
  have hl : 0 < l := mul_pos hr.1 ht.1
  have hl₁ : l ≤ 1 := (mul_le_of_le_one_left ht.1.le (hr.2.trans hH)).trans ht.2
  have hq : 0 < q := mul_pos hC (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hr.1 _) hδ)
  have hR := Real.rpow_le_rpow hr.1.le hr.2 hβ.le
  have hQ : q ≤ 2*C*H^β := by
    unfold q
    exact (mul_le_mul_of_nonneg_left (add_le_add hR hδH) hC.le).trans_eq (by ring)
  have hρv : ∀ᵐ x ∂round n, 0 ≤ ρ x*v x := (round_support n).mono fun x hx =>
    mul_nonneg (h.2.2.2 x hx).1.le (hVb x hx).1
  have hReal : ∀ᵐ x ∂round n, roundHeatPrimitive n l (ρ*v) x ≤ s*q := by
    filter_upwards [round_support n,hVJ] with x hx hJ
    have he : (ρ*v) = s • (fun y => ρ y*v y/s) := by
      funext y
      change ρ y*v y = s*(ρ y*v y/s)
      field_simp [hs.ne']
    have hw : positiveHeatPrimitive n l (ρ*v) x ≤ ENNReal.ofReal (s*q) := by
      rw [he,positiveHeatPrimitive_smul n hs.le,ENNReal.ofReal_mul hs.le]
      exact mul_le_mul' le_rfl hJ
    exact real_primitive_le_of_positive_heat hn₀ hρv hl (mul_nonneg hs.le hq.le) hx hw
  have hJ₀ : 0 ≤ J := add_nonneg
    (integral_nonneg_of_ae ((h.2.2.1.2.1).mono fun x hx => (hVb x hx).1))
    (integral_nonneg_of_ae (by
      filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1] with x hx hA
      exact div_nonneg (hA.2.2.1 _) ((hVb x hx).1)))
  have ha := actual_positive_angular_perturbation_weak hn h hv hvm hM hs hl hl₁ hq (hQ.trans hSmall)
    hE hD hVb hReal hF hDiv hCurl
  apply ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right _ hJ₀))
  have hq₂ : Real.sqrt (2*C*H^β) = Real.sqrt (2*C)*H^(β/2) := by
    rw [Real.sqrt_mul (mul_nonneg (by norm_num) hC.le),Real.sqrt_eq_rpow (H^β),
      ← Real.rpow_mul (hr.1.le.trans hr.2)]
    congr 2
    ring
  exact ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (by
    exact mul_nonneg (by norm_num) perturbationFisherConstant_nonneg)).trans_eq
      (by rw [hq₂]; ring))

end YauGap.Endpoint
