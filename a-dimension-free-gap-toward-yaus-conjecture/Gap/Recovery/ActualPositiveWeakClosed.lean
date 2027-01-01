module

public import Gap.Recovery.ActualPositiveWeak
public import Gap.Recovery.PerturbationScaling
public import Gap.Recovery.VolumeHOneZeroSet
public import Gap.Recovery.AnnulusChargeLinearity

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
/-- The actual single-time positive perturbation estimate on bounded
physical (H^1) data, including (q=1). The curvature tensor is the
weak spherical curl of the true normal charge tensor. -/
theorem actual_positive_angular_perturbation_weak {n : ℕ} (hn : 2 ≤ n)
    {ρ v : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {dv : Amb n → Amb n} (hv : VolumeHOne v dv) (hvm : Measurable v)
    {M s l q E H : ℝ} (hM : 0 ≤ M) (hs : 0 < s) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hq : 0 < q) (hq₁ : q ≤ 1) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hVb : ∀ x, ‖x‖ = Real.sqrt n → v x ∈ Icc 0 M)
    (hVJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*v) x ≤ s*q)
    (hF : Integrable (weakFisherDensity A v dv) (weighted ρ))
    (hDiv : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (weakChargeCurrent ρ A dv) Y)^2 ≤
        E*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n))
    (hCurl : let K := weakAnnulusNormalCurl (by omega : 0 < n) h (hv.1.toLp v) (hv.2.1.toLp dv)
      ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
        (roundRankThreePair n K Y)^2 ≤ H*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) :
    s⁻¹*RoundNormal.angularI n (by omega : 0 < n) ρ A l (v ∘ radial n) (v ∘ radial n) ≤
      perturbationDefectBudget s (normalDefect ρ A v) (2*E) (2*H)+2*perturbationFisherConstant*Real.sqrt q*
        ((∫ x,v x ∂weighted ρ)+(∫ x,weakFisherDensity A v dv x ∂weighted ρ)) := by
  let hn₀ : 0 < n := by omega
  obtain ⟨D⟩ := exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
  let F := weakFisherDensity A v dv
  have hZ : ∀ᵐ x ∂weighted ρ, v x = 0 → dv x = 0 :=
    (Measure.absolutelyContinuous_of_le_smul D.weighted_le).ae_le
      (volumeHOne_gradient_zero_on_value_zero hn₀ hv hvm)
  have hF₀ : 0 ≤ᵐ[weighted ρ] F := by
    filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1] with x hx hA
    exact div_nonneg (hA.2.2.1 _) (hVb x hx).1
  have hFi : ∀ᵐ x ∂weighted ρ, ⟪A x (dv x),dv x⟫_ℝ ≤ v x*F x := by
    filter_upwards [hZ] with x hx
    by_cases he : v x = 0
    · rw [hx he,map_zero,inner_zero_left,he,zero_mul]
    · change ⟪A x (dv x),dv x⟫_ℝ ≤ v x*(⟪A x (dv x),dv x⟫_ℝ/v x)
      exact le_of_eq (by field_simp [he])
  let a : ℝ := 1/2
  have ha : 0 < a := by norm_num [a]
  have ha₂ : a^2 = 1/4 := by norm_num [a]
  have hv' := volumeHOne_smul a hv
  have hVb' (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : (a • v) x ∈ Icc 0 (a*M) :=
    ⟨mul_nonneg ha.le (hVb x hx).1,mul_le_mul_of_nonneg_left (hVb x hx).2 ha.le⟩
  have hVJ' : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*(a • v)) x ≤ s*(a*q) := by
    have he : ρ*(a • v) = a • (ρ*v) := by
      funext x
      change ρ x*(a*v x) = a*(ρ x*v x)
      ring
    filter_upwards [hVJ] with x hx
    rw [he,round_heat_primitive_smul]
    exact (mul_le_mul_of_nonneg_left hx ha.le).trans_eq (by ring)
  have hFi' : ∀ᵐ x ∂weighted ρ, ⟪A x ((a • dv) x),(a • dv) x⟫_ℝ ≤ (a • v) x*(a • F) x := by
    filter_upwards [hFi] with x hx
    change ⟪A x (a • dv x),a • dv x⟫_ℝ ≤ (a*v x)*(a*F x)
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two]
    exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans_eq (by ring)
  have hDiv' (Y : Amb n → Amb n) (hY : ContDiff ℝ ∞ Y)
      (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
      (roundVectorPair n (weakChargeCurrent ρ A (a • dv)) Y)^2 ≤
        (a^2*E)*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n) := by
    rw [weakChargeCurrent_smul,roundVectorPair_smul_left,mul_pow]
    exact (mul_le_mul_of_nonneg_left (hDiv Y hY hTan) (sq_nonneg _)).trans_eq (by ring)
  let K := weakAnnulusNormalCurl hn₀ h (hv.1.toLp v) (hv.2.1.toLp dv)
  let K' := weakAnnulusNormalCurl hn₀ h (hv'.1.toLp (a • v)) (hv'.2.1.toLp (a • dv))
  have hK : K' = a • K := by
    unfold K' K
    rw [weakNormalCharge_smul_toLp hv.1,weakNormalCharge_smul_toLp hv.2.1,weakAnnulusNormalCurl_smul]
  have hCurl' (Y : Amb n → RankThree n) (hY : ContDiff ℝ ∞ Y) (hTan : TangentRankThree Y) :
      (roundRankThreePair n K' Y)^2 ≤ (a^2*H)*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n) := by
    rw [hK,roundRankThreePair_lp_smul_left,mul_pow]
    exact (mul_le_mul_of_nonneg_left (hCurl Y hY hTan) (sq_nonneg _)).trans_eq (by ring)
  have hAq : a*q < 1 := by dsimp [a]; linarith only [hq₁]
  have hResult := actual_positive_angular_perturbation_weak_open hn h hv'
    (measurable_const.smul hvm) (mul_nonneg ha.le hM) hs hl hl₁ (mul_pos ha hq) hAq
    (mul_nonneg (sq_nonneg a) hE) (mul_nonneg (sq_nonneg a) hH) hVb' hVJ'
    (show Integrable (a • F) (weighted ρ) from hF.const_mul a)
    (hF₀.mono fun _ hx => mul_nonneg ha.le hx) hFi' hDiv' hCurl'
  let J := (∫ x,v x ∂weighted ρ)+(∫ x,F x ∂weighted ρ)
  have hJ : 0 ≤ J := add_nonneg
    (integral_nonneg_of_ae (h.2.2.1.2.1.mono fun x hx => (hVb x hx).1)) (integral_nonneg_of_ae hF₀)
  have hJ' : (∫ x,(a • v) x ∂weighted ρ)+(∫ x,(a • F) x ∂weighted ρ) = a*J := by
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,J]
    ring
  have hh : perturbationDefectBudget s (a^2*normalDefect ρ A v) (2*(a^2*E)) (2*(a^2*H)) =
      a^2*perturbationDefectBudget s (normalDefect ρ A v) (2*E) (2*H) := by
    unfold perturbationDefectBudget
    ring
  rw [normalAngular_smul,normalDefect_smul,hh,hJ'] at hResult
  have hS : Real.sqrt (a*q) ≤ Real.sqrt q := Real.sqrt_le_sqrt (mul_le_of_le_one_left hq.le (by norm_num [a]))
  have hFconst := perturbationFisherConstant_nonneg
  have hComp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hFconst) (mul_nonneg ha.le hJ)
  have hR := hResult.trans (add_le_add le_rfl hComp)
  rw [ha₂] at hR
  dsimp [a] at hR
  linarith only [hR]

end YauGap.Recovery
