module

public import Gap.Recovery.AngularHighEnergy
public import Gap.Geometry.RankThreeTimeDual
public import Gap.Geometry.RankThreeCurlNorm

/-! # The single-time angular estimate for real smooth charges -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem round_rankThree_integrated_heat_dual (hn : 0 < n) {t l E : ℝ}
    (ht : 0 < t) (htl : t ≤ l) (hE : 0 ≤ E)
    {R : Amb n → RankThree n} (hR : ContDiff ℝ ∞ R) (hTan : TangentRankThree R)
    (hDual : ∀ W : Amb n → RankThree n, ContDiff ℝ ∞ W → TangentRankThree W →
      (roundRankThreePair n R W)^2 ≤ E*(∫ x,l⁻¹*‖W x‖^2+rankThreeGradientSq W x ∂round n)) :
    (∫ r in 0..t, ∫ x,‖rankThreeRotationHeat hn (Real.toNNReal r) R x‖^2 ∂round n) ≤ (3/2)*E := by
  let W := rankThreeHeatPrimitive hn t R
  let B := ∫ r in 0..t, ∫ x,‖rankThreeRotationHeat hn (Real.toNNReal r) R x‖^2 ∂round n
  have hl : 0 < l := ht.trans_le htl
  have hW := rankThreeHeatPrimitive_contDiff hn ht.le hR
  have hWT := rankThreeHeatPrimitive_tangent hn (t := t) hR hTan
  have hPair : roundRankThreePair n R W = B := rankThreeHeatPrimitive_pair hn ht.le hR
  have hMass : (∫ x,‖W x‖^2 ∂round n) ≤ t*B := rankThreeHeatPrimitive_mass hn ht hR
  have hGrad : (∫ x,rankThreeGradientSq W x ∂round n) ≤ (1/2)*B :=
    rankThreeHeatPrimitive_gradient hn ht.le hR hTan
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg ht.le fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hMass' : l⁻¹*(∫ x,‖W x‖^2 ∂round n) ≤ B := by
    apply le_of_mul_le_mul_left _ hl
    rw [← mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]
    exact hMass.trans (mul_le_mul_of_nonneg_right htl hB)
  have hV := isotropic_round_stress hn
  have hi : Integrable (fun x => l⁻¹*‖W x‖^2) (round n) :=
    (hV.integrable (hW.continuous.norm.pow 2)).const_mul _
  have hj : Integrable (rankThreeGradientSq W) (round n) := hV.integrable (rankThreeGradientSq_continuous hW)
  have h := hDual W hW hWT
  rw [hPair,integral_add hi hj,integral_const_mul] at h
  have hBnd : B^2 ≤ (3/2)*E*B :=
    h.trans ((mul_le_mul_of_nonneg_left (add_le_add hMass' hGrad) hE).trans_eq (by ring))
  change B ≤ (3/2)*E
  by_contra! hnot
  have hp : 0 < B := lt_of_le_of_lt (by positivity) hnot
  nlinarith only [hBnd,mul_pos (sub_pos.mpr hnot) hp]

theorem mixedEnergy_smul_right_actual {ρ f g : Amb n → ℝ} {A : Amb n → End n} (a : ℝ) :
    mixedEnergy (weighted ρ) A f (a • g) = a*mixedEnergy (weighted ρ) A f g := by
  unfold mixedEnergy
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [gradient,fderiv_const_smul_field,Pi.smul_apply,map_smul,real_inner_smul_right]

/-- The physical single-time angular estimate (M:38) for real, smooth
charges. The two input costs are the square dual budgets of the printed
first-order sources. -/
theorem actual_singleTimeAngular_real (hn : 2 ≤ n)
    {ρ V G : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (hG : ContDiff ℝ ∞ G)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ V x)
    {s C l q E H : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hq : 0 ≤ q) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hDom : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → |G x| ≤ C*V x)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q)
    (hDiv : ∀ W : Amb n → Amb n, ContDiff ℝ ∞ W →
      (∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪W x,x⟫_ℝ = 0) →
      (roundVectorPair n (fun x => ρ x • A x (gradS G x)) W)^2 ≤
        E*(∫ x,l⁻¹*‖W x‖^2+hsSq (covD W x) ∂round n))
    (hCurl : ∀ W : Amb n → RankThree n, ContDiff ℝ ∞ W → TangentRankThree W →
      (roundRankThreePair n (roundCurlRankThree (roundChargeTensor ρ A G)) W)^2 ≤
        H*(∫ x,l⁻¹*‖W x‖^2+rankThreeGradientSq W x ∂round n)) :
    ∃ U : Amb n → ℝ, ContDiff ℝ ∞ U ∧
      (∀ x, ‖x‖ = Real.sqrt n → U x =
        s⁻¹*Endpoint.roundHeatPrimitive n l (fun y => ρ y*G y) x) ∧
      |s⁻¹*chargeAngularAt (by omega : 0 < n) (Real.toNNReal l) ρ A G +
        2*mixedEnergy (weighted ρ) A G U| ≤
      s⁻¹*(normalDefect ρ A G+12*E+6*H) +
        (1+180/(1-Real.exp (-1)))*C^2*q*(∫ x,V x ∂weighted ρ) := by
  have hn₀ : 0 < n := by omega
  let P := roundChargeTensor ρ A G
  have hP : ContDiff ℝ ∞ P := (h.1.mul hG).smul (contDiff_proj.sub h.2.1)
  let R := roundCurlRankThree P
  have hR : ContDiff ℝ ∞ R := roundCurlRankThree_contDiff hP
  have hRT : TangentRankThree R := roundCurlRankThree_tangent hn₀ P
  have hCurlHeat := round_rankThree_integrated_heat_dual hn₀ (half_pos hl) (by linarith only [hl]) hH hR hRT hCurl
  have hEq (v : ℝ) (x : Amb n) :
      ‖rankThreeRotationHeat hn₀ (Real.toNNReal v) R x‖^2 =
        2*roundTensorHalfCurlSq (tensorRotationHeat hn₀ (Real.toNNReal v) P) x := by
    rw [← roundCurlRankThree_rotationHeat hn₀ _ hP,roundCurlRankThree_normSq]
  simp only [hEq,integral_const_mul,intervalIntegral.integral_const_mul] at hCurlHeat
  have hNormCurl : (∫ r in 0..l/2,∫ x, roundTensorHalfCurlSq
      (tensorRotationHeat hn₀ (Real.toNNReal r) P) x ∂round n) ≤ (3/4)*H := by
    linarith only [hCurlHeat]
  obtain ⟨J,hJ,hJRep,hj⟩ := round_angular_energy_of_charge_curl_time hn h hV hG hVpos
    hC hl hl₁ (mul_nonneg hs.le hq) hE hDom hFirst hDiv hNormCurl
  have hU : ContDiff ℝ ∞ (s⁻¹ • J) := by
    change ContDiff ℝ ∞ (fun x => (s⁻¹ : ℝ) • J x)
    exact hJ.const_smul s⁻¹
  refine ⟨s⁻¹ • J,hU,fun x hx => ?_,?_⟩
  · change s⁻¹*J x = _
    rw [hJRep x hx]
  rw [mixedEnergy_smul_right_actual,
    show s⁻¹*chargeAngularAt hn₀ (Real.toNNReal l) ρ A G +
      2*(s⁻¹*mixedEnergy (weighted ρ) A G J) =
      s⁻¹*(chargeAngularAt hn₀ (Real.toNNReal l) ρ A G + 2*mixedEnergy (weighted ρ) A G J) by ring,
    abs_mul,abs_of_nonneg (inv_nonneg.mpr hs.le)]
  refine (mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hs.le)).trans_eq ?_
  field_simp [hs.ne']
  ring

end YauGap.Recovery
