module

public import Gap.Recovery.AngularHessianHeat
public import Gap.Recovery.AngularScalarTerms
public import Gap.Angular.TensorHeatDissipationActual

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval

variable {n : ℕ}

theorem round_tensor_heat_dissipation_nonneg (hn : 0 < n) {T : Amb n → End n}
    (hT : ContDiff ℝ ∞ T) (hTan : TangentRoundTensor T)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,T x v⟫_ℝ = ⟪v,T x u⟫_ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ roundTensorPair n T T - roundTensorPair n T (tensorRotationHeat hn (Real.toNNReal t) T) := by
  let Q := fun r : ℝ => tensorRotationHeat hn (Real.toNNReal r) T
  let K := fun r : ℝ => roundTensorPair n (Q r) (tensorCasimirField (Q r))
  have hK (r : ℝ) : K r ≤ 0 := by
    have hQt := tensorRotationHeat_tangent hn (Real.toNNReal r) hT.continuous hTan hSym
    have hQs (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :=
      tensorRotationHeat_symmetric hn (Real.toNNReal r) hT.continuous hx hSym
    change roundTensorPair n (Q r) (tensorCasimirField (Q r)) ≤ 0
    rw [tensorCasimir_pair_round hn (tensorRotationHeat_contDiff hn _ hT) hQt hQs]
    have hg : 0 ≤ ∫ x,roundTensorCovEnergy (Q r) x ∂round n :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc : 0 ≤ ∫ x,tensorCurvatureEnergy (Q r) x ∂round n :=
      integral_nonneg_of_ae ((round_support n).mono fun x hx => tensorCurvatureEnergy_nonneg hn hQt hx)
    linarith only [hg,hc]
  have hk : (∫ r in 0..t/2,K r) ≤ 0 := by
    rw [intervalIntegral.integral_of_le (div_nonneg ht (by norm_num))]
    exact integral_nonpos hK
  have ht2 : 0 ≤ t/2 := div_nonneg ht (by norm_num)
  have hi := tensorHeat_pair_time_identity hn hT hTan hSym ht2
  change (∫ x,hsSq (Q (t/2) x) ∂round n)-(∫ x,hsSq (T x) ∂round n) = 2*∫ r in 0..t/2,K r at hi
  have hHalf : (∫ x, hsSq (Q (t/2) x) ∂round n) = roundTensorPair n T (Q t) :=
    tensorHeatPair_halftime hn hT.continuous hSym ht
  have hZero : (∫ x, hsSq (T x) ∂round n) = roundTensorPair n T T :=
    by simp only [roundTensorPair,real_inner_self_eq_norm_sq,hsSq]
  rw [hHalf,hZero] at hi
  linarith only [hi,hk]

variable {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem angularChargeCorrected_symm (hn : 0 < n) (h : SmoothPair ρ A)
    {G u : Amb n → ℝ} (hu : ContDiff ℝ ∞ u) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (a b : Amb n) :
    ⟪a,angularChargeCorrected ρ A G u x b⟫_ℝ = ⟪b,angularChargeCorrected ρ A G u x a⟫_ℝ := by
  have he : angularChargeCorrected ρ A G u x = correctedTensor ρ A 1 u G x := by
    simp only [angularChargeCorrected,correctedTensor,roundChargeTensor,one_smul,Pi.add_apply]
  rw [he,← correctedTensor_symmetric_for_twoStress hn h hu 1 hx b a,real_inner_comm]

theorem angularChargeCorrected_tangent (hn : 0 < n) (h : SmoothPair ρ A)
    (G u : Amb n → ℝ) : TangentRoundTensor (angularChargeCorrected ρ A G u) := by
  intro x hx
  have hA := (h.2.2.2 x hx).2.1
  have hH : (hessS u x) x = 0 := by
    change proj x ((fderiv ℝ (gradS u) x) (proj x x)) = 0
    rw [proj_position_zero hn hx,map_zero,map_zero]
  have hC : complement A x x = 0 := by
    change proj x x-A x x = 0
    rw [proj_position_zero hn hx,hA.1,sub_zero]
  constructor
  · change (hessS u x) x + (ρ x*G x) • complement A x x = 0
    rw [hH,hC,smul_zero,zero_add]
  · intro w
    change ⟪(hessS u x) w+(ρ x*G x) • complement A x w,x⟫_ℝ = 0
    rw [inner_add_left,real_inner_smul_left]
    have ht : ⟪(hessS u x) w,x⟫_ℝ = 0 := proj_tangent hn hx _
    have hc : ⟪complement A x w,x⟫_ℝ = 0 := by
      change ⟪proj x w - A x w,x⟫_ℝ = 0
      rw [inner_sub_left,proj_tangent hn hx,hA.2.1 w x,hA.1,inner_zero_right,sub_zero]
    rw [ht,hc,mul_zero,zero_add]

private theorem corrected_heat_curl_integral (hn : 0 < n)
    (h : SmoothPair ρ A) {G u : Amb n → ℝ} (hG : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ u)
    {t : ℝ} (ht : 0 ≤ t) :
    let Q := fun r V => tensorRotationHeat hn (Real.toNNReal r) V
    (∫ r in 0..t,∫ x,roundTensorHalfCurlSq (Q r (angularChargeCorrected ρ A G u)) x ∂round n) ≤
      2*((∫ r in 0..t,∫ x,roundTensorHalfCurlSq (Q r (hessS u)) x ∂round n)+
        (∫ r in 0..t,∫ x,roundTensorHalfCurlSq (Q r (roundChargeTensor ρ A G)) x ∂round n)) := by
  let Q := fun r V => tensorRotationHeat hn (Real.toNNReal r) V
  let U := hessS u
  let P := roundChargeTensor ρ A G
  let Z := angularChargeCorrected ρ A G u
  have hU : ContDiff ℝ ∞ U := contDiff_covD (contDiff_gradS hu)
  have hP : ContDiff ℝ ∞ P := (h.1.mul hG).smul (contDiff_proj.sub h.2.1)
  have hZ : ContDiff ℝ ∞ Z := angularChargeCorrected_contDiff h hG hu
  let F := fun V r => ∫ x,roundTensorHalfCurlSq (Q r V) x ∂round n
  have hF (V : Amb n → End n) (hV : ContDiff ℝ ∞ V) : Continuous (F V) :=
    (Smoothing.round_param n).continuous_integral (f := fun r x => roundTensorHalfCurlSq (Q r V) x)
      (tensorRotationHeat_halfCurl_joint_continuous hn hV)
  have hPt (r : ℝ) : F Z r ≤ 2*(F U r+F P r) := by
    have hEq : Q r Z = Q r U + Q r P := tensorRotationHeat_add_fields hn _ hU.continuous hP.continuous
    have hU' : ContDiff ℝ ∞ (Q r U) := tensorRotationHeat_contDiff hn _ hU
    have hP' : ContDiff ℝ ∞ (Q r P) := tensorRotationHeat_contDiff hn _ hP
    have hVol := isotropic_round_stress hn
    have i (V : Amb n → End n) (hV : ContDiff ℝ ∞ V) :
        Integrable (roundTensorHalfCurlSq (Q r V)) (round n) :=
      hVol.integrable (continuous_roundTensorHalfCurlSq (tensorRotationHeat_contDiff hn _ hV))
    unfold F
    rw [← integral_add (i U hU) (i P hP),← integral_const_mul]
    apply integral_mono (i Z hZ) (((i U hU).add (i P hP)).const_mul 2)
    intro x
    change roundTensorHalfCurlSq (Q r Z) x ≤ 2*(roundTensorHalfCurlSq (Q r U) x+roundTensorHalfCurlSq (Q r P) x)
    rw [hEq]
    exact roundTensorHalfCurlSq_add_le hU' hP' x
  have hI := intervalIntegral.integral_mono_on (μ := volume) ht ((hF Z hZ).intervalIntegrable 0 t)
    ((((hF U hU).add (hF P hP)).const_mul 2).intervalIntegrable 0 t) (fun r _ => hPt r)
  change (∫ r in 0..t,F Z r) ≤ ∫ r in 0..t,2*(F U r+F P r) at hI
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((hF U hU).intervalIntegrable 0 t)
    ((hF P hP).intervalIntegrable 0 t)] at hI
  exact hI

/-- The angular energy reduction with the exact remaining integrated curl
budget on the original normal charge. All other terms are controlled by
the actual single-time positive majorant and the first-order stress cost. -/
theorem round_angular_energy_of_charge_curl_time (hn : 2 ≤ n) (h : SmoothPair ρ A)
    {V G : Amb n → ℝ} (hV : Continuous V) (hG : ContDiff ℝ ∞ G)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ V x)
    {C l B E J : ℝ} (hC : 0 ≤ C) (hl : 0 < l) (hl₁ : l ≤ 1) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hDom : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → |G x| ≤ C*V x)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ B)
    (hDual : ∀ W : Amb n → Amb n, ContDiff ℝ ∞ W →
      (∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪W x,x⟫_ℝ = 0) →
      (roundVectorPair n (fun x => ρ x • A x (gradS G x)) W)^2 ≤
        E*(∫ x,l⁻¹*‖W x‖^2+hsSq (covD W x) ∂round n))
    (hCurl : (∫ r in 0..l/2,∫ x,
      roundTensorHalfCurlSq (tensorRotationHeat (by omega : 0 < n) (Real.toNNReal r)
        (roundChargeTensor ρ A G)) x ∂round n) ≤ J) :
    ∃ U : Amb n → ℝ, ContDiff ℝ ∞ U ∧
      (∀ x, ‖x‖ = Real.sqrt n → U x = Endpoint.roundHeatPrimitive n l (fun y => ρ y*G y) x) ∧
      |chargeAngularAt (by omega : 0 < n) (Real.toNNReal l) ρ A G +
        2*mixedEnergy (weighted ρ) A G U| ≤
      normalDefect ρ A G + 12*E+8*J+
        (1+180/(1-Real.exp (-1)))*C^2*B*(∫ x,V x ∂weighted ρ) := by
  have hn₀ : 0 < n := by omega
  obtain ⟨u,hu,hm,hPoisson,hId⟩ := lemma63_angular_energy hn₀ h hG
  obtain ⟨hUeq,hId⟩ := hId l hl
  let U := fun x => u x - scalarRotationHeat hn₀ (Real.toNNReal l) u x + l*(∫ y,G y ∂weighted ρ)
  refine ⟨U,(hu.sub (scalarRotationHeat_contDiff hn₀ _ hu)).add contDiff_const,hUeq,?_⟩
  let Z := angularChargeCorrected ρ A G u
  let Q := fun r V => tensorRotationHeat hn₀ (Real.toNNReal r) V
  let M := C^2*B*(∫ x,V x ∂weighted ρ)
  let D := (3*C^2*(∫ x,V x ∂weighted ρ)*B)/(1-Real.exp (-1))
  let H := roundTensorPair n Z Z - roundTensorPair n Z (Q l Z)
  let S := (∫ x,G x*Endpoint.roundHeatPrimitive n l (fun y => ρ y*G y) x ∂weighted ρ) -
    l*(∫ x,G x ∂weighted ρ)^2
  have hD : 0 ≤ D := by
    have hm : 0 ≤ ∫ x,V x ∂weighted ρ := integral_nonneg_of_ae (h.2.2.1.2.1.mono hVpos)
    have hd : 0 ≤ 1-Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    dsimp only [D]
    positivity
  have hZ : ContDiff ℝ ∞ Z := angularChargeCorrected_contDiff h hG hu
  have hZt := angularChargeCorrected_tangent hn₀ h G u
  have hZs (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (a b : Amb n) :=
    angularChargeCorrected_symm hn₀ h (G := G) hu hx a b
  have hH₀ : 0 ≤ H := round_tensor_heat_dissipation_nonneg hn₀ hZ hZt hZs hl.le
  have hDiverg := angularChargeCorrected_div_heat_dual hn h hV hG hu hVpos hC hl hl₁ hB
    (half_pos hl) (by linarith only [hl]) hE hDom hFirst hPoisson hDual
  have hHessDual (W : Amb n → Amb n) (hW : ContDiff ℝ ∞ W)
      (hWT : ∀ x, ‖x‖ = Real.sqrt n → ⟪W x,x⟫_ℝ = 0) :
      (roundVectorPair n (gradS u) W)^2 ≤
        D*(∫ x,(l/2)⁻¹*‖W x‖^2+hsSq (covD W x) ∂round n) := by
    refine (round_charge_gradient_dual_of_positive_heat hn h hV hG.continuous hu
      hVpos hC hl hl₁ hB hDom hFirst hPoisson hW hWT).trans (mul_le_mul_of_nonneg_left ?_ hD)
    have hVol := isotropic_round_stress hn₀
    have hc := continuous_hsSq.comp (contDiff_covD hW).continuous
    have hi (r : ℝ) : Integrable (fun x => r⁻¹*‖W x‖^2+hsSq (covD W x)) (round n) :=
      hVol.integrable (((hW.continuous.norm.pow 2).const_mul _).add hc)
    apply integral_mono (hi l) (hi (l/2))
    intro x
    exact add_le_add (mul_le_mul_of_nonneg_right
      (inv_anti₀ (half_pos hl) (by linarith only [hl])) (sq_nonneg (‖W x‖))) le_rfl
  have hCurlHess := round_heat_hessS_halfCurlSq_dual hn₀ hu (half_pos hl) hD hHessDual
  have hl2 : 0 ≤ l/2 := div_nonneg hl.le (by norm_num)
  have hCurlAll := corrected_heat_curl_integral hn₀ h hG hu hl2
  have hForm := round_tensor_heat_dissipation hn₀ hZ hZt hZs hl
  change H ≤ 4*∫ r in 0..l/2,
    (∫ x,roundTensorHalfCurlSq (Q r Z) x ∂round n)+(∫ x,‖divTensor (Q r Z) x‖^2 ∂round n) at hForm
  have hCint : IntervalIntegrable (fun r => ∫ x,roundTensorHalfCurlSq (Q r Z) x ∂round n) volume 0 (l/2) :=
    jointIntervalIntegrable_round_time hl2
      ((tensorRotationHeat_halfCurl_joint_continuous hn₀ hZ).comp continuous_swap)
  have hDint : IntervalIntegrable (fun r => ∫ x,‖divTensor (Q r Z) x‖^2 ∂round n) volume 0 (l/2) :=
    jointIntervalIntegrable_round_time hl2
      (((tensorRotationHeat_div_joint_continuous hn₀ hZ).comp continuous_swap).norm.pow 2)
  rw [intervalIntegral.integral_add hCint hDint] at hForm
  have hHup : H ≤ 12*E+8*J+60*D := by
    change (∫ r in 0..l/2,∫ x,roundTensorHalfCurlSq (Q r Z) x ∂round n) ≤
      2*((∫ r in 0..l/2,∫ x,roundTensorHalfCurlSq (Q r (hessS u)) x ∂round n)+
        (∫ r in 0..l/2,∫ x,roundTensorHalfCurlSq (Q r (roundChargeTensor ρ A G)) x ∂round n)) at hCurlAll
    change (∫ r in 0..l/2,∫ x,‖divTensor (Q r Z) x‖^2 ∂round n) ≤ 3*(E+D) at hDiverg
    change (∫ r in 0..l/2,∫ x,roundTensorHalfCurlSq (Q r (hessS u)) x ∂round n) ≤ 6*D at hCurlHess
    change (∫ r in 0..l/2,∫ x,roundTensorHalfCurlSq (Q r (roundChargeTensor ρ A G)) x ∂round n) ≤ J at hCurl
    linarith only [hForm,hDiverg,hCurlAll,hCurlHess,hCurl]
  have hS : |S| ≤ M := round_angular_scalar_terms_le hn₀ h hV hG hVpos hC hl hB hDom hFirst
  have hHI : (chargeCorrectedPair hn₀ 0 ρ A G u -
      chargeCorrectedPair hn₀ (Real.toNNReal l) ρ A G u) = H := by
    change roundTensorPair n Z (tensorRotationHeat hn₀ 0 Z) -
      roundTensorPair n Z (Q l Z) = roundTensorPair n Z Z - roundTensorPair n Z (Q l Z)
    rw [tensorRotationHeat_zero]
  have hId' : chargeAngularAt hn₀ (Real.toNNReal l) ρ A G =
      normalDefect ρ A G+H-2*mixedEnergy (weighted ρ) A G U+S := by
    rw [hHI] at hId
    dsimp only [S]
    linarith only [hId]
  have hAbs : |chargeAngularAt hn₀ (Real.toNNReal l) ρ A G +
      2*mixedEnergy (weighted ρ) A G U| ≤ normalDefect ρ A G+H+M := by
    have hEq : chargeAngularAt hn₀ (Real.toNNReal l) ρ A G +
      2*mixedEnergy (weighted ρ) A G U = normalDefect ρ A G+H+S := by
      linarith only [hId']
    rw [hEq]
    have hNN : 0 ≤ normalDefect ρ A G+H := add_nonneg (normalDefect_nonneg hn₀ h G) hH₀
    exact (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg hNN)) hS)
  refine hAbs.trans ?_
  calc
    _ ≤ normalDefect ρ A G+(12*E+8*J+60*D)+M := by linarith only [hHup]
    _ = _ := by dsimp only [D,M]; ring

end YauGap.Recovery
