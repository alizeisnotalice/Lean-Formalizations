module

public import Gap.Endpoint.ActualResidualCurlIdentity
public import Gap.Endpoint.ActualResidualWedgeCost
public import Gap.Angular.WeakHessianCurlBand
public import Gap.Recovery.WeakNormalCurlPairing
public import Gap.Recovery.PositiveRankThreeTrace
public import Gap.Recovery.ObservedVectorLp
public import Gap.Geometry.RankThreeStabilizer

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

set_option maxHeartbeats 1250000 in
/-- The physical distributional curl of the differentiated second-marker
residual in (P:26), tested in its covariant first-order metric.
The last part of the cost uses only the intrinsic gradient of the
multiplier and the positive heat primitive of the squared residual. -/
theorem actual_second_marker_residual_curl_bound {n : ℕ} (hn : 2 ≤ n)
    {ρ w m : Amb n → ℝ} {A : Amb n → End n} {dw dm : Amb n → Amb n}
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {s δ B C t U : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hU : 0 ≤ U)
    (W : Lp ℝ 2 (weighted ρ)) (hW : W =ᵐ[weighted ρ] w)
    (hw : VolumeHOne w dw) (hwB : ∀ᵐ x ∂round n, w x ∈ Icc 0 1)
    (hm : VolumeHOne m dm) (hmB : ∀ᵐ x ∂round n, |m x| ≤ B)
    (hE : Integrable (fun x => ⟪A x (dm x),dm x⟫_ℝ) (weighted ρ))
    (hHeat : let F := (weightedGraphShift (by omega : 0 < n) p h.1.continuous (mul_pos hδ hs)).symm W
      ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ρ y*(roundH2Value F y-w y)^2) x ≤
        ENNReal.ofReal U)
    (hMul : ∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η →
      (∫ x,η x^2*‖dm x‖^2 ∂round n) ≤ C*(∫ x,t⁻¹*η x^2+‖gradS η x‖^2 ∂round n))
    {Y : Amb n → RankThree n} (hY : ContDiff ℝ ∞ Y) (hTan : TangentRankThree Y) :
    let F := (weightedGraphShift (by omega : 0 < n) p h.1.continuous (mul_pos hδ hs)).symm W
    let y := (-δ) • F
    let e := roundH2Value F-w
    let de := roundH2Gradient F-dw
    let q := m*e
    let dq x := e x • dm x+m x • de x
    |∫ x,normalTensorSobolevPair ρ q A dq Y x ∂round n| ≤
      ((3*B*Real.sqrt 10+2*Real.sqrt (2*C))*‖roundGraphCorrectedTensor A h.2.1.continuous s y‖+
        2*s*B*Real.sqrt t*‖roundH2Gradient y‖+
        Real.sqrt (2*∫ x,⟪A x (dm x),dm x⟫_ℝ ∂weighted ρ)*
          Real.sqrt (2*U/(1-Real.exp (-1))))*
        Real.sqrt (∫ x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n) := by
  let μ := round n
  have hn₀ : 0 < n := by omega
  let F := (weightedGraphShift hn₀ p h.1.continuous (mul_pos hδ hs)).symm W
  let y := (-δ) • F
  let e := roundH2Value F-w
  let de := roundH2Gradient F-dw
  let q := m*e
  let dq x := e x • dm x+m x • de x
  let V x := (ρ x*e x) • complement A x
  let Z x := s • roundH2Hess y x+V x
  let C₀ x := (-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x)
  let Z₀ := roundGraphCorrectedTensor A h.2.1.continuous s y
  let H := ∫ x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂μ
  let H₂ := ∫ x,t⁻¹*‖Y x‖^2+2*rankThreeGradientSq Y x ∂μ
  let hvol := isotropic_round_stress hn₀
  let Y₀ : SmoothRankThreeFields n := ⟨Y,hY⟩
  obtain ⟨he,heB,-⟩ := actual_second_marker_residual_jet hn₀ p h hs hδ W hW hw hwB
  have hq : VolumeHOne q dq := volumeHOne_mul_bounded hm he hB (by norm_num) hmB heB
  have hWeighted : MemLp e 2 (weighted ρ) :=
    (he.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le
  obtain ⟨ZL,N,L,hZL,hN,hL,hcurl⟩ :=
    actual_second_marker_residual_curl_identity hn₀ p h hs hδ hB W hW hw hwB hm hmB
  obtain ⟨N',hN',hD⟩ := weak_normal_charge_tensor_exists hn₀ h hq
  have hNN : N=N' := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hN,hN'] with x hx hy
    rw [hx,hy]
    change m x • Geometry.tensorCoordinates ((ρ x*e x) • complement A x) =
      Geometry.tensorCoordinates ((ρ x*(m x*e x)) • complement A x)
    rw [map_smul,map_smul,smul_smul]
    congr 1
    ring
  have hIdent : (∫ x,normalTensorSobolevPair ρ q A dq Y x ∂μ) =
      curlAgainstSmooth hn₀ hY N := by
    rw [hNN]
    exact (hD Y₀).symm
  obtain ⟨hIZ,hIV,hIC,hEq⟩ := hcurl Y hY
  change curlAgainstSmooth hn₀ hY N = _ -
    ∫ x,⟪Y x,wedgeRankThree (dm x) (Z x)⟫_ℝ-
      ⟪Y x,wedgeRankThree (dm x) (V x)⟫_ℝ+s*m x*⟪Y x,C₀ x⟫_ℝ ∂μ at hEq
  have hInt : Integrable (fun x => ‖Y x‖^2) μ := hvol.integrable (hY.continuous.norm.pow 2)
  have hG : Integrable (rankThreeGradientSq Y) μ := hvol.integrable (rankThreeGradientSq_continuous hY)
  have hJ : Integrable (rankThreeLieEnergy Y) μ := hvol.integrable (Recovery.rankThreeLieEnergy_continuous hY)
  have hG₀ (x : Amb n) : 0 ≤ rankThreeGradientSq Y x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH₀ : 0 ≤ H := integral_nonneg fun x => add_nonneg (by positivity) (hG₀ x)
  have hmass : (∫ x,‖Y x‖^2 ∂μ) ≤ t*H := by
    unfold H
    rw [integral_add (hInt.const_mul t⁻¹) hG,integral_const_mul,mul_add,← mul_assoc,
      mul_inv_cancel₀ ht.ne',one_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (integral_nonneg hG₀))
  have hH₂ : H₂ ≤ 2*H := by
    unfold H₂ H
    rw [← integral_const_mul]
    apply integral_mono ((hInt.const_mul t⁻¹).add (hG.const_mul 2))
      (((hInt.const_mul t⁻¹).add hG).const_mul 2)
    intro x
    change t⁻¹*‖Y x‖^2+2*rankThreeGradientSq Y x ≤ 2*(t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x)
    linarith only [mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg ‖Y x‖)]
  have hSqrtH : rankThreeRoundH1 t Y ≤ Real.sqrt 10*Real.sqrt H := by
    unfold rankThreeRoundH1
    simp_rw [rankThreeJet_normSq]
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 10),← integral_const_mul]
    apply Real.sqrt_le_sqrt
    rw [← integral_const_mul,← integral_add hJ (hInt.const_mul t⁻¹)]
    apply integral_mono_ae (hJ.add (hInt.const_mul t⁻¹)) (((hInt.const_mul t⁻¹).add hG).const_mul _)
    filter_upwards [round_support n] with x hx
    have hInv := mul_le_mul_of_nonneg_right ((one_le_inv₀ ht).2 ht₁) (sq_nonneg ‖Y x‖)
    have hR := rankThreeLieEnergy_upper hn₀ hY hTan hx
    change rankThreeLieEnergy Y x+t⁻¹*‖Y x‖^2 ≤ 10*(t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x)
    linarith only [hInv,hR,hG₀ x]
  have hNL : ‖L‖ ≤ B*‖Z₀‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
    change ‖(L : Lp (TensorCoordinates n) 2 μ)‖^2 ≤ (B*‖Z₀‖)^2
    rw [Recovery.hilbert_Lp_normSq, mul_pow,Recovery.hilbert_Lp_normSq,← integral_const_mul]
    apply integral_mono_ae ((Lp.memLp (L : Lp (TensorCoordinates n) 2 μ)).integrable_norm_pow (by norm_num))
      (((Lp.memLp Z₀).integrable_norm_pow (p := 2) (by norm_num)).const_mul (B^2))
    filter_upwards [hmB,hL] with x hx hy
    change ‖(L : Lp (TensorCoordinates n) 2 μ) x‖^2 ≤ B^2*‖Z₀ x‖^2
    rw [show (L : Lp (TensorCoordinates n) 2 μ) x = m x • Z₀ x from hy,norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _)
  have hFirst : |curlAgainstSmooth hn₀ hY L| ≤ (3*B*Real.sqrt 10)*‖Z₀‖*Real.sqrt H := by
    refine (curlAgainstSmooth_bound hn₀ hY L ht ht₁).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hSqrtH (by norm_num))
      hNL (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hZₐ : Z₀ =ᵐ[μ] (fun x => Geometry.tensorCoordinates (Z x)) := by
    obtain ⟨-,-,heq⟩ := actual_second_marker_residual_jet hn₀ p h hs hδ W hW hw hwB
    filter_upwards [roundGraphCorrectedTensor_ae h.2.1.continuous s y,heq] with x hx hy
    rw [hx,hy]
  have hZM : AEStronglyMeasurable Z μ :=
    (Lp.aestronglyMeasurable (roundH2Hess y)).const_smul s |>.add
      ((h.1.continuous.aestronglyMeasurable.mul he.1.aestronglyMeasurable).smul
        (continuous_complement h.2.1.continuous).aestronglyMeasurable)
  have hZmass : (∫ x,hsSq (Z x) ∂μ) = ‖Z₀‖^2 := by
    rw [Recovery.hilbert_Lp_normSq]
    exact integral_congr_ae (hZₐ.mono fun x hx => congrArg (fun v : TensorCoordinates n => ‖v‖^2) hx.symm)
  have hWedge := round_local_weak_wedge_pair hn₀ ht hC Set.univ MeasurableSet.univ hm.2.1
    (fun hη _ => hMul hη) (χ := fun _ => 1) contDiff_const (by simp)
    hZM ((memLp_congr_ae hZₐ).mp (Lp.memLp Z₀)) hY hTan
  simp only [one_mul,one_pow,Measure.restrict_univ] at hWedge
  have hW₁ : |∫ x,⟪Y x,wedgeRankThree (dm x) (Z x)⟫_ℝ ∂μ| ≤
      (2*Real.sqrt (2*C))*‖Z₀‖*Real.sqrt H := by
    have hw : (fun x => ⟪Y x,wedgeRankThree (dm x) (Z x)⟫_ℝ) =
        fun x => ⟪wedgeRankThree (dm x) (Z x),Y x⟫_ℝ := funext fun x => real_inner_comm _ _
    rw [hw]
    have h1 : gradS (fun _ : Amb n => (1:ℝ)) = 0 := by
      funext x
      simp [gradS,gradient]
    rw [h1] at hWedge
    have hh : |∫ x,⟪wedgeRankThree (dm x) (Z x),Y x⟫_ℝ ∂μ| ≤
        2*Real.sqrt (∫ x,hsSq (Z x) ∂μ)*Real.sqrt (C*H₂) := by
      simpa [H₂,μ] using hWedge
    rw [hZmass,Real.sqrt_sq (norm_nonneg _)] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH₂ hC)) (by positivity)).trans_eq ?_)
    rw [show C*(2*H)=(2*C)*H by ring,Real.sqrt_mul (by positivity : 0 ≤ 2*C)]
    ring
  have hW₂ : |∫ x,⟪Y x,wedgeRankThree (dm x) (V x)⟫_ℝ ∂μ| ≤
      Real.sqrt (2*∫ x,⟪A x (dm x),dm x⟫_ℝ ∂weighted ρ)*
        Real.sqrt (2*U/(1-Real.exp (-1)))*Real.sqrt H := by
    have hve : ∀ x, wedgeRankThree (dm x) (V x) =
        (ρ x*e x) • wedgeRankThree (dm x) (complement A x) := by
      intro x
      exact (wedgeTensorSecondLinear (dm x)).map_smul _ _
    simp_rw [hve,real_inner_smul_right]
    have h0 := actual_residual_normal_wedge_cost hn₀ p h hWeighted hm hE ht hU hHeat hY hTan
    have hβ : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    apply h0.trans
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH₂
      (div_nonneg hU hβ.le))) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [show (U/(1-Real.exp (-1)))*(2*H)=(2*U/(1-Real.exp (-1)))*H by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2*U/(1-Real.exp (-1)))]
    ring
  have hCurv : |∫ x,s*m x*⟪Y x,C₀ x⟫_ℝ ∂μ| ≤ 2*s*B*Real.sqrt t*‖roundH2Gradient y‖*Real.sqrt H := by
    have hA := round_weak_hessian_curl_local_cost hn y hY.continuous Set.univ
      (ξ := m) (by simpa using hm.1.aestronglyMeasurable) hB (by simpa using hmB)
    simp only [Measure.restrict_univ] at hA
    have he (x : Amb n) : s*m x*⟪Y x,C₀ x⟫_ℝ = s*(m x*⟪C₀ x,Y x⟫_ℝ) := by
      rw [real_inner_comm (Y x) (C₀ x),mul_assoc]
    simp_rw [he]
    rw [integral_const_mul,abs_mul,abs_of_nonneg hs.le]
    refine (mul_le_mul_of_nonneg_left hA hs.le).trans ?_
    have hGm : Real.sqrt (∫ x,‖roundH2Gradient y x‖^2 ∂μ) = ‖roundH2Gradient y‖ := by
      rw [← Recovery.hilbert_Lp_normSq,Real.sqrt_sq (norm_nonneg _)]
    rw [hGm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hmass) (by positivity)) hs.le).trans_eq ?_
    rw [Real.sqrt_mul ht.le]
    ring
  change |∫ x,normalTensorSobolevPair ρ q A dq Y x ∂μ| ≤ _
  change Integrable (fun x => ⟪Y x,wedgeRankThree (dm x) (Z x)⟫_ℝ) μ at hIZ
  change Integrable (fun x => ⟪Y x,wedgeRankThree (dm x) (V x)⟫_ℝ) μ at hIV
  change Integrable (fun x => s*m x*⟪Y x,C₀ x⟫_ℝ) μ at hIC
  have hadd := integral_add (hIZ.sub hIV) hIC
  change (∫ x,⟪Y x,wedgeRankThree (dm x) (Z x)⟫_ℝ-
    ⟪Y x,wedgeRankThree (dm x) (V x)⟫_ℝ+s*m x*⟪Y x,C₀ x⟫_ℝ ∂μ) = _ at hadd
  simp only [Pi.sub_apply] at hadd
  have hsub := integral_sub hIZ hIV
  rw [hIdent,hEq,hadd,hsub]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add hFirst ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hW₁ hW₂)) hCurv))).trans_eq ?_
  ring

end YauGap.Endpoint
