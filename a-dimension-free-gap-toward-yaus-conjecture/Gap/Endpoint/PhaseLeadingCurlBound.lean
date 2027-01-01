module

public import Gap.Endpoint.PhaseLeadingCurlSplit
public import Gap.Endpoint.CommonWeakWedgeCharge
public import Gap.Angular.WeakHessianCurlBand
public import Gap.Recovery.ObservedVectorLp

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T t r : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1400000 in
/-- The exact leading-source estimate reduces the derivative of the
normalized multiplier to its actual physical normal wedge. This keeps
subsequent amplitude and frequency estimates independent. -/
theorem phase_leading_curl_corrected_bound
    (hn₂ : 2 ≤ n) {l : ℝ} (hs : 0 ≤ s) (hl : 0 < l) (hsmall : l ≤ 1)
    {f m ξ : Amb n → ℝ} {dm dξ : Amb n → Amb n}
    (hf : ContDiff ℝ ∞ f) (hm : VolumeHOne m dm) (hξ : VolumeHOne ξ dξ)
    {N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hξB : ∀ᵐ x ∂round n, |ξ x| ≤ N)
    (y : RoundDomain n) (hCharge : ∀ᵐ x ∂round n, s*roundH2D n y x = ρ x*f x)
    (hVal : ∀ᵐ x ∂round n, m x=f x*ξ x)
    (hGrad : ∀ᵐ x ∂round n, dm x-ξ x • gradS f x=f x • dξ x)
    (E : Set (Amb n)) (hE : MeasurableSet E)
    (hSupp : ∀ᵐ x ∂round n, x ∉ E → ξ x=0 ∧ dξ x=0)
    (hMul : ∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η →
      (∫ x,η x^2*‖dξ x‖^2 ∂round n) ≤
        K*(∫ x,l⁻¹*η x^2+‖gradS η x‖^2 ∂round n))
    (Y : SmoothRankThreeFields n) (hY : TangentRankThree Y.val) :
    let G := roundGraphCorrectedTensor A pair.2.1.continuous s y
    |∫ x,normalTensorSobolevPair ρ m A dm Y.val x ∂round n| ≤
      ((3*N+2*Real.sqrt (2*K))*Real.sqrt (∫ x in E,‖G x‖^2 ∂round n)+
        2*s*N*Real.sqrt l*Real.sqrt (∫ x in E,‖roundH2Gradient y x‖^2 ∂round n))*
          ‖rankThreeSobolevJet n l Y‖+
      |∫ x,ρ x*⟪Y.val x,Geometry.wedgeRankThree (f x • dξ x) (complement A x)⟫_ℝ ∂round n| := by
  have hn : 0 < n := by omega
  let μ := round n
  let F := Y.val
  let G := roundGraphCorrectedTensor A pair.2.1.continuous s y
  let Z x := s • roundH2Hess y x + (ρ x*f x) • complement A x
  let Z' := E.indicator Z
  let H x := (-(n:ℝ)⁻¹) • Geometry.wedgeRankThree (roundH2Gradient y x) (proj x)
  let d x := f x • dξ x
  let M := ‖rankThreeSobolevJet n l Y‖
  let LZ := Real.sqrt (∫ x in E,‖G x‖^2 ∂μ)
  let LG := Real.sqrt (∫ x in E,‖roundH2Gradient y x‖^2 ∂μ)
  have hF := smoothRankThree Y
  obtain ⟨ZL,L,hZL,hL,hEqs⟩ := phase_leading_curl_split hn pair hN y hf hm hξ hξB hCharge hVal hGrad
  obtain ⟨hI₁,hI₂,hI₃,hEq⟩ := hEqs Y
  have hNL : ‖L‖ ≤ N*LZ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ N*LZ)).mp
    change ‖(L : Lp (TensorCoordinates n) 2 μ)‖^2 ≤ (N*LZ)^2
    have hLout : ∀ᵐ x ∂μ, x ∉ E → (L : Lp (TensorCoordinates n) 2 μ) x = 0 := by
      filter_upwards [hSupp,hL] with x hx hy hz
      rw [hy,(hx hz).1,zero_smul]
    have hLloc :
        (∫ x,‖(L : Lp (TensorCoordinates n) 2 μ) x‖^2 ∂μ) =
          ∫ x in E,‖(L : Lp (TensorCoordinates n) 2 μ) x‖^2 ∂μ := by
      rw [← integral_indicator hE]
      apply integral_congr_ae
      filter_upwards [hLout] with x hx
      by_cases he : x ∈ E
      · rw [Set.indicator_of_mem he]
      · rw [Set.indicator_of_notMem he,hx he,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
    rw [hilbert_Lp_normSq,hLloc,mul_pow,show LZ^2=∫ x in E,‖G x‖^2 ∂μ from
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),← integral_const_mul]
    apply integral_mono_ae ((Lp.memLp (L : Lp (TensorCoordinates n) 2 μ)).integrable_norm_pow (by norm_num)).restrict
      (((Lp.memLp G).integrable_norm_pow (by norm_num)).const_mul (N^2)).restrict
    filter_upwards [ae_restrict_of_ae (s := E) hξB,ae_restrict_of_ae (s := E) hL] with x hx hy
    change ‖(L : Lp (TensorCoordinates n) 2 μ) x‖^2 ≤ N^2*‖G x‖^2
    rw [show (L : Lp (TensorCoordinates n) 2 μ) x=ξ x • G x from hy,norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _)
  have hFirst : |curlAgainstSmooth hn hF L| ≤ 3*N*LZ*M := by
    have hh := curlAgainstSmooth_bound hn hF L hl hsmall
    rw [← rankThreeSobolevJet_norm hl.le Y] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hNL (by positivity)).trans_eq (by unfold M; ring))
  have hZA : G =ᵐ[μ] fun x => Geometry.tensorCoordinates (Z x) := by
    filter_upwards [roundGraphCorrectedTensor_ae pair.2.1.continuous s y,hCharge] with x hx hy
    rw [hx,hy]
  have hZM : AEStronglyMeasurable Z μ :=
    (Lp.aestronglyMeasurable (roundH2Hess y)).const_smul s |>.add
      ((pair.1.continuous.mul hf.continuous).aestronglyMeasurable.smul
        (continuous_complement pair.2.1.continuous).aestronglyMeasurable)
  have hInd : (fun x => Geometry.tensorCoordinates (Z' x)) =
      E.indicator (fun x => Geometry.tensorCoordinates (Z x)) := by
    funext x
    by_cases he : x ∈ E <;> simp [Z',he]
  have hZ'L : MemLp (fun x => Geometry.tensorCoordinates (Z' x)) 2 μ := by
    rw [hInd]
    exact ((memLp_congr_ae hZA).mp (Lp.memLp G)).indicator hE.nullMeasurableSet
  have hZ'mass : (∫ x,hsSq (Z' x) ∂μ) = ∫ x in E,‖G x‖^2 ∂μ := by
    rw [← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [hZA] with x hx
    by_cases he : x ∈ E <;> simp [hsSq,Z',he,hx]
  have hWzero (x : Amb n) : Geometry.wedgeRankThree 0 (Z x) = 0 := (wedgeTensorFirstLinear (Z x)).map_zero
  have hWedgeEq :
      (∫ x,⟪F x,Geometry.wedgeRankThree (dξ x) (Z x)⟫_ℝ ∂μ) =
        ∫ x,⟪Geometry.wedgeRankThree (dξ x) (Z' x),F x⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hSupp] with x hx
    by_cases he : x ∈ E
    · rw [show Z' x=Z x from Set.indicator_of_mem he _,real_inner_comm]
    · have hz : Geometry.wedgeRankThree 0 (Z' x)=0 := (wedgeTensorFirstLinear (Z' x)).map_zero
      rw [(hx he).2,hWzero,hz,inner_zero_left,inner_zero_right]
  have hWedge₀ := round_local_weak_wedge_pair hn hl hK Set.univ MeasurableSet.univ hξ.2.1
    (fun hη _ => hMul hη) (χ := fun _ => 1) contDiff_const (by simp)
    (hZM.indicator hE) hZ'L hF hY
  have hOne : gradS (fun _ : Amb n => (1:ℝ)) = 0 := by
    funext x
    simp [gradS,gradient]
  rw [hOne] at hWedge₀
  have hWedge : |∫ x,⟪F x,Geometry.wedgeRankThree (dξ x) (Z x)⟫_ℝ ∂μ| ≤
      2*Real.sqrt (2*K)*LZ*M := by
    rw [hWedgeEq]
    have hW' : |∫ x,⟪Geometry.wedgeRankThree (dξ x) (Z' x),F x⟫_ℝ ∂μ| ≤
        2*LZ*Real.sqrt (K*(∫ x,l⁻¹*‖F x‖^2+2*rankThreeGradientSq F x ∂μ)) := by
      simp only [one_mul, one_pow, mul_one, Pi.zero_apply, norm_zero, zero_pow (by decide :
        (2:ℕ) ≠ 0), mul_zero, add_zero, Measure.restrict_univ] at hWedge₀
      change |∫ x,⟪Geometry.wedgeRankThree (dξ x) (Z' x),F x⟫_ℝ ∂μ| ≤
        2*Real.sqrt (∫ x,hsSq (Z' x) ∂μ)*
          Real.sqrt (K*(∫ x,l⁻¹*‖F x‖^2+2*rankThreeGradientSq F x ∂μ)) at hWedge₀
      rw [hZ'mass] at hWedge₀
      exact hWedge₀
    have hM₀ := rankThree_covariant_energy_le_jet hn hl hsmall Y hY
    have hF₀ : Integrable (fun x => ‖F x‖^2) μ :=
      (isotropic_round_stress hn).integrable (hF.continuous.norm.pow 2)
    have hD₀ := (isotropic_round_stress hn).integrable (rankThreeGradientSq_continuous hF)
    have hD : (∫ x,l⁻¹*‖F x‖^2+2*rankThreeGradientSq F x ∂μ) ≤ 2*M^2 := by
      refine (le_trans ?_ (mul_le_mul_of_nonneg_left hM₀ (by norm_num)))
      rw [← integral_const_mul]
      apply integral_mono ((hF₀.const_mul l⁻¹).add (hD₀.const_mul 2)) (((hF₀.const_mul l⁻¹).add hD₀).const_mul 2)
      intro x
      change l⁻¹*‖F x‖^2+2*rankThreeGradientSq F x ≤ 2*(l⁻¹*‖F x‖^2+rankThreeGradientSq F x)
      linarith only [mul_nonneg (inv_nonneg.mpr hl.le) (sq_nonneg ‖F x‖)]
    have hh := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD hK)
    rw [show K*(2*M^2)= (2*K)*M^2 by ring,Real.sqrt_mul (by positivity : 0 ≤ 2*K),
      Real.sqrt_sq (norm_nonneg _)] at hh
    exact hW'.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring))
  have hCurv : |∫ x,s*ξ x*⟪F x,H x⟫_ℝ ∂μ| ≤ 2*s*N*Real.sqrt l*LG*M := by
    have he :
        (∫ x,s*ξ x*⟪F x,H x⟫_ℝ ∂μ) =
          s*(∫ x in E,ξ x*⟪H x,F x⟫_ℝ ∂μ) := by
      rw [← integral_const_mul,← integral_indicator hE]
      apply integral_congr_ae
      filter_upwards [hSupp] with x hx
      by_cases he : x ∈ E
      · rw [Set.indicator_of_mem he,real_inner_comm (F x) (H x),mul_assoc]
      · rw [Set.indicator_of_notMem he,(hx he).1,mul_zero,zero_mul]
    rw [he,abs_mul,abs_of_nonneg hs]
    have hA := round_weak_hessian_curl_local_cost hn₂ y hF.continuous E
      (hξ.1.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hN (ae_restrict_of_ae hξB)
    have hMassVol : (∫ x,‖F x‖^2 ∂μ) ≤ l*M^2 := by
      have hInt : Integrable (fun x => ‖F x‖^2) μ :=
        (isotropic_round_stress hn).integrable (hF.continuous.norm.pow 2)
      have hG : Integrable (rankThreeGradientSq F) μ :=
        (isotropic_round_stress hn).integrable (rankThreeGradientSq_continuous hF)
      refine (le_trans ?_ (mul_le_mul_of_nonneg_left
        (rankThree_covariant_energy_le_jet hn hl hsmall Y hY) hl.le))
      rw [integral_add (hInt.const_mul l⁻¹) hG,integral_const_mul,mul_add,← mul_assoc,
        mul_inv_cancel₀ hl.ne',one_mul]
      exact le_add_of_nonneg_right (mul_nonneg hl.le (integral_nonneg
        fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hm : (∫ x in E,‖F x‖^2 ∂μ) ≤ l*M^2 :=
      (setIntegral_le_integral
        ((isotropic_round_stress hn).integrable (hF.continuous.norm.pow 2))
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans hMassVol
    have hm' := Real.sqrt_le_sqrt hm
    rw [Real.sqrt_mul hl.le,Real.sqrt_sq (norm_nonneg _)] at hm'
    exact (mul_le_mul_of_nonneg_left hA hs).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm' (by positivity)) hs).trans_eq
        (by unfold M LG; ring))
  change |∫ x,normalTensorSobolevPair ρ m A dm F x ∂μ| ≤ _
  change Integrable (fun x => ⟪F x,Geometry.wedgeRankThree (dξ x) (Z x)⟫_ℝ) μ at hI₁
  change Integrable (fun x => ρ x*⟪F x,Geometry.wedgeRankThree (d x) (complement A x)⟫_ℝ) μ at hI₂
  change Integrable (fun x => s*ξ x*⟪F x,H x⟫_ℝ) μ at hI₃
  change (∫ x,normalTensorSobolevPair ρ m A dm F x ∂μ) = curlAgainstSmooth hn hF L -
    ∫ x,⟪F x,Geometry.wedgeRankThree (dξ x) (Z x)⟫_ℝ-
      ρ x*⟪F x,Geometry.wedgeRankThree (d x) (complement A x)⟫_ℝ+s*ξ x*⟪F x,H x⟫_ℝ ∂μ at hEq
  have hAdd := integral_add (hI₁.sub hI₂) hI₃
  change (∫ x,⟪F x,Geometry.wedgeRankThree (dξ x) (Z x)⟫_ℝ-
    ρ x*⟪F x,Geometry.wedgeRankThree (d x) (complement A x)⟫_ℝ+s*ξ x*⟪F x,H x⟫_ℝ ∂μ) = _ at hAdd
  simp only [Pi.sub_apply] at hAdd
  rw [hEq,hAdd,integral_sub hI₁ hI₂]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add hFirst ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hWedge le_rfl)) hCurv))).trans_eq ?_
  change _ = ((3*N+2*Real.sqrt (2*K))*LZ+2*s*N*Real.sqrt l*LG)*M+_
  ring

/-- The leading-source curl bound when the whole differentiated
multiplier is paid by the common short-time Fisher cost. -/
theorem phase_leading_curl_bound
    (hn₂ : 2 ≤ n) {S : CommonPhysicalSources hn p pair s ι} (B : Transport.Range S c C T)
    (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1) (hsmall : r*t ≤ 1)
    {f m ξ : Amb n → ℝ} {dm dξ : Amb n → Amb n}
    (hf : ContDiff ℝ ∞ f) (hm : VolumeHOne m dm) (hξ : VolumeHOne ξ dξ)
    {N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hξB : ∀ᵐ x ∂round n, |ξ x| ≤ N)
    (y : RoundDomain n) (hCharge : ∀ᵐ x ∂round n, s*roundH2D n y x = ρ x*f x)
    (hVal : ∀ᵐ x ∂round n, m x=f x*ξ x)
    (hGrad : ∀ᵐ x ∂round n, dm x-ξ x • gradS f x=f x • dξ x)
    (E : Set (Amb n)) (hE : MeasurableSet E)
    (hSupp : ∀ᵐ x ∂round n, x ∉ E → ξ x=0 ∧ dξ x=0)
    (hBand : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → f x • dξ x = 0)
    (hZero : ∀ᵐ x ∂weighted ρ, S.weight x = 0 → f x • dξ x = 0)
    (hBudget : Integrable (currentFisher A (fun x => f x • dξ x) S.weight) (weighted ρ))
    (hMul : ∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η →
      (∫ x,η x^2*‖dξ x‖^2 ∂round n) ≤
        K*(∫ x,(r*t)⁻¹*η x^2+‖gradS η x‖^2 ∂round n))
    (Y : SmoothRankThreeFields n) (hY : TangentRankThree Y.val) :
    let l := r*t
    let G := roundGraphCorrectedTensor A pair.2.1.continuous s y
    let J := ∫ x,currentFisher A (fun x => f x • dξ x) S.weight x ∂weighted ρ
    |∫ x,normalTensorSobolevPair ρ m A dm Y.val x ∂round n| ≤
      ((3*N+2*Real.sqrt (2*K))*Real.sqrt (∫ x in E,‖G x‖^2 ∂round n)+
        2*s*N*Real.sqrt l*Real.sqrt (∫ x in E,‖roundH2Gradient y x‖^2 ∂round n)+
        Real.sqrt ((2*Components.traceConstant C)*s*r^(49/100:ℝ)*J))*‖rankThreeSobolevJet n l Y‖ := by
  let μ := round n
  let d x := f x • dξ x
  have hMain := phase_leading_curl_corrected_bound (pair := pair) hn₂ B.hs.le (mul_pos hr.1 ht.1) hsmall
    hf hm hξ hN hK hξB y hCharge hVal hGrad E hE hSupp hMul Y hY
  obtain ⟨Kf,hKf⟩ := norm_ae_bounded_round (round_support n) hf.continuous.continuousOn
  have hDf : MemLp d 2 μ := memLp_round_bdd_smul hf.continuous.aestronglyMeasurable hξ.2.1
    (hKf.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  have hTang : ∀ᵐ x ∂μ, ⟪d x,x⟫_ℝ = 0 := by
    filter_upwards [volumeHOne_gradient_tangent hn hξ] with x hx
    change ⟪f x • dξ x,x⟫_ℝ=0
    rw [real_inner_smul_left,hx,mul_zero]
  have hShort := common_weak_wedge_dual B ht hr hsmall hDf hTang hBand hZero hBudget Y hY
  exact hMain.trans ((add_le_add le_rfl hShort).trans_eq (by ring))

end YauGap.Endpoint
