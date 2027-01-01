module

public import Gap.Angular.ActualSampledCurlIdentity
public import Gap.Angular.ActualSampledWedgePair
public import Gap.Angular.RankThreeBandJet
public import Gap.Angular.WeakCurlBandBound
public import Gap.Angular.WeakHessianCurlBand
public import Gap.Geometry.LocalChargeDualM16

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Recovery YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Assemble the four localized contributions in (W14) before substituting
volume and stress traces. The actual weak tensor and obstacle data appear
in every cost. -/
theorem actual_curl_local_four_term_cost {ε b M : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ (n : ℕ) (hn : 2 ≤ n) (ρ : Amb n → ℝ) (A : Amb n → End n)
      (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s : ℝ) (hs : 0 < s) (u q y : RoundDomain n)
      (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
      (hXq : ∀ᵐ z ∂weighted ρ, |weightedH2X p h.1.continuous s q z| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ z ∂weighted ρ, max
        (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph (by omega) p h (ε^2) q) z)
        (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0),
    let hn₀ : 0 < n := by omega
    let W := obstacleWeight b (weightedH2Value p u)
    let T x := ρ x • complement A x
    let Z x := s • roundH2Hess y x+weightedH2Value p q x • T x
    let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
    let D := b⁻¹*M^4
    ∃ P : smoothTensorLTwoSpace n,
      (P : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ W x • tensorCoordinates (T x)) ∧
      ∀ {t G K : ℝ}, 0 < t → t ≤ 1 → 0 ≤ G → 0 ≤ K →
      ∀ (S : Set (Amb n)), MeasurableSet S →
      (∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η → (∀ x ∉ S, η x = 0) →
        (∫ x,W x*η x^2 ∂weighted ρ) ≤ K*s*scalarFirstEnergy t η) →
      ∀ {χ ζ : Amb n → ℝ}, ∀ hχ : ContDiff ℝ ∞ χ, ContDiff ℝ ∞ ζ →
      (∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1) →
      (∀ x, ‖x‖ = Real.sqrt n → ‖gradS χ x‖ ≤ G) →
      (∀ x, ‖x‖ = Real.sqrt n → |ζ x| ≤ 1) →
      (∀ x ∉ S, χ x = 0) → (∀ x ∉ S, ζ x = 0) → (∀ x, ζ x*χ x = χ x) →
      (∀ x, ‖x‖ = Real.sqrt n → χ x • gradS ζ x = 0) →
      ∀ F : SmoothRankThreeFields n, TangentRankThree F.val →
      let Y := χ • F.val
      let L := ‖rankThreeSobolevJet n t F‖
      let Zmass := ∫ x in S, hsSq (Z x) ∂round n
      |curlAgainstSmooth hn₀ (hχ.smul (smoothRankThree F)) P| ≤
        (3*(1+G*Real.sqrt t)*D+2*Real.sqrt ((C₀+C₁*K)*(2+2*t*G^2)))*Real.sqrt Zmass*L +
        Real.sqrt 8*Real.sqrt (∫ x in S,E x ∂weighted ρ)*Real.sqrt (∫ x in S,W x*‖Y x‖^2 ∂weighted ρ) +
        s*(2*D)*Real.sqrt (∫ x in S, ‖roundH2Gradient y x‖^2 ∂round n)*Real.sqrt (∫ x in S,‖Y x‖^2 ∂round n) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hData⟩ := actual_weak_corrected_curl_band_data hε hε₁ hb hM
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro n hn ρ A p h s hs u q y hq hXq hq₀ hu
  let μ := round n
  let τ := weighted ρ
  have hn₀ : 0 < n := by omega
  let W := obstacleWeight b (weightedH2Value p u)
  let ξ x := W x/weightedH2Value p q x
  let dW := obstacleWeightedGrad b p u
  let dq := roundH2Gradient q
  let T x := ρ x • complement A x
  let Z x := s • roundH2Hess y x+weightedH2Value p q x • T x
  let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (dq x),dq x⟫_ℝ
  let D := b⁻¹*M^4
  let C x := (-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x)
  obtain ⟨dξ,hξ,hξW,hξB,hEn,ZL,P,PL,hZL,hP,hPL,hCurl⟩ := hData n hn₀ ρ A p h s hs u q y hq hXq hq₀ hu
  refine ⟨P,hP,?_⟩
  intro t G K ht ht₁ hG hK S hS hTrace χ ζ hχ hζ hχ₀ hχ₁ hζ₀ hχS hζS hVal hGrad F hFT
  let Y := χ • F.val
  let L := ‖rankThreeSobolevJet n t F‖
  have hY : ContDiff ℝ ∞ Y := hχ.smul (smoothRankThree F)
  have hY0 (x : Amb n) (hx : x ∉ S) : Y x = 0 := by
    change χ x • F.val x = 0
    rw [hχS x hx,zero_smul]
  let J x := ⟪Y x,wedgeRankThree (dξ x) (Z x)⟫_ℝ
  let N x := ⟪Y x,wedgeRankThree (dW x-ξ x • dq x) (T x)⟫_ℝ
  let H x := s*ξ x*⟪Y x,C x⟫_ℝ
  obtain ⟨hJI,hNI,hHI,hEq⟩ := hCurl Y hY
  change Integrable J μ at hJI
  change Integrable N μ at hNI
  change Integrable H μ at hHI
  change (curlAgainstSmooth hn₀ hY) P = (curlAgainstSmooth hn₀ hY) PL - (∫ x,(J-N) x+H x ∂μ) at hEq
  rw [integral_add (hJI.sub hNI) hHI] at hEq
  simp only [Pi.sub_apply] at hEq
  rw [integral_sub hJI hNI] at hEq
  have hD : 0 ≤ D := mul_nonneg (inv_nonneg.mpr hb.le) (pow_nonneg hM _)
  have hPL' : (PL : Lp (TensorCoordinates n) 2 μ) =ᵐ[μ]
      fun x ↦ ξ x • (ZL : Lp (TensorCoordinates n) 2 μ) x := by
    filter_upwards [hPL,hZL] with x hx hy
    rw [hx,hy]
  have hFirst := weak_curl_local_band_bound hn₀ ht ht₁ hG hD S hχ hζ hχ₀ hχ₁ hζ₀ hζS hVal hGrad F ZL PL hξB hPL'
  have hZMass : (∫ x in S, ‖(ZL : Lp (TensorCoordinates n) 2 μ) x‖^2 ∂μ) = ∫ x in S,hsSq (Z x) ∂μ := by
    apply integral_congr_ae
    exact (ae_restrict_of_ae hZL).mono fun x hx ↦ by
      change ‖(ZL : Lp (TensorCoordinates n) 2 μ) x‖^2 = hsSq (Z x)
      rw [hx]
      rfl
  rw [hZMass] at hFirst
  have hMul {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) (hηS : ∀ x ∉ S, η x = 0) :
      (∫ x,η x^2*‖dξ x‖^2 ∂μ) ≤ (C₀+C₁*K)*scalarFirstEnergy t η := by
    have hGle : (∫ x,‖gradS η x‖^2 ∂μ) ≤ scalarFirstEnergy t η := by
      apply integral_mono ((isotropic_round_stress hn₀).integrable ((contDiff_gradS hη).continuous.norm.pow 2))
      · exact (isotropic_round_stress hn₀).integrable
          (((hη.continuous.pow 2).const_mul _).add ((contDiff_gradS hη).continuous.norm.pow 2))
      · exact fun x ↦ le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _))
    refine (hEn hη).trans ((add_le_add (mul_le_mul_of_nonneg_left (hTrace hη hηS) (div_nonneg hC₁ hs.le))
      (mul_le_mul_of_nonneg_left hGle hC₀)).trans_eq ?_)
    field_simp [hs.ne']
    ring
  have hAB : μ ≪ τ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hZmeas : AEStronglyMeasurable Z μ :=
    ((Lp.aestronglyMeasurable (roundH2Hess y)).const_smul s).add
      (((Lp.aestronglyMeasurable (weightedH2Value p q)).mono_ac hAB).smul
        (h.1.continuous.smul (continuous_complement h.2.1.continuous)).aestronglyMeasurable)
  have hZlp : MemLp (fun x ↦ tensorCoordinates (Z x)) 2 μ := (memLp_congr_ae hZL).mp (Lp.memLp _)
  have hSec := round_local_weak_wedge_pair hn₀ ht (add_nonneg hC₀ (mul_nonneg hC₁ hK))
    S hS hξ.2.1 hMul hχ hχS hZmeas hZlp (smoothRankThree F) hFT
  have hJeq : (∫ x,J x ∂μ) = ∫ x,χ x*⟪wedgeRankThree (dξ x) (Z x),F.val x⟫_ℝ ∂μ := by
    apply integral_congr_ae
    exact ae_of_all μ fun x ↦ by change ⟪χ x • F.val x,_⟫_ℝ = _; rw [real_inner_smul_left,real_inner_comm]
  have hJet := rankThree_band_wedge_jet_bound hn₀ ht ht₁ hG hχ hχ₀ hχ₁ F hFT
  have hM₀ : 0 ≤ C₀+C₁*K := by positivity
  have hSec' : |∫ x,J x ∂μ| ≤ 2*Real.sqrt ((C₀+C₁*K)*(2+2*t*G^2))*Real.sqrt (∫ x in S,hsSq (Z x) ∂μ)*L := by
    rw [hJeq]
    refine hSec.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hJet hM₀))
      (by positivity)).trans_eq ?_)
    rw [← mul_assoc (C₀+C₁*K),Real.sqrt_mul (by positivity : 0 ≤ (C₀+C₁*K)*(2+2*t*G^2)),Real.sqrt_sq (norm_nonneg _)]
    ring
  have hBA : τ ≪ μ := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hUq := obstacle_solution_below hn₀ p h hs.le hε.le hu
  have huM : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [hUq,hq] with x hx hh
    exact hx.trans ((le_abs_self _).trans hh)
  have hThird := actual_sampled_wedge_pair hn₀ p h u q hb.le hM (inv_nonneg.mpr hb.le) huM hq
    (hξ.1.aestronglyMeasurable.mono_ac hBA) hξW hY.continuous S
  have hNeq : (∫ x,N x ∂μ) = ∫ x in S,⟪wedgeRankThree (dW x-ξ x • dq x) (complement A x),Y x⟫_ℝ ∂τ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hY0 x hx,inner_zero_right]),
      weighted_integral_eq_mul h]
    apply integral_congr_ae
    exact ae_of_all μ fun x ↦ by
      change ⟪Y x,wedgeTensorSecondLinear (dW x-ξ x • dq x) (ρ x • complement A x)⟫_ℝ = _
      rw [map_smul,real_inner_smul_right,real_inner_comm]
      rfl
  have hFour := round_weak_hessian_curl_local_cost hn y hY.continuous S
    (hξ.1.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hD (ae_restrict_of_ae hξB)
  have hHeq : (∫ x,H x ∂μ) = s*(∫ x in S,ξ x*⟪C x,Y x⟫_ℝ ∂μ) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hY0 x hx,inner_zero_right,mul_zero]),
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all μ fun x ↦ by dsimp only [H]; rw [real_inner_comm (Y x) (C x)]; ring)
  have hFour' : |∫ x,H x ∂μ| ≤ s*(2*D)*Real.sqrt (∫ x in S,‖roundH2Gradient y x‖^2 ∂μ)*
      Real.sqrt (∫ x in S,‖Y x‖^2 ∂μ) := by
    rw [hHeq,abs_mul,abs_of_nonneg hs.le]
    refine (mul_le_mul_of_nonneg_left hFour hs.le).trans_eq ?_
    ring
  have hAbs : |(curlAgainstSmooth hn₀ hY) P| ≤ |(curlAgainstSmooth hn₀ hY) PL|+
      |∫ x,J x ∂μ|+|∫ x,N x ∂μ|+|∫ x,H x ∂μ| := by
    rw [hEq]
    have he : (curlAgainstSmooth hn₀ hY) PL-((∫ x,J x ∂μ)-(∫ x,N x ∂μ)+(∫ x,H x ∂μ)) =
        ((curlAgainstSmooth hn₀ hY) PL-(∫ x,J x ∂μ))+(∫ x,N x ∂μ)-(∫ x,H x ∂μ) := by ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)) _)
  change |∫ x in S,⟪wedgeRankThree (dW x-ξ x • dq x) (complement A x),Y x⟫_ℝ ∂τ| ≤
    Real.sqrt 8*Real.sqrt (∫ x in S,E x ∂τ)*Real.sqrt (∫ x in S,W x*‖Y x‖^2 ∂τ) at hThird
  rw [← hNeq] at hThird
  refine hAbs.trans ((add_le_add (add_le_add (add_le_add hFirst hSec') hThird) hFour').trans_eq ?_)
  change _ = (3*(1+G*Real.sqrt t)*D+2*Real.sqrt ((C₀+C₁*K)*(2+2*t*G^2)))*Real.sqrt (∫ x in S,hsSq (Z x) ∂μ)*L + _ + _
  ring

end YauGap.Geometry
