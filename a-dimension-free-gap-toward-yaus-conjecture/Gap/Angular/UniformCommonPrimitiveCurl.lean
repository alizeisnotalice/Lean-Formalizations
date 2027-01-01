module

public import Gap.Angular.PrimitiveLocalizedCurl
public import Gap.Angular.WeightedCurlTangent
public import Gap.Angular.UniformCommonScaleCurl
public import Gap.Angular.WeakSmoothComposition

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The cumulative potential localization retains the one inverse power
of a component coefficient. Constants depend only on the fixed obstacle
parameters and scalar profiles and precede the dimension and common list. -/
theorem actual_common_primitive_component_curl_uniform
    {ε b₀ M₀ c ci Ci C a b : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb₀ : 0 < b₀) (hM₀ : 0 ≤ M₀)
    (hc : 0 < c) (hci : c < ci) (hCi : Ci < C)
    (ha : 0 < a) (hab : a ≤ b) (hia : ci ≤ a/4) (hib : 96*b ≤ Ci)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφB : ∀ r, |φ r| ≤ 1)
    (hφS : ∀ r ∉ Icc ci Ci, φ r = 0)
    (hφI : ∀ r ∈ Icc (a/4) (96*b), φ r = 1)
    {B : ℝ} (hB : 0 ≤ B) (hφD : ∀ r, |deriv φ r| ≤ B)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hfB : ∀ r, |f r| ≤ 1)
    (hfS : ∀ r ∉ Icc a b, f r = 0) {Bf : ℝ} (hfD : ∀ r, |deriv f r| ≤ Bf) :
    ∃ D ≥ 0, ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A}
      {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι) {T : ℝ} (R : Transport.Range Q c C T)
      {i : ι} (hi : i ∈ Q.indices), Q.c i ≤ 1 →
      let O := Q.component i
      O.ε = ε → O.b = b₀ → O.M = M₀ →
      weightedH2Value p O.q ≠ 0 →
      (∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s O.q x| ≤ O.M) →
      ∀ y : RoundDomain n,
    let W := O.weight
    let dW := obstacleWeightedGrad O.b p O.u
    ∀ {t : ℝ}, t ∈ Ioc 0 T → t ≤ 1 →
      let S := centralBand c C s Q.scale t
      let J := (∫ x in S,hsSq (componentCorrected O y x) ∂round n)+
        s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+s*(∫ x in S,componentCurlEnergy O x ∂weighted ρ)
      let H x := f (scalePrimitive Q.scale t x/s)
      ∀ F : SmoothRankThreeFields n,
        |∫ x,H x*normalTensorSobolevPair ρ W A dW F.val x ∂round n| ≤
          Real.sqrt (D*(1+C)/Q.c i*J)*‖rankThreeSobolevJet n t F‖ := by
  have hOrd : a/4 ≤ 96*b := by linarith only [ha,hab]
  have hii : ci ≤ Ci := (hia.trans hOrd).trans hib
  have hca : c < a/4 := hci.trans_le hia
  have hbC : 96*b < C := hib.trans_lt hCi
  obtain ⟨M,hM,hCost⟩ := actual_common_primitive_cutoff_global_multiplier_uniform hc ha hab hca hbC hf hfS hfD
  obtain ⟨D,hD,hLocal⟩ := actual_common_scale_component_curl_uniform hε hε₁ hb₀ hM₀ hc hci hii hCi
    hφ hφB hφS hB hφD
  refine ⟨D*(6+4*M),by positivity,?_⟩
  intro n hn hn₂ ρ A p h s ι Q T R i hi hc₁
  dsimp only
  intro hOε hOb hOM hq₀ hXq y t ht ht₁
  let O := Q.component i
  let W := O.weight
  let dW := obstacleWeightedGrad O.b p O.u
  have hW : VolumeHOne W dW := common_component_HOne O R.hs
  let S := centralBand c C s Q.scale t
  let J := (∫ x in S,hsSq (componentCorrected O y x) ∂round n)+
    s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+s*(∫ x in S,componentCurlEnergy O x ∂weighted ρ)
  let ζ := commonScaleFactor Q φ t
  let V x := scalePrimitive Q.scale t x/s
  let V' x := s⁻¹ • scalePrimitiveGradient Q.scale t x
  let H x := f (V x)
  let dH x := deriv f (V x) • V' x
  have hU := (R.time ht).1
  have hC : 0 ≤ C := R.hc.le.trans R.hcc
  have hCeil := common_central_ceiling R.hs ht.1 hC (R.time ht).2
  have hCeil' := (mul_le_mul_of_nonneg_right (hOrd.trans hbC.le) R.hs.le).trans hCeil
  have hPlateau : ∀ᵐ x ∂round n, ζ x*H x = H x := by
    filter_upwards [round_support n] with x hx
    by_cases hBand : x ∈ centralBand (a/4) (96*b) s Q.scale t
    · have hI : Q.scale t x/s ∈ Icc (a/4) (96*b) :=
        ⟨(le_div_iff₀ R.hs).mpr hBand.1,(div_le_iff₀ R.hs).mpr hBand.2⟩
      change φ (Q.scale t x/s)*H x = H x
      rw [hφI _ hI,one_mul]
    · have hz := (actual_common_primitive_cutoff_support Q R.hs ht.1 hU ha hab hCeil' hf hfS hx hBand).1
      change H x = 0 at hz
      rw [hz,mul_zero]
  have hζm : AEStronglyMeasurable ζ (round n) :=
    ((commonScaleFactor_borel Q R.hs hφ).1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hζB : ∀ᵐ x ∂round n, ‖ζ x‖ ≤ 1 := ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hφB _
  have hV : VolumeHOne V V' := actual_common_normalized_primitive_HOne Q R.hs ht.1 hU
  have hH : VolumeHOne H dH := volumeHOne_comp_smooth_compact hV hf hfC
  have hHB : ∀ᵐ x ∂round n, ‖H x‖ ≤ 1 := ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hfB _
  have hApprox (δ : ℝ) (hδ : 0 < δ) := exists_uniform_round_jet_comp_approx
    (fun _ hδ' ↦ actual_common_normalized_primitive_uniform_jet_approx Q R.hs ht.1 hU hδ') hf hfC hfB hδ
  have hζBound (F : SmoothRankThreeFields n) :
      |∫ x,ζ x*normalTensorSobolevPair ρ W A dW F.val x ∂round n| ≤
        Real.sqrt (D*(1+C)/Q.c i*J)*‖rankThreeSobolevJet n t F‖ :=
    hLocal hn hn₂ Q R hi hc₁ hOε hOb hOM hq₀ hXq y ht ht₁ F
  let fζ := weakNormalCurlWithWeightOnTests ρ W A dW ζ hn h hW hζm hζB
  obtain ⟨z,hZ,hPair⟩ := exists_hilbert_test_of_linear_bound (rankThreeSobolevJet n t)
    fζ (Real.sqrt_nonneg _) hζBound
  have hComp (F : SmoothRankThreeFields n) (hFT : TangentRankThree F.val) :
      |∫ x,H x*normalTensorSobolevPair ρ W A dW F.val x ∂round n| ≤
        (‖z‖*Real.sqrt (6+4*M))*‖rankThreeSobolevJet n t F‖ :=
    weak_normal_curl_cutoff_from_gradient_multiplier hn h ht.1 ht₁ hM hW hζm hζB hPlateau hH.2.1
      hApprox z hPair F hFT (hCost Q R ht ht₁ F hFT)
  have hE : 0 ≤ ∫ x in S,componentCurlEnergy O x ∂weighted ρ := by
    apply integral_nonneg_of_ae
    refine ae_restrict_of_ae ?_
    filter_upwards [obstacleRelativeEnergy_nonneg p h O.u O.b,h.2.2.1.2.1] with x hx hxR
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
  have hJ : 0 ≤ J := add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) ht.1.le) (integral_nonneg fun _ ↦ sq_nonneg _))) (mul_nonneg R.hs.le hE)
  have hc₀ := Q.positive i hi
  have hDs : 0 ≤ D*(1+C)/Q.c i*J := by positivity
  have hN : ‖z‖*Real.sqrt (6+4*M) ≤ Real.sqrt (D*(6+4*M)*(1+C)/Q.c i*J) := by
    refine (mul_le_mul_of_nonneg_right hZ (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← Real.sqrt_mul hDs]
    congr 1
    ring
  intro F
  let G := tangentRankThreeForget n (smoothRankThreeTangentProject hn F)
  have hFT : TangentRankThree G.val := rankThreeTangentProject_tangent hn F.val
  have hProj := weighted_normalCurl_tangent_test hn h hW hH.1.aestronglyMeasurable hHB
    (fun δ hδ ↦ by
      obtain ⟨χ,hχ,hχB,hχA⟩ := hApprox δ hδ
      exact ⟨χ,hχ,hχB,fun x hx ↦ (hχA x hx).1⟩) F
  change (∫ x,H x*normalTensorSobolevPair ρ W A dW F.val x ∂round n) =
    ∫ x,H x*normalTensorSobolevPair ρ W A dW G.val x ∂round n at hProj
  change |∫ x,H x*normalTensorSobolevPair ρ W A dW F.val x ∂round n| ≤
    Real.sqrt (D*(6+4*M)*(1+C)/Q.c i*J)*‖rankThreeSobolevJet n t F‖
  rw [hProj]
  exact (hComp G hFT).trans (mul_le_mul hN (tangentRankThree_project_jet_contraction hn ht.1.le F)
    (norm_nonneg _) (Real.sqrt_nonneg _))

end YauGap.Geometry
