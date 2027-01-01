module

public import Gap.Angular.ActualCommonLocalCurl
public import Gap.Angular.AmbientBandLocalization
public import Gap.Angular.WeakCurlTangentTest

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- A tangent-test bound for multiplication of the true weak curl by a
smooth scalar cutoff gives the same bound in the full dual volume graph. -/
theorem localized_weak_curl_riesz (hn : 0 < n) {t N : ℝ} (ht : 0 < t) (hN : 0 ≤ N)
    (P : smoothTensorLTwoSpace n) {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hBound : ∀ F : SmoothRankThreeFields n, TangentRankThree F.val →
      |curlAgainstSmooth hn (hχ.smul (smoothRankThree F)) P| ≤ N*‖rankThreeSobolevJet n t F‖) :
    ∃ z : rankThreeSobolevSpace n t, ‖z‖ ≤ N ∧
      ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n t F,z⟫_ℝ =
        curlAgainstSmooth hn (hχ.smul (smoothRankThree F)) P := by
  let f := (curlOfTensorOnSmoothTests hn P).comp (rankThreeSmoothMul hχ)
  apply exists_hilbert_test_of_linear_bound (rankThreeSobolevJet n t) f hN
  intro F
  let G := tangentRankThreeForget n (smoothRankThreeTangentProject hn F)
  have hFT : TangentRankThree G.val := rankThreeTangentProject_tangent hn F.val
  have hEq (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      rankThreeTangentProject (χ • F.val) x = (χ • G.val) x := by
    change rankThreePullback (proj x) (χ x • F.val x) = χ x • rankThreePullback (proj x) (F.val x)
    exact map_smul _ _ _
  have hSame : curlAgainstSmooth hn (hχ.smul (smoothRankThree F)) P =
      curlAgainstSmooth hn (hχ.smul (smoothRankThree G)) P :=
    (weakCurl_tangent_test hn _ P).symm.trans
      (curlAgainstSmooth_congr_round hn _ _ hEq P)
  have hc := tangentRankThree_project_jet_contraction hn ht.le F
  change |curlAgainstSmooth hn (hχ.smul (smoothRankThree F)) P| ≤ N*‖rankThreeSobolevJet n t F‖
  rw [hSame]
  exact (hBound G hFT).trans (mul_le_mul_of_nonneg_left hc hN)

/-- A strict inner spherical cutoff localizes the actual M10 curl estimate
with exactly the outer-band budget, even if the given ambient
representative has no support restriction outside the sphere. -/
theorem actual_common_component_curl_distribution (hn₂ : 2 ≤ n)
    (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {i : ι} (hi : i ∈ Q.indices) {bnd : ℝ} (hbnd : 0 ≤ bnd)
    (hε₁ : (Q.component i).ε ≤ 1) (hb : 0 < (Q.component i).b)
    (hq₀ : weightedH2Value p (Q.component i).q ≠ 0)
    (hXq : ∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s (Q.component i).q x| ≤ (Q.component i).M)
    (y : RoundDomain n) :
    let O := Q.component i
    let W := O.weight
    let T₀ x := ρ x • complement A x
    let Z x := s • roundH2Hess y x+weightedH2Value p O.q x • T₀ x
    let E x := obstacleRelativeEnergy O.b p A O.u x+
      O.b⁻¹^2*O.M^4*⟪A x (roundH2Gradient O.q x),roundH2Gradient O.q x⟫_ℝ
    ∃ D ≥ 0, ∃ P : smoothTensorLTwoSpace n,
      P.val =ᵐ[round n] (fun x ↦ W x • tensorCoordinates (T₀ x)) ∧
      ∀ {c ci Ci C R : ℝ}, Transport.Range Q c C R → c < ci → Ci < C →
      ∀ {t G : ℝ}, t ∈ Ioc 0 R → t ≤ 1 → 0 ≤ G → G*Real.sqrt t ≤ bnd →
      let S := centralBand c C s Q.scale t
      let J := (∫ x in S,hsSq (Z x) ∂round n)+s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+
        s*(∫ x in S,E x ∂weighted ρ)
      ∀ {χ₀ : Amb n → ℝ}, ∀ hχ₀ : ContDiff ℝ ∞ χ₀,
      (∀ x, ‖x‖ = Real.sqrt n → |χ₀ x| ≤ 1) →
      (∀ x, ‖x‖ = Real.sqrt n → ‖gradS χ₀ x‖ ≤ G) →
      (∀ x, ‖x‖ = Real.sqrt n → x ∉ centralBand ci Ci s Q.scale t → χ₀ x = 0) →
      ∃ z : rankThreeSobolevSpace n t, ‖z‖^2 ≤ D*(1+C)*J ∧
        ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n t F,z⟫_ℝ =
          curlAgainstSmooth hn (hχ₀.smul (smoothRankThree F)) P := by
  let O := Q.component i
  let T₀ x := ρ x • complement A x
  let Z x := s • roundH2Hess y x+weightedH2Value p O.q x • T₀ x
  let E x := obstacleRelativeEnergy O.b p A O.u x+
    O.b⁻¹^2*O.M^4*⟪A x (roundH2Gradient O.q x),roundH2Gradient O.q x⟫_ℝ
  obtain ⟨D,hD,P,hP,hLoc⟩ := actual_common_component_curl_on_band hn₂ Q hs hi hbnd hε₁ hb hq₀ hXq y
  refine ⟨D,hD,P,hP,?_⟩
  intro c ci Ci C R B hci hCi t G ht ht₁ hG hGg
  let S := centralBand c C s Q.scale t
  let J := (∫ x in S,hsSq (Z x) ∂round n)+s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+
    s*(∫ x in S,E x ∂weighted ρ)
  change ∀ {χ₀ : Amb n → ℝ}, ∀ hχ₀ : ContDiff ℝ ∞ χ₀,
    (∀ x, ‖x‖ = Real.sqrt n → |χ₀ x| ≤ 1) →
    (∀ x, ‖x‖ = Real.sqrt n → ‖gradS χ₀ x‖ ≤ G) →
    (∀ x, ‖x‖ = Real.sqrt n → x ∉ centralBand ci Ci s Q.scale t → χ₀ x = 0) →
    ∃ z : rankThreeSobolevSpace n t, ‖z‖^2 ≤ D*(1+C)*J ∧
      ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n t F,z⟫_ℝ =
        curlAgainstSmooth hn (hχ₀.smul (smoothRankThree F)) P
  intro χ₀ hχ₀ hχ₀B hχ₀G hχ₀S
  have htU : t ≤ Q.U := by have hU := (B.time ht).1; linarith only [ht.1,hU]
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
    (Real.sqrt_nonneg _)
  have hv := (Q.spatial hs ht.1 htU
    (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  obtain ⟨χ,ζ,hχ,hζ,hEq,hζ₀,hχS,hζS,hId,hDeriv⟩ :=
    ambient_localization_of_round_band hv (mul_lt_mul_of_pos_right hci hs) (mul_lt_mul_of_pos_right hCi hs)
      hχ₀ hχ₀S
  have hχB (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |χ x| ≤ 1 := by rw [hEq x hx]; exact hχ₀B x hx
  have hχG (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖gradS χ x‖ ≤ G := by
    rw [gradS_congr_round hn hχ hχ₀ hEq hx]
    exact hχ₀G x hx
  let N := Real.sqrt (D*(1+C)*J)
  have hE : 0 ≤ ∫ x in S,E x ∂weighted ρ := by
    apply integral_nonneg_of_ae
    refine ae_restrict_of_ae ?_
    filter_upwards [obstacleRelativeEnergy_nonneg p h O.u O.b,h.2.2.1.2.1] with x hx hxR
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
  have hC : 0 ≤ C := B.hc.le.trans B.hcc
  have hJ : 0 ≤ J := add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) ht.1.le) (integral_nonneg fun _ ↦ sq_nonneg _))) (mul_nonneg hs.le hE)
  have hN : 0 ≤ D*(1+C)*J := by positivity
  have hSq (F : SmoothRankThreeFields n) (hFT : TangentRankThree F.val) :
      (curlAgainstSmooth hn (hχ.smul (smoothRankThree F)) P)^2 ≤ D*(1+C)*J*‖rankThreeSobolevJet n t F‖^2 :=
    hLoc B ht ht₁ hG hGg hχ hζ hχB hχG (fun x _ ↦ by rw [abs_of_nonneg (hζ₀ x).1]; exact (hζ₀ x).2)
      hχS hζS hId (fun x _ ↦ hDeriv x) F hFT
  have hBound (F : SmoothRankThreeFields n) (hFT : TangentRankThree F.val) :
      |curlAgainstSmooth hn (hχ₀.smul (smoothRankThree F)) P| ≤ N*‖rankThreeSobolevJet n t F‖ := by
    have he : curlAgainstSmooth hn (hχ.smul (smoothRankThree F)) P =
        curlAgainstSmooth hn (hχ₀.smul (smoothRankThree F)) P :=
      curlAgainstSmooth_congr_round hn _ _ (fun x hx ↦ by
        change χ x • F.val x = χ₀ x • F.val x
        rw [hEq x hx]) P
    rw [← he]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    rw [sq_abs,mul_pow,Real.sq_sqrt hN]
    exact hSq F hFT
  obtain ⟨z,hZ,hZeq⟩ := localized_weak_curl_riesz hn ht.1 (Real.sqrt_nonneg _) P hχ₀ hBound
  have hz := pow_le_pow_left₀ (norm_nonneg _) hZ 2
  rw [Real.sq_sqrt hN] at hz
  exact ⟨z,hz,hZeq⟩

end YauGap.Geometry
