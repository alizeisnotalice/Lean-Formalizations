module

public import Gap.Angular.ActualCommonCurlDistribution
public import Gap.Angular.CommonScaleCutoffApprox
public import Gap.Angular.WeakCurlUniformCutoff
public import Gap.Geometry.CommonCurlComponentTime

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The actual moving-scale factor localizes the weak curl of each positive
constituent. This is the pointwise dual bound after passing through smooth
spherical approximants, with exactly the three costs integrated in M10. -/
theorem actual_common_scale_component_curl (hn₂ : 2 ≤ n)
    (Q : CommonPhysicalSources hn p h s ι) {c ci Ci C T : ℝ}
    (R : Transport.Range Q c C T) (hci : c < ci) (hii : ci ≤ Ci) (hCi : Ci < C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hF : ∀ r, |f r| ≤ 1)
    (hSupp : ∀ r ∉ Icc ci Ci, f r = 0)
    {B : ℝ} (hB : 0 ≤ B) (hDeriv : ∀ r, |deriv f r| ≤ B)
    {i : ι} (hi : i ∈ Q.indices) (hε₁ : (Q.component i).ε ≤ 1) (hb : 0 < (Q.component i).b)
    (hq₀ : weightedH2Value p (Q.component i).q ≠ 0)
    (hXq : ∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s (Q.component i).q x| ≤ (Q.component i).M)
    (y : RoundDomain n) :
    let O := Q.component i
    let W := O.weight
    let dW := obstacleWeightedGrad O.b p O.u
    ∃ D ≥ 0, ∀ {t : ℝ}, t ∈ Ioc 0 T → t ≤ 1 →
      let S := centralBand c C s Q.scale t
      let J := (∫ x in S,hsSq (componentCorrected O y x) ∂round n)+
        s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+s*(∫ x in S,componentCurlEnergy O x ∂weighted ρ)
      ∃ z : rankThreeSobolevSpace n t, ‖z‖^2 ≤ D*(1+C)*J ∧
        ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n t F,z⟫_ℝ =
          ∫ x,commonScaleFactor Q f t x*normalTensorSobolevPair ρ W A dW F.val x ∂round n := by
  let O := Q.component i
  let W := O.weight
  let dW := obstacleWeightedGrad O.b p O.u
  let c' := (c+ci)/2
  let C' := (C+Ci)/2
  let bnd := B*(68*C'+1)
  have hc' : c < c' := by dsimp [c']; linarith only [hci]
  have hc'' : c' < ci := by dsimp [c']; linarith only [hci]
  have hC' : Ci < C' := by dsimp [C']; linarith only [hCi]
  have hC'' : C' < C := by dsimp [C']; linarith only [hCi]
  have hC'₀ : 0 ≤ C' := (((R.hc.trans hci).le.trans hii).trans hC'.le)
  have hbnd : 0 ≤ bnd := by unfold bnd; positivity
  obtain ⟨D,hD,P,hP,hLoc⟩ := actual_common_component_curl_distribution hn₂ Q R.hs hi hbnd hε₁ hb hq₀ hXq y
  have hW := common_component_HOne O R.hs
  have hWP : P = weakNormalChargeTensor hn h hW := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hP,weakNormalChargeTensor_ae hn h hW] with x hx hy
    rw [hx,hy]
    change W x • tensorCoordinates (ρ x • complement A x) =
      tensorCoordinates ((ρ x*W x) • complement A x)
    rw [map_smul,map_smul,smul_smul,mul_comm (W x)]
  have hEq (F : SmoothRankThreeFields n) :
      curlAgainstSmooth hn (smoothRankThree F) P =
        ∫ x,normalTensorSobolevPair ρ W A dW F.val x ∂round n := by
    rw [hWP,← roundWeakCurl_eq (ht := zero_lt_one) (ht₁ := le_rfl),real_inner_comm]
    exact weakNormalCurl_pair hn h hW zero_lt_one le_rfl F
  refine ⟨D,hD,?_⟩
  intro t ht ht₁
  let S := centralBand c C s Q.scale t
  let J := (∫ x in S,hsSq (componentCorrected O y x) ∂round n)+
    s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+s*(∫ x in S,componentCurlEnergy O x ∂weighted ρ)
  let H := commonScaleFactor Q f t
  let N := Real.sqrt (D*(1+C)*J)
  have htU : t ≤ Q.U := by have hU := (R.time ht).1; linarith only [ht.1,hU]
  have hHm : AEStronglyMeasurable H (round n) :=
    ((commonScaleFactor_borel Q R.hs hf).1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hHt (x : Amb n) : |H x| ≤ 1 := hF _
  have hH₀ : ∀ᵐ x ∂round n, ‖H x‖ ≤ 1 := ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hHt x
  let l := weakNormalCurlWithWeightOnTests ρ W A dW H hn h hW hHm hH₀
  let G := bnd/Real.sqrt t
  have hG : 0 ≤ G := div_nonneg hbnd (Real.sqrt_nonneg _)
  have hG' : G*Real.sqrt t ≤ bnd := by
    unfold G
    rw [div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr ht.1)]
  have hE : 0 ≤ ∫ x in S,componentCurlEnergy O x ∂weighted ρ := by
    apply integral_nonneg_of_ae
    refine ae_restrict_of_ae ?_
    filter_upwards [obstacleRelativeEnergy_nonneg p h O.u O.b,h.2.2.1.2.1] with x hx hxR
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
  have hC : 0 ≤ C := R.hc.le.trans R.hcc
  have hJ : 0 ≤ J := add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) ht.1.le) (integral_nonneg fun _ ↦ sq_nonneg _)))
      (mul_nonneg R.hs.le hE)
  have hN : 0 ≤ D*(1+C)*J := by positivity
  have hBound (F : SmoothRankThreeFields n) : |l F| ≤ N*‖rankThreeSobolevJet n t F‖ := by
    apply normalTensorSobolevPair_uniform_cutoff_bound h hW F hHm
    intro δ hδ
    obtain ⟨χ,hχ,hχB,hχA⟩ := actual_common_scale_cutoff_uniform_approx Q R.hs (R.hc.trans hc') hc'' hii hC'
      ht.1 ht₁ htU hf hF hSupp hB hDeriv hδ
    have hχG (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖gradS χ x‖ ≤ G := (hχA x hx).2.2
    obtain ⟨z,hZ,hPair⟩ := hLoc R hc' hC'' ht ht₁ hG hG' hχ (fun x _ ↦ hχB x) hχG
      (fun x hx ↦ (hχA x hx).2.1)
    have he := hPair F
    have hh := hEq (rankThreeSmoothMul hχ F)
    change curlAgainstSmooth hn (hχ.smul (smoothRankThree F)) P =
      ∫ x,normalTensorSobolevPair ρ W A dW (fun y ↦ χ y • F.val y) x ∂round n at hh
    rw [hh] at he
    simp_rw [normalTensorSobolevPair_scalar_test] at he
    have hz : ‖z‖ ≤ N := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      rw [Real.sq_sqrt hN]
      exact hZ
    refine ⟨χ,hχ,hχB,(fun x hx ↦ (hχA x hx).1),?_⟩
    rw [← he]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (mul_comm _ _))
  obtain ⟨z,hz,he⟩ := exists_hilbert_test_of_linear_bound (rankThreeSobolevJet n t) l (Real.sqrt_nonneg _) hBound
  have hz' := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Real.sq_sqrt hN] at hz'
  exact ⟨z,hz',he⟩

end YauGap.Geometry
