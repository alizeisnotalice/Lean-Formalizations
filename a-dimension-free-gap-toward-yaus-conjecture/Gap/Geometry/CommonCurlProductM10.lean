module

public import Gap.Geometry.CommonWeakCurlTrajectory
public import Gap.Angular.ActualCommonWeightHOne

/-! # The common weak curl splits into localized component curls and a collective derivative -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def normalCurlValueCoeff (ρ : Amb n → ℝ) (A : Amb n → End n) (F : Amb n → RankThree n) (x : Amb n) :=
  ρ x*⟪F x,roundCurlRankThree (complement A) x⟫_ℝ +
    ⟪gradS ρ x,wedgeTestVector (complement A x) (F x)⟫_ℝ

def normalCurlGradCoeff (ρ : Amb n → ℝ) (A : Amb n → End n) (F : Amb n → RankThree n) (x : Amb n) :=
  ρ x • wedgeTestVector (complement A x) (F x)

theorem normalTensorSobolevPair_coeffs {g : Amb n → ℝ} {d : Amb n → Amb n}
    (F : Amb n → RankThree n) (x : Amb n) :
    normalTensorSobolevPair ρ g A d F x = g x*normalCurlValueCoeff ρ A F x+
      ⟪d x,normalCurlGradCoeff ρ A F x⟫_ℝ := by
  unfold normalTensorSobolevPair normalCurlValueCoeff normalCurlGradCoeff
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right]
  ring

theorem normalTensorSobolevPair_integrable (pair : SmoothPair ρ A)
    {g : Amb n → ℝ} {d : Amb n → Amb n} (hg : VolumeHOne g d)
    (F : SmoothRankThreeFields n) : Integrable (normalTensorSobolevPair ρ g A d F.val) (round n) := by
  let μ := round n
  let U := normalCurlValueCoeff ρ A F.val
  let V := normalCurlGradCoeff ρ A F.val
  have hF := smoothRankThree F
  have hB := contDiff_proj.sub pair.2.1
  have hWedge := wedgeTestVector_continuous hB.continuous hF.continuous
  have hU : Continuous U :=
    (pair.1.continuous.mul (hF.continuous.inner (roundCurlRankThree_contDiff hB).continuous)).add
      ((contDiff_gradS pair.1).continuous.inner hWedge)
  have hV : Continuous V := pair.1.continuous.smul hWedge
  have hUi : Integrable (fun x => g x*U x) μ :=
    memLp_one_iff_integrable.mp (hg.1.mul (memLp_roundSupport (round_support n) hU))
  have hVm := memLp_roundSupport (round_support n) hV
  have hVi : Integrable (fun x => ⟪d x,V x⟫_ℝ) μ := by
    apply (L2.integrable_inner (hg.2.1.toLp d) (hVm.toLp V)).congr
    filter_upwards [hg.2.1.coeFn_toLp,hVm.coeFn_toLp] with x hx hy
    rw [hx,hy]
  exact (hUi.add hVi).congr (ae_of_all _ fun x => (normalTensorSobolevPair_coeffs F.val x).symm)

variable {s : ℝ} {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_component_HOne (O : CommonObstacle hn p pair s) (hs : 0 < s) :
    VolumeHOne O.weight (obstacleWeightedGrad O.b p O.u) := by
  have hU : ∀ᵐ x ∂weighted ρ, weightedH2Value p O.u x ≤ O.M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le O.ε_pos.le O.obstacle_eq,O.source_bound] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  exact obstacle_volumeHOne_actual p O.u O.b O.M hU

set_option maxHeartbeats 1250000 in
theorem common_normal_curl_finite_product (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {H g : Amb n → ℝ} {dH d : Amb n → Amb n} (hH : VolumeHOne H dH)
    (hH₁ : ∀ᵐ x ∂round n, |H x| ≤ 1) (hg : VolumeHOne g d)
    (he : g =ᵐ[round n] fun x => S.weight x*H x)
    (he' : d =ᵐ[round n] fun x => H x • Transport.commonGradient S x+S.weight x • dH x)
    (F : SmoothRankThreeFields n) :
    (∫ x,normalTensorSobolevPair ρ g A d F.val x ∂round n) =
      (∑ i ∈ S.indices,S.c i*∫ x,H x*normalTensorSobolevPair ρ (S.component i).weight A
        (obstacleWeightedGrad (S.component i).b p (S.component i).u) F.val x ∂round n)+
      ∫ x,S.weight x*⟪F.val x,wedgeRankThree (dH x) (complement A x)⟫_ℝ ∂weighted ρ := by
  let μ := round n
  let W i := (S.component i).weight
  let D i := obstacleWeightedGrad (S.component i).b p (S.component i).u
  let L x := normalCurlValueCoeff ρ A F.val x
  let V x := normalCurlGradCoeff ρ A F.val x
  let G i x := H x*normalTensorSobolevPair ρ (W i) A (D i) F.val x
  let K x := S.weight x*⟪dH x,V x⟫_ℝ
  have hGi (i : ι) (hi : i ∈ S.indices) : Integrable (G i) μ :=
    (normalTensorSobolevPair_integrable pair (common_component_HOne (S.component i) hs) F).bdd_mul
      hH.1.aestronglyMeasurable (hH₁.mono fun _ hx => by rwa [Real.norm_eq_abs])
  have hVi : MemLp V 2 μ := by
    have hWedge := wedgeTestVector_continuous (continuous_complement pair.2.1.continuous) (smoothRankThree F).continuous
    exact memLp_roundSupport (round_support n) (pair.1.continuous.smul hWedge)
  have hAC : μ ≪ weighted ρ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  obtain ⟨hW₀,hWm,hWb⟩ := S.weight_bounded hs.le
  have hWi : Integrable K μ := by
    have hVpair : Integrable (fun x => ⟪dH x,V x⟫_ℝ) μ := by
      apply (L2.integrable_inner (hH.2.1.toLp dH) (hVi.toLp V)).congr
      filter_upwards [hH.2.1.coeFn_toLp,hVi.coeFn_toLp] with x hx hy
      rw [hx,hy]
    exact hVpair.bdd_mul (hWm.mono_ac hAC) (hAC (hWb.mono fun x hx => by rwa [Real.norm_of_nonneg (hW₀ x)]))
  have hSum : (∫ x,normalTensorSobolevPair ρ g A d F.val x ∂μ) =
      ∫ x,(∑ i ∈ S.indices,S.c i*G i x)+K x ∂μ := by
    apply integral_congr_ae
    filter_upwards [he,he'] with x hx hy
    rw [normalTensorSobolevPair_coeffs,hx,hy,inner_add_left,real_inner_smul_left,real_inner_smul_left,← add_assoc]
    change S.weight x*H x*L x+H x*⟪Transport.commonGradient S x,V x⟫_ℝ+K x = _
    let R i := S.c i*W i x
    have hW : S.weight x = ∑ i ∈ S.indices,R i := rfl
    have hD : ⟪Transport.commonGradient S x,V x⟫_ℝ = ∑ i ∈ S.indices,S.c i*⟪D i x,V x⟫_ℝ := by
      unfold Transport.commonGradient
      rw [sum_inner]
      exact Finset.sum_congr rfl fun _ _ => real_inner_smul_left _ _ _
    rw [hW,hD,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    apply congrArg (fun z : ℝ => z+K x)
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [R,G]
    rw [normalTensorSobolevPair_coeffs]
    change _ = S.c i*(H x*(W i x*L x+⟪D i x,V x⟫_ℝ))
    ring
  rw [hSum,integral_add (integrable_finsetSum _ fun i hi => (hGi i hi).const_mul _) hWi,
    integral_finsetSum _ (fun i hi => (hGi i hi).const_mul _)]
  simp_rw [integral_const_mul]
  apply congrArg₂ (·+·) rfl
  rw [weighted_integral_eq_mul pair]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    unfold K V normalCurlGradCoeff
    rw [real_inner_smul_right,wedgeTestVector_pair]
    ring

end YauGap.Geometry
