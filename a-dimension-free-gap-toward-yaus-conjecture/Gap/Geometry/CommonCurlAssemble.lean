module

public import Gap.Geometry.CommonCurlProductM10
public import Gap.Geometry.CommonCutoffCurlCost
public import Gap.Geometry.WeakCurlCostMeasurable
public import Gap.Geometry.CommonCurlSummation
public import Gap.Angular.ActualCommonCurlDistribution

/-! # The norm of the actual common localized curl from its physical source terms -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

private theorem norm_le_of_dense_inner_bound {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : X → E} (hJ : DenseRange j) (v : E) {N : ℝ} (hN : 0 ≤ N)
    (h : ∀ x, |⟪v,j x⟫_ℝ| ≤ N*‖j x‖) : ‖v‖ ≤ N := by
  have hC : IsClosed {y : E | |⟪v,y⟫_ℝ| ≤ N*‖y‖} :=
    isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
  have hR : range j ⊆ {y : E | |⟪v,y⟫_ℝ| ≤ N*‖y‖} := by
    rintro _ ⟨x,rfl⟩
    exact h x
  have hV : |⟪v,v⟫_ℝ| ≤ N*‖v‖ := closure_minimal hR hC (hJ v)
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at hV
  by_cases hp : 0 < ‖v‖
  · exact le_of_mul_le_mul_right hV hp
  · exact (le_of_not_gt hp).trans hN

theorem rankThreeSobolevJet_norm_antitone {u t : ℝ} (hu : 0 < u) (hut : u ≤ t)
    (F : SmoothRankThreeFields n) : ‖rankThreeSobolevJet n t F‖ ≤ ‖rankThreeSobolevJet n u F‖ := by
  rw [rankThreeSobolevJet_norm (hu.le.trans hut),rankThreeSobolevJet_norm hu.le]
  unfold rankThreeRoundH1
  apply Real.sqrt_le_sqrt
  gcongr


set_option maxHeartbeats 1350000 in
theorem actual_common_curl_norm (B : Transport.Range S c C T) {t h : ℝ}
    (ht : t ∈ Ioc 0 T) (hh : h ∈ Ioc 0 1) (hsmall : h*t ≤ 1)
    {H g : Amb n → ℝ} {dH d : Amb n → Amb n} (hH : VolumeHOne H dH)
    (hH₁ : ∀ᵐ x ∂round n, |H x| ≤ 1) (hg : VolumeHOne g d)
    (he : g =ᵐ[round n] fun x => S.weight x*H x)
    (he' : d =ᵐ[round n] fun x => H x • Transport.commonGradient S x+S.weight x • dH x)
    (hOut : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → dH x = 0)
    (N : ι → ℝ) (hN : ∀ i ∈ S.indices, 0 ≤ N i)
    (hComp : ∀ i ∈ S.indices, ∀ F : SmoothRankThreeFields n,
      |∫ x,H x*normalTensorSobolevPair ρ (S.component i).weight A
        (obstacleWeightedGrad (S.component i).b p (S.component i).u) F.val x ∂round n| ≤
          N i*‖rankThreeSobolevJet n t F‖) :
    let Z := roundWeakCurl hn (weakNormalChargeTensor hn pair hg) (mul_pos hh.1 ht.1) hsmall
    let M := ∫ x in centralBand c C s S.scale t, commonCutoffRootCost S dH x ∂weighted ρ
    ‖Z‖ ≤ (∑ i ∈ S.indices,S.c i*N i)+
      Real.sqrt (4*Components.traceConstant C*s*h^(49/100 : ℝ)*M) := by
  intro Z M
  let l := h*t
  have hl : 0 < l := mul_pos hh.1 ht.1
  have hlt : l ≤ t := mul_le_of_le_one_left ht.1.le hh.2
  let D := 4*Components.traceConstant C*s*h^(49/100 : ℝ)*M
  have hM : 0 ≤ M := by
    apply integral_nonneg_of_ae
    exact ae_restrict_of_ae (pair.2.2.1.2.1.mono fun x hx =>
      mul_nonneg ((S.weight_bounded B.hs.le).1 x) ((pair.2.2.2 x hx).2.1.2.2.1 _))
  have hC : 0 ≤ Components.traceConstant C := Components.traceConstant_nonneg (B.hc.trans_le B.hcc).le
  have hD : 0 ≤ D := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) B.hs.le) (Real.rpow_nonneg hh.1.le _)) hM
  let V := ∑ i ∈ S.indices,S.c i*N i
  have hV : 0 ≤ V := Finset.sum_nonneg fun i hi => mul_nonneg (S.positive i hi).le (hN i hi)
  refine norm_le_of_dense_inner_bound (rankThreeSobolevJet_dense n l) Z (add_nonneg hV (Real.sqrt_nonneg _)) ?_
  intro F
  let U := centralBand c C s S.scale t
  let P := tangentRankThreeForget n (smoothRankThreeTangentProject hn F)
  have hFT : TangentRankThree P.val := rankThreeTangentProject_tangent hn F.val
  have hPJ := tangentRankThree_project_jet_contraction hn hl.le F
  have hW : ⟪Z,rankThreeSobolevJet n l F⟫_ℝ = ⟪Z,rankThreeSobolevJet n l P⟫_ℝ := by
    rw [← real_inner_comm Z (rankThreeSobolevJet n l F),← real_inner_comm Z (rankThreeSobolevJet n l P)]
    simp only [Z,roundWeakCurl_eq]
    exact (weakCurl_tangent_test hn (smoothRankThree F) (weakNormalChargeTensor hn pair hg)).symm
  rw [hW,weakNormalCurl_pair hn pair hg hl hsmall,common_normal_curl_finite_product S B.hs hH hH₁ hg he he']
  let I i := ∫ x,H x*normalTensorSobolevPair ρ (S.component i).weight A
        (obstacleWeightedGrad (S.component i).b p (S.component i).u) P.val x ∂round n
  let K := ∫ x,S.weight x*⟪P.val x,wedgeRankThree (dH x) (complement A x)⟫_ℝ ∂weighted ρ
  change |(∑ i ∈ S.indices,S.c i*I i)+K| ≤ _
  have hK : |K| ≤ Real.sqrt D*‖rankThreeSobolevJet n l P‖ := by
    have hU : MeasurableSet U := Transport.band_measurable S B.hs.le c C t
    have hEq : K = ∫ x in U,S.weight x*⟪wedgeRankThree (dH x) (complement A x),P.val x⟫_ℝ ∂weighted ρ := by
      rw [← integral_indicator hU]
      apply integral_congr_ae
      filter_upwards [hOut] with x hx
      by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem hxU,real_inner_comm]
      · rw [Set.indicator_of_notMem hxU]
        have hzero := hx hxU
        change S.weight x*⟪P.val x,wedgeTensorFirstLinear (complement A x) (dH x)⟫_ℝ = 0
        rw [hzero,map_zero,inner_zero_right,mul_zero]
    have hBound := (actual_common_cutoff_curl_cost B ht hh hsmall hH P hFT).2
    rw [← hEq] at hBound
    change K^2 ≤ D*‖rankThreeSobolevJet n l P‖^2 at hBound
    rw [← Real.sq_sqrt hD,← mul_pow,← sq_abs K] at hBound
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hBound
  have hSum : |∑ i ∈ S.indices,S.c i*I i| ≤ V*‖rankThreeSobolevJet n l P‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold V
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul,abs_of_pos (S.positive i hi),mul_assoc]
    have hComp' : |I i| ≤ N i*‖rankThreeSobolevJet n t P‖ := hComp i hi P
    exact mul_le_mul_of_nonneg_left (hComp'.trans (mul_le_mul_of_nonneg_left
      (rankThreeSobolevJet_norm_antitone hl hlt P) (hN i hi))) (S.positive i hi).le
  calc
    _ ≤ V*‖rankThreeSobolevJet n l P‖+Real.sqrt D*‖rankThreeSobolevJet n l P‖ :=
      (abs_add_le _ _).trans (add_le_add hSum hK)
    _ = (V+Real.sqrt D)*‖rankThreeSobolevJet n l P‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPJ (add_nonneg hV (Real.sqrt_nonneg _))

end YauGap.Geometry
