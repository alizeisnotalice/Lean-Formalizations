module

public import Gap.Angular.ActualCommonHighCutoffBoundedJet

public import Gap.Angular.ActualSingleW16Partition
public import Gap.Angular.ActualHighCutoffJet
public import Gap.Angular.RoundCurrentJet
public import Gap.Geometry.CommonCurlProductM10

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The finite dyadic partition of the genuine common moving level
recovers the entire retained physical high endpoint. -/
theorem actual_common_high_sources_unpartition
    {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
    (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U)
    (hshort : (2^57:ℝ)*Real.exp 1920000*t^30 ≤ 1)
    (W : Amb n → ℝ) (dW : Amb n → Amb n) (hW : VolumeHOne W dW)
    {M : ℝ} (hM : 0 ≤ M) (hWB : ∀ᵐ x ∂round n, |W x| ≤ M)
    (Y₃ Y₁ : ℤ → rankThreeSobolevSpace n t) :
    let v := Q.scale t
    let H x := 1-sharpHighMovingCutoff s t v x
    let dH x := -gradS (sharpHighMovingCutoff s t v) x
    let G := W*H
    let dG x := H x • dW x+W x • dH x
    let active j := (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1
    (∀ j, active j → RankOne.IsWeakVector hn (Y₁ j)) →
    (∀ j, active j → ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n t F,Y₃ j⟫_ℝ =
      ∫ x,movingDualBandCutoff s v j x*normalTensorSobolevPair ρ G A dG F.val x ∂round n) →
    (∀ j, active j → ∀ F : RankOne.SmoothTangent n, ⟪Y₁ j,rankThreeSobolevJet n t (RankOne.smoothEmbed n F)⟫_ℝ =
      ∫ x,⟪(movingDualBandCutoff s v j x*ρ x) • A x (dG x),F.val x⟫_ℝ ∂round n) →
    (∀ j, ¬ active j → Y₃ j = 0 ∧ Y₁ j = 0) →
    ∃ I : Finset ℤ,
      (∀ j ∉ I, Y₃ j = 0 ∧ Y₁ j = 0) ∧
      (∀ F : SmoothRankThreeFields n, ⟪∑ j ∈ I,Y₃ j,rankThreeSobolevJet n t F⟫_ℝ =
        ∫ x,normalTensorSobolevPair ρ G A dG F.val x ∂round n) ∧
      (∀ F : RankOne.SmoothTangent n, ⟪∑ j ∈ I,Y₁ j,rankThreeSobolevJet n t (RankOne.smoothEmbed n F)⟫_ℝ =
        ∫ x,⟪ρ x • A x (dG x),F.val x⟫_ℝ ∂round n) ∧ RankOne.IsWeakVector hn (∑ j ∈ I,Y₁ j) := by
  dsimp only
  intro hY₁ hPair₃ hPair₁ hInactive
  let v := Q.scale t
  let H x := 1-sharpHighMovingCutoff s t v x
  let dH x := -gradS (sharpHighMovingCutoff s t v) x
  let G := W*H
  let dG x := H x • dW x+W x • dH x
  let active (j : ℤ) := (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1
  let χ x j := movingDualBandCutoff s v j x
  obtain ⟨L,hL⟩ := smoothTransition_lipschitz
  obtain ⟨hH,_,_,hHD⟩ := actual_common_high_cutoff_bounded_jet Q hs ht htU hL
  change VolumeHOne H dH at hH
  have hp (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 < v x :=
    (Q.temporal hs hx ht htU).1
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  have hv := (Q.spatial hs ht
    (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  obtain ⟨I,hI⟩ := exists_single_moving_partition_at (s := s) hv hp
  have hId (j : ℤ) (hj : ¬ active j) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hχ : χ x j ≠ 0) : G x = 0 ∧ dG x = 0 := by
    have htR := kept_high_band_activates hs ht hshort j (hp x hx) hχ hj
    have hZ : H x = 0 := by
      change 1-sharpHighScalarCutoff (s/t^18) (v x) = 0
      rw [sharpHighScalarCutoff_high (div_pos hs (pow_pos ht _)) htR.le,sub_self]
    have hdZ : dH x = 0 := hHD x hx fun hT ↦ htR.not_ge hT.2
    change W x*H x = 0 ∧ H x • dW x+W x • dH x = 0
    simp [hZ,hdZ]
  have hWeak (j : ℤ) : RankOne.IsWeakVector hn (Y₁ j) := by
    by_cases hj : active j
    · exact hY₁ j hj
    · intro F
      rw [(hInactive j hj).2,inner_zero_left,inner_zero_left]
  have hAll₃ (j : ℤ) (F : SmoothRankThreeFields n) : ⟪rankThreeSobolevJet n t F,Y₃ j⟫_ℝ =
      ∫ x,χ x j*normalTensorSobolevPair ρ G A dG F.val x ∂round n := by
    by_cases hj : active j
    · exact hPair₃ j hj F
    · rw [(hInactive j hj).1,inner_zero_right,← integral_zero (μ := round n) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      by_cases hχ : χ x j = 0
      · rw [hχ,zero_mul]
      · obtain ⟨hG,hdG⟩ := hId j hj x hx hχ
        rw [normalTensorSobolevPair_coeffs,hG,hdG]
        simp
  have hAll₁ (j : ℤ) (F : RankOne.SmoothTangent n) : ⟪Y₁ j,rankThreeSobolevJet n t (RankOne.smoothEmbed n F)⟫_ℝ =
      ∫ x,χ x j*⟪ρ x • A x (dG x),F.val x⟫_ℝ ∂round n := by
    by_cases hj : active j
    · have hP := hPair₁ j hj F
      change _ = ∫ x,⟪(χ x j*ρ x) • A x (dG x),F.val x⟫_ℝ ∂round n at hP
      exact hP.trans (integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_smul_left,real_inner_smul_left,mul_assoc]))
    · rw [(hInactive j hj).2,inner_zero_left,← integral_zero (μ := round n) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      by_cases hχ : χ x j = 0
      · rw [hχ,zero_mul]
      · obtain ⟨_,hdG⟩ := hId j hj x hx hχ
        rw [hdG,map_zero,smul_zero,inner_zero_left,mul_zero]
  have hHB : ∀ᵐ x ∂round n, |H x| ≤ 1 := ae_of_all _ fun x ↦ by
    have hh := sharpHighScalarCutoff_mem_Icc (s/t^18) (v x)
    change |1-sharpHighScalarCutoff (s/t^18) (v x)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hh.2)]
    exact sub_le_self _ hh.1
  have hG : VolumeHOne G dG := volumeHOne_mul_bounded hW hH hM zero_le_one hWB hHB
  have hχBM (j : ℤ) : Measurable (fun x ↦ χ x j) := (movingDualBandBump_smooth j).continuous.measurable.comp
    (((Real.measurable_log.comp hv.measurable).sub_const _).div_const _)
  have hχBB (j : ℤ) (x : Amb n) : ‖χ x j‖ ≤ 1 := by
    have hb := movingDualBandBump_bounds j ((Real.log (v x)-Real.log s)/Real.log 2)
    change ‖movingDualBandBump j ((Real.log (v x)-Real.log s)/Real.log 2)‖ ≤ 1
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  have hR := round_current_memLp h hG.2.1
  have hRI (F : RankOne.SmoothTangent n) : Integrable (fun x ↦ ⟪ρ x • A x (dG x),F.val x⟫_ℝ) (round n) := by
    let R x := ρ x • A x (dG x)
    have hF := memLp_roundSupport (round_support n) (RankOne.smoothTangent F).1.continuous
    apply (L2.integrable_inner (hR.toLp R) (hF.toLp F.val)).congr
    filter_upwards [hR.coeFn_toLp,hF.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have hOff (j : ℤ) (hj : j ∉ I) : Y₃ j = 0 ∧ Y₁ j = 0 := by
    constructor
    · apply denseHilbert_dual_unique (rankThreeSobolevJet n t) (rankThreeSobolevJet_dense n t)
      intro F
      rw [real_inner_comm (rankThreeSobolevJet n t F) (Y₃ j),hAll₃,inner_zero_left,← integral_zero (μ := round n) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      rw [show χ x j = 0 from (hI x hx).2 j hj,zero_mul]
    · apply denseHilbert_dual_unique (rankThreeSobolevJet n t) (rankThreeSobolevJet_dense n t)
      intro F
      rw [inner_zero_left,hWeak j F]
      change ⟪Y₁ j,rankThreeSobolevJet n t (RankOne.smoothEmbed n (RankOne.tangentReduce hn F))⟫_ℝ = 0
      rw [hAll₁,← integral_zero (μ := round n) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      rw [show χ x j = 0 from (hI x hx).2 j hj,zero_mul]
  refine ⟨I,hOff,?_,?_,?_⟩
  · intro F
    rw [real_inner_comm (rankThreeSobolevJet n t F) (∑ j ∈ I,Y₃ j),inner_sum]
    simp_rw [hAll₃]
    rw [← integral_finsetSum _ (fun j _ ↦ (normalTensorSobolevPair_integrable h hG F).bdd_mul
      (hχBM j).aestronglyMeasurable (ae_of_all _ (hχBB j)))]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [← Finset.sum_mul,show (∑ j ∈ I,χ x j) = 1 from (hI x hx).1,one_mul]
  · intro F
    rw [sum_inner]
    simp_rw [hAll₁]
    rw [← integral_finsetSum _ (fun j _ ↦ (hRI F).bdd_mul (hχBM j).aestronglyMeasurable (ae_of_all _ (hχBB j)))]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [← Finset.sum_mul,show (∑ j ∈ I,χ x j) = 1 from (hI x hx).1,one_mul]
  · intro F
    rw [sum_inner,sum_inner]
    exact Finset.sum_congr rfl (fun j _ ↦ hWeak j F)

end YauGap.Geometry
