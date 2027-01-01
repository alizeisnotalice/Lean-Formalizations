module

public import Gap.Angular.ActualCommonHighSourcesUnpartition

open MeasureTheory Filter Set InnerProductSpace Metric
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Summing just the rank-three dyadic pieces recovers the literal
high-cutoff curl at each positive common time. -/
theorem common_retained_curl_tsum {hn : 0 < n} {p : RoundDensityBounds ρ}
    {h : SmoothPair ρ A} {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) (hshort : (2^57:ℝ)*Real.exp 1920000*t^30 ≤ 1)
    (W : Amb n → ℝ) (dW : Amb n → Amb n) (hW : VolumeHOne W dW)
    {M : ℝ} (hM : 0 ≤ M) (hWB : ∀ᵐ x ∂round n, |W x| ≤ M)
    (Y : ℤ → rankThreeSobolevSpace n t) :
    let v := Q.scale t
    let H x := 1-sharpHighMovingCutoff s t v x
    let dH x := -gradS (sharpHighMovingCutoff s t v) x
    let G := W*H
    let dG x := H x • dW x+W x • dH x
    let active j := (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1
    (∀ j, active j → ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n t F,Y j⟫_ℝ =
      ∫ x,movingDualBandCutoff s v j x*normalTensorSobolevPair ρ G A dG F.val x ∂round n) →
    (∀ j, ¬active j → Y j = 0) →
    VolumeHOne G dG ∧ (∃ I : Finset ℤ, ∀ j ∉ I, Y j = 0) ∧
      ∀ F : SmoothRankThreeFields n, ⟪∑' j,Y j,rankThreeSobolevJet n t F⟫_ℝ =
        ∫ x,normalTensorSobolevPair ρ G A dG F.val x ∂round n := by
  intro v H dH G dG active hPair hInactive
  let χ x j := movingDualBandCutoff s v j x
  obtain ⟨L,hL⟩ := smoothTransition_lipschitz
  obtain ⟨hH,_,_,hHD⟩ := actual_common_high_cutoff_bounded_jet Q hs ht htU hL
  have hp (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 < v x := (Q.temporal hs hx ht htU).1
  obtain ⟨x,hx⟩ := (round_support n).exists
  have hv := (Q.spatial hs ht (by linarith only [ht,htU]) hx).2.2.1.continuous
  obtain ⟨I,hI⟩ := exists_single_moving_partition_at (s := s) hv hp
  have hHB : ∀ᵐ x ∂round n, |H x| ≤ 1 := ae_of_all _ fun x ↦ by
    have hh := sharpHighScalarCutoff_mem_Icc (s/t^18) (v x)
    change |1-sharpHighScalarCutoff (s/t^18) (v x)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hh.2)]
    exact sub_le_self _ hh.1
  have hG : VolumeHOne G dG := volumeHOne_mul_bounded hW hH hM zero_le_one hWB hHB
  have hAll (j : ℤ) (F : SmoothRankThreeFields n) : ⟪rankThreeSobolevJet n t F,Y j⟫_ℝ =
      ∫ x,χ x j*normalTensorSobolevPair ρ G A dG F.val x ∂round n := by
    by_cases hj : active j
    · exact hPair j hj F
    rw [hInactive j hj,inner_zero_right,← integral_zero (μ := round n) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    by_cases hχ : χ x j = 0
    · rw [hχ,zero_mul]
    · have htR := kept_high_band_activates hs ht hshort j (hp x hx) hχ hj
      have hZ : H x = 0 := by
        change 1-sharpHighScalarCutoff (s/t^18) (v x) = 0
        rw [sharpHighScalarCutoff_high (div_pos hs (pow_pos ht _)) htR.le,sub_self]
      have hdZ : dH x = 0 := hHD x hx fun hT ↦ htR.not_ge hT.2
      have hGx : G x = 0 := by change W x*H x = 0; simp [hZ]
      have hdGx : dG x = 0 := by
        change H x • dW x+W x • dH x = 0
        simp [hZ,hdZ]
      rw [normalTensorSobolevPair_coeffs,hGx,hdGx]
      simp
  have hχM (j : ℤ) : Measurable (fun x ↦ χ x j) := (movingDualBandBump_smooth j).continuous.measurable.comp
    (((Real.measurable_log.comp hv.measurable).sub_const _).div_const _)
  have hχB (j : ℤ) (x : Amb n) : ‖χ x j‖ ≤ 1 := by
    have he := movingDualBandBump_bounds j ((Real.log (v x)-Real.log s)/Real.log 2)
    change ‖movingDualBandBump j ((Real.log (v x)-Real.log s)/Real.log 2)‖ ≤ 1
    rw [Real.norm_of_nonneg he.1]
    exact he.2
  have hOff (j : ℤ) (hj : j ∉ I) : Y j = 0 := by
    apply denseHilbert_dual_unique (rankThreeSobolevJet n t) (rankThreeSobolevJet_dense n t)
    intro F
    rw [real_inner_comm (rankThreeSobolevJet n t F) (Y j),hAll,inner_zero_left,
      ← integral_zero (μ := round n) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [show χ x j = 0 from (hI x hx).2 j hj,zero_mul]
  refine ⟨hG,⟨I,hOff⟩,?_⟩
  intro F
  rw [tsum_eq_sum hOff,real_inner_comm (rankThreeSobolevJet n t F) (∑ j ∈ I,Y j),inner_sum]
  simp_rw [hAll]
  rw [← integral_finsetSum _ (fun j _ ↦ (normalTensorSobolevPair_integrable h hG F).bdd_mul
    (hχM j).aestronglyMeasurable (ae_of_all _ (hχB j)))]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [← Finset.sum_mul,show (∑ j ∈ I,χ x j) = 1 from (hI x hx).1,one_mul]

end YauGap.Geometry
