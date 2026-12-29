module
public import R532.ActualAnnularMixedWeight
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem mixedMax_ge (n k:ℕ)(v:ℕ→ℝ)(hk:k≤n):v k≤mixedMax n v:=
  Finset.le_sup' _ (Finset.mem_range.mpr (by omega))

theorem mixed_adjacent_upper (n:ℕ)(v:ℕ→ℂ)(hn:0<n):
    annularM n v≤2*mixedMax (n-1) (fun k=>‖v k‖):=by
  let M:=mixedMax (n-1) (fun k=>‖v k‖)
  have hM:0≤M:=(norm_nonneg (v 0)).trans (mixedMax_ge (n-1) 0 (fun k=>‖v k‖) (by omega))
  unfold annularM
  apply Finset.max'_le
  intro a ha
  simp only [annularAdjacentValues,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,Finset.mem_range] at ha
  rcases ha with (rfl|⟨k,hk,rfl⟩)|⟨k,hk,rfl⟩
  · linarith
  · have H:=mixedMax_ge (n-1) k (fun k=>‖v k‖) (by omega)
    linarith
  · have H1:=mixedMax_ge (n-1) k (fun k=>‖v k‖) (by omega)
    have H2:=mixedMax_ge (n-1) (k+1) (fun k=>‖v k‖) (by omega)
    exact (norm_add_le _ _).trans (by change ‖v k‖+‖v (k+1)‖≤2*M;linarith)

theorem mixed_separated_upper (n:ℕ)(v:ℕ→ℂ)(hn:4≤n):
    annularD n v≤mixedMax (n-2-1) (fun k=>min ‖v k‖ ‖v (k+2)‖)+
      mixedMax (n-3-1) (fun k=>min ‖v k‖ ‖v (k+3)‖):=by
  let M₂:=mixedMax (n-2-1) (fun k=>min ‖v k‖ ‖v (k+2)‖)
  let M₃:=mixedMax (n-3-1) (fun k=>min ‖v k‖ ‖v (k+3)‖)
  have h2:0≤M₂:=(le_min (norm_nonneg (v 0)) (norm_nonneg (v 2))).trans (mixedMax_ge (n-2-1) 0 (fun k=>min ‖v k‖ ‖v (k+2)‖) (by omega))
  have h3:0≤M₃:=(le_min (norm_nonneg (v 0)) (norm_nonneg (v 3))).trans (mixedMax_ge (n-3-1) 0 (fun k=>min ‖v k‖ ‖v (k+3)‖) (by omega))
  unfold annularD
  apply Finset.max'_le
  intro a ha
  simp only [annularSeparatedValues,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,Finset.mem_range] at ha
  rcases ha with (rfl|⟨k,hk,rfl⟩)|⟨k,hk,rfl⟩
  · linarith
  · exact (mixedMax_ge (n-2-1) k (fun k=>min ‖v k‖ ‖v (k+2)‖) (by omega)).trans (le_add_of_nonneg_right h3)
  · exact (mixedMax_ge (n-3-1) k (fun k=>min ‖v k‖ ‖v (k+3)‖) (by omega)).trans (le_add_of_nonneg_left h2)

theorem annularFreqIntegral_level6 (F:ℝ→ℂ)(hF:Integrable F):
    annularFreqIntegral F 0 0=∑k∈Finset.range 64,annularFreqIntegral F 6 k:=by
  have H:∀j,annularFreqIntegral F 0 0=∑k∈Finset.range (2^j),annularFreqIntegral F j k:=by
    intro j
    induction j with
    | zero=>simp
    | succ j ih=>
      rw[ih,pow_succ]
      simp_rw[annularFreqIntegral_split F hF j]
      have hs:∀n:ℕ,(∑k∈Finset.range n,(annularFreqIntegral F (j+1) (2*k)+annularFreqIntegral F (j+1) (2*k+1)))=
          ∑k∈Finset.range (n*2),annularFreqIntegral F (j+1) k:=by
        intro n
        induction n with
        | zero=>simp
        | succ n ih=>
          rw[Finset.sum_range_succ,ih,show (n+1)*2=n*2+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
          rw[show 2*n=n*2 by omega]
          abel
      exact hs _
  simpa using H 6

theorem mixed_physical_pointwise {E:Set ℝ}(G:AnnularGraph E)(φ:ℝ→ℝ)(hφM:Measurable φ)
    (χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(f:LineL2)(n:ℕ)(u:ℝ):
    ‖physicalForward φ G χ f u‖≤
      128*mixedMax (2^(6+n)-1) (fun k=>mixedAmplitude G φ χ f (6+n) k u)+
      256*∑j∈Finset.range n,
        (mixedMax (2^(6+(j+1))-2-1) (fun k=>min (mixedAmplitude G φ χ f (6+(j+1)) k u)
          (mixedAmplitude G φ χ f (6+(j+1)) (k+2) u))+
        mixedMax (2^(6+(j+1))-3-1) (fun k=>min (mixedAmplitude G φ χ f (6+(j+1)) k u)
          (mixedAmplitude G φ χ f (6+(j+1)) (k+3) u))) :=by
  let F:=physicalPhaseDensity φ (physicalFrequencyCutoff f χ) (G.planeMap u)
  let v:=annularFreqIntegral F
  have hF:Integrable F:=by
    apply ((physicalFrequencyCutoff_integrable f χ hχ D hD hχD hBand).norm.div_const (2*Real.pi)).mono'
    · exact ((physicalPhaseDensity_measurable φ (physicalFrequencyCutoff f χ) hφM
        (hχ.mul (Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable)).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact ae_of_all _ fun ξ=>le_of_eq (physicalPhaseDensity_norm _ _ _ _)
  have hFull:physicalForward φ G χ f u=v 0 0:=by
    unfold physicalForward actualPhaseEvolution v annularFreqIntegral annularFreqCell
    simp only[one_mul,annularFreqLeft,annularFreqWidth,pow_zero,Nat.cast_zero,zero_mul,add_zero,Nat.zero_add,Nat.cast_one,one_mul,div_one]
    norm_num
    symm
    rw[←integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ=>by
      by_cases h:ξ∈Ico (-2:ℝ) 2
      · exact indicator_of_mem h _
      · have hn:ξ∉Icc (-9/8:ℝ) (9/8):=fun H=>h ⟨by linarith[H.1],by linarith[H.2]⟩
        simp[h,physicalPhaseDensity,physicalFrequencyCutoff,hBand ξ hn]
  have hStart:‖physicalForward φ G χ f u‖≤64*annularM 64 (v 6):=by
    rw[hFull]
    change ‖annularFreqIntegral F 0 0‖≤_
    rw[annularFreqIntegral_level6 F hF]
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑k∈Finset.range 64,annularM 64 (v 6):=Finset.sum_le_sum fun k hk=>annularM_single 64 (v 6) k (Finset.mem_range.mp hk)
      _=_:=by simp
  have hTel:=annular_actual_dyadic_telescope (fun j=>v (6+j)) 64 n (fun j _ k _=>by
    simpa[Nat.add_assoc] using annularFreqIntegral_split F hF (6+j) k)
  have hPow:∀j:ℕ,64*2^j=2^(6+j):=fun j=>by rw[pow_add];norm_num
  simp_rw[hPow] at hTel
  have hTerminal:=mixed_adjacent_upper (2^(6+n)) (v (6+n)) (by positivity)
  have hD:∀j∈Finset.range n,annularD (2^(6+(j+1))) (v (6+(j+1)))≤
    mixedMax (2^(6+(j+1))-2-1) (fun k=>min ‖v (6+(j+1)) k‖ ‖v (6+(j+1)) (k+2)‖)+
      mixedMax (2^(6+(j+1))-3-1) (fun k=>min ‖v (6+(j+1)) k‖ ‖v (6+(j+1)) (k+3)‖):=by
    intro j hj
    apply mixed_separated_upper
    have H:=pow_le_pow_right₀ (by norm_num:1≤(2:ℕ)) (show 2≤6+(j+1) by omega)
    norm_num at H
    exact H
  have hAmp:∀j k,‖v j k‖=mixedAmplitude G φ χ f j k u:=fun j k=>rfl
  simp_rw[hAmp] at hTerminal hD
  have H:=Finset.sum_le_sum hD
  linarith
end
end R532
