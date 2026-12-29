module
public import R532.ActualDiagonalPartitionHigh
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform SchwartzMap ContDiff BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem diagonalPartition_finite_integral (α p:ℝ)(hα:0≤α)(hp:0<p)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ)(n:ℕ):
    diagonalFiniteOutput α p T diagonalWider n (fun j=>diagonalProjectedPacket (α/(2*p)) j g) x=
      ∫ξ,(∑j∈Finset.range n,diagonalPartition (ξ/(2:ℝ)^j))*diagonalWeightedPhase α (α/(2*p)) T g x ξ:=by
  unfold diagonalFiniteOutput
  simp_rw[diagonalPartition_single]
  rw[←integral_finsetSum]
  · apply integral_congr_ae
    exact ae_of_all _ fun ξ=>by dsimp only;rw[Finset.sum_mul]
  · intro j hj
    exact diagonalPartition_cutoff_integrable α _ hα (div_nonneg hα (by positivity)) T g x j

theorem diagonalPartition_high_limit (α p:ℝ)(hα:0≤α)(hp:0<p)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ):
    Tendsto (fun n:ℕ=>diagonalFiniteOutput α p T diagonalWider n (fun j=>diagonalProjectedPacket (α/(2*p)) j g) x)
      atTop (𝓝 (diagonalHighOutput α (α/(2*p)) T g x)):=by
  simp_rw[diagonalPartition_finite_integral α p hα hp T g x]
  unfold diagonalHighOutput
  let s:=α/(2*p)
  have hs:0≤s:=div_nonneg hα (by positivity)
  let F:=diagonalWeightedPhase α s T g x
  have hF:=diagonalWeightedPhase_measurable α s hα T g x
  apply tendsto_integral_of_dominated_convergence (fun ξ=>2*‖F ξ‖)
  · intro n
    exact ((Finset.measurable_sum _ fun j _=>diagonalPartition_smooth.continuous.measurable.comp
      (measurable_id.div_const ((2:ℝ)^j))).mul hF).aestronglyMeasurable
  · exact (diagonalWeightedPhase_integrable α s hα hs T g x).norm.const_mul _
  · intro n
    exact ae_of_all _ fun ξ=>by
      rw[norm_mul,diagonalPartition_telescope]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith[diagonalLow_norm (2*ξ/(2:ℝ)^n),diagonalLow_norm (2*ξ)])) (norm_nonneg _)
  · exact ae_of_all _ fun ξ=>(diagonalPartition_tendsto ξ).mul_const _

theorem diagonalPartition_high_strong {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:2≤p)(hp3:p<3)(hpr:p.HolderConjugate r)
    (hBroad:FullAnnularBroadLaw):
    ∃D≥0,∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→∀g:LinePacket,
      (∫⁻x,‖diagonalHighOutput α (α/(2*p)) T g x‖ₑ^p)≤ENNReal.ofReal (D*(∫x,‖g x‖^p)):=by
  obtain ⟨C,hC,hBound⟩:=diagonalFiniteStrong hα hα1 hp hp3 hpr hBroad diagonalWider diagonalWider_smooth diagonalWider_support
  obtain ⟨K,hK,hLP⟩:=diagonalPartition_mass p (α/(2*p)) hp
  refine ⟨C*K,mul_nonneg hC hK,?_⟩
  intro T hT hTb g
  let F:=fun n:ℕ=>diagonalFiniteOutput α p T diagonalWider n (fun j=>diagonalProjectedPacket (α/(2*p)) j g)
  have hp0:0<p:=by linarith
  have hFm:∀n,Measurable (F n):=fun n=>diagonalFiniteOutput_measurable α p T hT diagonalWider diagonalWider_smooth.continuous.measurable n _
  have hLim(x:ℝ):Tendsto (fun n=>‖F n x‖ₑ^p) atTop (𝓝 (‖diagonalHighOutput α (α/(2*p)) T g x‖ₑ^p)):=by
    exact ((ENNReal.continuous_rpow_const (y:=p)).tendsto _).comp (diagonalPartition_high_limit α p hα.le hp0 T g x).eNorm
  have H:=lintegral_liminf_le (μ:=volume) (u:=atTop) (fun n=>(hFm n).eNorm.pow_const p)
  simp_rw[fun x=>(hLim x).liminf_eq] at H
  refine H.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n=>?_))
  exact (hBound T hT hTb n _).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (hLP n g) hC).trans_eq (by ring)))
end
end R532
