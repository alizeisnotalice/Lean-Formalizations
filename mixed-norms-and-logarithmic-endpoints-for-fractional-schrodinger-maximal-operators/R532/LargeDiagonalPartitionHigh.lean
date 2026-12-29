module
public import R532.ActualDiagonalPartitionLimit
public import R532.LargeDiagonalFiniteStrong
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform SchwartzMap ContDiff BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem largeDiagonal_partition_high_strong {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p)(hpr:p.HolderConjugate r)
    (hBroad:FullAnnularBroadLaw):
    ∃D≥0,∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→∀g:LinePacket,
      (∫⁻x,‖diagonalHighOutput α (α/(2*largeDiagonalEffectiveP p)) T g x‖ₑ^p)≤ENNReal.ofReal (D*(∫x,‖g x‖^p)):=by
  obtain ⟨C,hC,hBound⟩:=largeDiagonal_finite_strong hα hα1 hp hpr hBroad diagonalWider diagonalWider_smooth diagonalWider_support
  obtain ⟨K,hK,hLP⟩:=diagonalPartition_mass p (α/(2*largeDiagonalEffectiveP p)) (by linarith)
  refine ⟨C*K,mul_nonneg hC hK,?_⟩
  intro T hT hTb g
  let F:=fun n:ℕ=>diagonalFiniteOutput α (largeDiagonalEffectiveP p) T diagonalWider n (fun j=>diagonalProjectedPacket (α/(2*largeDiagonalEffectiveP p)) j g)
  have hp0:0<p:=by linarith
  have hFm:∀n,Measurable (F n):=fun n=>diagonalFiniteOutput_measurable α (largeDiagonalEffectiveP p) T hT diagonalWider diagonalWider_smooth.continuous.measurable n _
  have hLim(x:ℝ):Tendsto (fun n=>‖F n x‖ₑ^p) atTop (𝓝 (‖diagonalHighOutput α (α/(2*largeDiagonalEffectiveP p)) T g x‖ₑ^p)):=by
    exact ((ENNReal.continuous_rpow_const (y:=p)).tendsto _).comp (diagonalPartition_high_limit α (largeDiagonalEffectiveP p) hα.le (largeDiagonalEffectiveP_pos hp) T g x).eNorm
  have H:=lintegral_liminf_le (μ:=volume) (u:=atTop) (fun n=>(hFm n).eNorm.pow_const p)
  simp_rw[fun x=>(hLim x).liminf_eq] at H
  refine H.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n=>?_))
  exact (hBound T hT hTb n _).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (hLP n g) hC).trans_eq (by ring)))
end
end R532
