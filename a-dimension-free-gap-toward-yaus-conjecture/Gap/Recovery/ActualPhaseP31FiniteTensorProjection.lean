module
public import Gap.Recovery.ActualPhaseP31FiniteProduct
public import Gap.Geometry.WeakCorrectedTensorGraph
public import Gap.Geometry.WeakCurlAdjoint
public import Gap.Endpoint.TimeFubiniPairing
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}

set_option maxHeartbeats 1600000 in
theorem P31_finite_tensor_integral_projection {ν:Measure ℝ}[IsFiniteMeasure ν]
    {Z:ℝ→Lp (TensorCoordinates n) 2 (round n)} (total:Lp (TensorCoordinates n) 2 (round n))
    {F:Amb n×ℝ→TensorCoordinates n}(hF:MemLp F 2 ((round n).prod ν))
    (hRep:∀ᵐt∂ν,⇑(localSymProjection n (Z t))=ᵐ[round n]fun x=>F (x,t))
    (hTest:∀ V:SmoothSymTangentTensorFields n,⟪total,smoothSymTangentToLp V⟫_ℝ=
      ∫t,⟪Z t,smoothSymTangentToLp V⟫_ℝ∂ν):
    ⇑(localSymProjection n total)=ᵐ[round n]fun x=>∫t,F (x,t)∂ν:=by
  let μ:=round n
  have hW:=P31_finite_memLp_integral F hF
  let P:=hW.toLp _
  let q t:=localSymProjection n (Z t)
  let S:=smoothTensorLTwoSpace n
  have hP:P∈S:=by
    have hP':P∈Sᗮᗮ:=by
      apply (Sᗮ.mem_orthogonal P).mpr
      intro d hd
      have hI:⟪d,P⟫_ℝ=∫t,⟪d,q t⟫_ℝ∂ν:=(finite_time_inner_fubini μ ν hF d q hRep hW).2
      rw [hI]
      apply integral_eq_zero_of_ae
      exact ae_of_all _ fun t=>Submodule.inner_left_of_mem_orthogonal (localSymProjection_mem (Z t)) hd
    rw [Submodule.orthogonal_orthogonal_eq_closure] at hP'
    change P∈closure (S:Set (Lp (TensorCoordinates n) 2 μ)) at hP'
    rw [(smoothTensorLTwoSpace_closed n).closure_eq] at hP'
    exact hP'
  let T₀:smoothTensorLTwoSpace n:=⟨localSymProjection n total,localSymProjection_mem _⟩
  let T₁:smoothTensorLTwoSpace n:=⟨P,hP⟩
  have hEq:T₀=T₁:=by
    apply smoothTensorLTwo_ext_inner
    intro V
    change ⟪localSymProjection n total,smoothSymTangentToLp V⟫_ℝ=⟪P,smoothSymTangentToLp V⟫_ℝ
    rw [localSymProjection_pair,hTest,real_inner_comm (smoothSymTangentToLp V) P]
    rw [(finite_time_inner_fubini μ ν hF (smoothSymTangentToLp V) q hRep hW).2]
    apply integral_congr_ae
    exact ae_of_all _ fun t=>by
      change ⟪Z t,smoothSymTangentToLp V⟫_ℝ=⟪smoothSymTangentToLp V,localSymProjection n (Z t)⟫_ℝ
      exact (localSymProjection_pair (Z t) V).symm.trans (real_inner_comm _ _)
  rw [show localSymProjection n total=P from congrArg Subtype.val hEq]
  exact hW.coeFn_toLp
end YauGap.Recovery
