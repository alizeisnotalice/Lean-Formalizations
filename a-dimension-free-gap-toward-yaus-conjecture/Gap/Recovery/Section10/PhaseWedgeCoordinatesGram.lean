module
public import Gap.Recovery.Section10.ActualPhaseP32WedgeBudget
public import Gap.Endpoint.TransferWedge
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct

theorem phase_wedge_coordinates_gram {n:ℕ}(u v:Amb n):
    ‖wedgeComponents u v‖^2=2*‖bivector u v‖^2:=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [bivector_norm_sq_gram,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  change (∑i,∑j,(⟪b j,⟪u,b i⟫_ℝ • v⟫_ℝ-⟪b i,⟪u,b j⟫_ℝ • v⟫_ℝ)^2)=_
  have hComm (j:Fin (n+2)):⟪b j,v⟫_ℝ=⟪v,b j⟫_ℝ:=real_inner_comm _ _
  simp_rw [real_inner_smul_right,hComm]
  let a i:=⟪u,b i⟫_ℝ
  let d i:=⟪v,b i⟫_ℝ
  change (∑i,∑j,(a i*d j-a j*d i)^2)=_
  have he:(∑i,∑j,(a i*d j-a j*d i)^2)=
      2*((∑i,a i^2)*(∑j,d j^2)-(∑i,a i*d i)^2):=by
    simp_rw [show ∀i j,(a i*d j-a j*d i)^2=a i^2*d j^2+a j^2*d i^2-2*((a i*d i)*(a j*d j)) from fun i j=>by ring,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
    rw [←Finset.mul_sum]
    ring
  rw [he]
  have ha:(∑i,a i^2)=‖u‖^2:=b.sum_sq_inner_left u
  have hd:(∑i,d i^2)=‖v‖^2:=b.sum_sq_inner_left v
  have hAD:(∑i,a i*d i)=⟪u,v⟫_ℝ:=by
    unfold a d
    simp_rw [←hComm]
    exact b.sum_inner_mul_inner u v
  rw [ha,hd,hAD]
end YauGap.Recovery
