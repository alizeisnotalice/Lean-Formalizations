module
public import Gap.Recovery.ActualPhasePhysicalProjectedField

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2500000
variable {n : ℕ} {A : Amb n→End n}

/-- A rank-one projector in the last two slots is exactly the simple
covariant trilinear tensor, with no coordinate convention change. -/
theorem phaseTensorProduct_rankOne_pair (u v a b c : Amb n) :
    rankThreePair (phaseTensorProduct u (Geometry.tensorCoordinates (rankOne ℝ v v))) a b c=
      ⟪u,a⟫_ℝ*⟪v,b⟫_ℝ*⟪v,c⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have he (x : Amb n) (i : Fin (n+2)) : x.ofLp i=⟪x,e i⟫_ℝ := by
    rw [real_inner_comm]
    exact (EuclideanSpace.basisFun_repr _ _ x i).symm.trans (e.repr_apply_apply x i)
  have hT (i j k : Fin (n+2)) :
      (phaseTensorProduct u (Geometry.tensorCoordinates (rankOne ℝ v v))).ofLp (i,j,k)=
        ⟪u,e i⟫_ℝ*⟪v,e j⟫_ℝ*⟪v,e k⟫_ℝ := by
    change u.ofLp i*⟪e k, rankOne ℝ v v (e j)⟫_ℝ=_
    rw [he,rankOne_apply,real_inner_smul_right,real_inner_comm (e k) v]
    ring
  change (∑ i : Fin (n+2),∑ j : Fin (n+2),∑ k : Fin (n+2),
    (phaseTensorProduct u (Geometry.tensorCoordinates (rankOne ℝ v v))).ofLp (i,j,k)*
      ⟪e i,a⟫_ℝ*⟪e j,b⟫_ℝ*⟪e k,c⟫_ℝ)=_
  simp only [hT]
  have hP (i j k : Fin (n+2)) :
      ⟪u,e i⟫_ℝ*⟪v,e j⟫_ℝ*⟪v,e k⟫_ℝ*⟪e i,a⟫_ℝ*⟪e j,b⟫_ℝ*⟪e k,c⟫_ℝ=
        (⟪u,e i⟫_ℝ*⟪e i,a⟫_ℝ)*(⟪v,e j⟫_ℝ*⟪e j,b⟫_ℝ)*(⟪v,e k⟫_ℝ*⟪e k,c⟫_ℝ) := by ring
  simp only [hP,← Finset.mul_sum,e.sum_inner_mul_inner,← Finset.sum_mul]

theorem phaseTensorProduct_rankOne_rotation (g : TensorRotationGroup n) (u v : Amb n) :
    rankThreePullback (g : End n) (phaseTensorProduct u (Geometry.tensorCoordinates (rankOne ℝ v v)))=
      phaseTensorProduct (((g⁻¹ : TensorRotationGroup n) : End n) u)
        (Geometry.tensorCoordinates (rankOne ℝ (((g⁻¹ : TensorRotationGroup n) : End n) v)
          (((g⁻¹ : TensorRotationGroup n) : End n) v))) := by
  let G := Unitary.linearIsometryEquiv g
  apply rankThree_ext
  intro a b c
  rw [rankThreePair_pullback,phaseTensorProduct_rankOne_pair,phaseTensorProduct_rankOne_pair]
  have hI (v w : Amb n) : ⟪v,(g : End n) w⟫_ℝ=⟪((g⁻¹ : TensorRotationGroup n) : End n) v,w⟫_ℝ := by
    change ⟪v,G w⟫_ℝ=⟪G.symm v,w⟫_ℝ
    rw [← G.inner_map_map (G.symm v) w,G.apply_symm_apply]
  rw [hI,hI,hI]

theorem phase_lineComplement_rotation (g : TensorRotationGroup n) (u v : Amb n) :
    ((g⁻¹ : TensorRotationGroup n) : End n) (lineComplement v u)=
      lineComplement (((g⁻¹ : TensorRotationGroup n) : End n) v)
        (((g⁻¹ : TensorRotationGroup n) : End n) u) := by
  let G := Unitary.linearIsometryEquiv g
  change G.symm (lineComplement v u)=lineComplement (G.symm v) (G.symm u)
  rw [lineComplement_apply,lineComplement_apply,map_sub,map_smul,G.symm.inner_map_map]

/-- Actual transported projected charge uses the original sample at
g x, with all three slots pulled back through precisely the same g. -/
theorem phase_projected_charge_rotation (ρ : Amb n→ℝ) (N : PhaseNormalSampling A)
    (m : Amb n→ℝ) (d : Amb n→Amb n) (x : PhaseSphere n) (g : RoundRotationGroup n) :
    rotateRankThree g (phaseProjectedCharge ρ N m d) x.val=
      ∑ i, (ρ (phaseCenterSamplePoint x g).val*m (phaseCenterSamplePoint x g).val*
        N.prob (phaseCenterSamplePoint x g) i) •
      phaseTensorProduct (lineComplement (phaseCenterSampleNormal N x (g,i))
        (((g⁻¹ : RoundRotationGroup n) : End n) (d (phaseCenterSamplePoint x g).val)))
        (phaseCenterSampleProjector N x (g,i)) := by
  let y := phaseCenterSamplePoint x g
  unfold rotateRankThree
  change rankThreePullback (g : End n) (phaseProjectedCharge ρ N m d y.val)=_
  unfold phaseProjectedCharge phasePhysicalProjectedField
  rw [dif_pos y.property]
  unfold phaseProjectedTensor
  rw [map_smul,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,phaseTensorProduct_rankOne_rotation,phase_lineComplement_rotation,smul_smul]
  rfl

end YauGap.Recovery
