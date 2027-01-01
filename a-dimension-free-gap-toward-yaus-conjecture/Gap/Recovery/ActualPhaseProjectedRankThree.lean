module
public import Gap.Endpoint.CenterSampleLaw
public import Gap.Endpoint.CenterNormalProjection
public import Gap.Recovery.PerturbationWedge

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 3000000
variable {n : ℕ}

/-- Hilbert tensor product between one vector and the genuine two-tensor
coordinates, with the original ordered three slots. -/
def phaseTensorProduct (u : Amb n) (J : TensorCoordinates n) : RankThree n :=
  WithLp.toLp _ (fun (ijk : Fin (n+2)×Fin (n+2)×Fin (n+2)) =>
    u.ofLp ijk.1 * J.ofLp ijk.2)

theorem phaseTensorProduct_normSq (u : Amb n) (J : TensorCoordinates n) :
    ‖phaseTensorProduct u J‖^2=‖u‖^2*‖J‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  change (∑ i : Fin (n+2),∑ jk : Fin (n+2)×Fin (n+2),‖u.ofLp i*J.ofLp jk‖^2)=_
  simp only [norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul]

theorem phaseTensorProduct_norm (u : Amb n) (J : TensorCoordinates n) :
    ‖phaseTensorProduct u J‖=‖u‖*‖J‖ := by
  have hSq := phaseTensorProduct_normSq u J
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [hSq,mul_pow]

def phaseTensorInSecond (u : Amb n) : TensorCoordinates n→L[ℝ] RankThree n :=
  ({ toFun := phaseTensorProduct u
     map_add' := by
       intro V W
       ext a
       change u.ofLp a.1*((V+W).ofLp a.2)=_
       simp [phaseTensorProduct,mul_add]
     map_smul' := by
       intro c V
       ext a
       change u.ofLp a.1*((c • V).ofLp a.2)=_
       simp [phaseTensorProduct,mul_left_comm] } : TensorCoordinates n→ₗ[ℝ] RankThree n).toContinuousLinearMap

def phaseTensorInFirst (J : TensorCoordinates n) : Amb n→L[ℝ] RankThree n :=
  ({ toFun := fun u=>phaseTensorProduct u J
     map_add' := by
       intro u v
       ext a
       change (u+v).ofLp a.1*J.ofLp a.2=_
       simp [phaseTensorProduct,add_mul]
     map_smul' := by
       intro c u
       ext a
       change (c • u).ofLp a.1*J.ofLp a.2=_
       simp [phaseTensorProduct,mul_assoc] } : Amb n→ₗ[ℝ] RankThree n).toContinuousLinearMap

theorem phaseTensorInSecond_opNorm (u : Amb n) : ‖phaseTensorInSecond u‖≤‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun J=>by
    change ‖phaseTensorProduct u J‖≤_
    rw [phaseTensorProduct_norm]

theorem phaseTensorInFirst_opNorm (J : TensorCoordinates n) : ‖phaseTensorInFirst J‖≤‖J‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u=>by
    change ‖phaseTensorProduct u J‖≤_
    rw [phaseTensorProduct_norm,mul_comm]

/-- Slot contraction of a test tensor with the last two slots. The
operator bound is the actual Hilbert norm with no dimension loss. -/
def phaseContractTest (J : TensorCoordinates n) (Y : RankThree n) : Amb n :=
  (phaseTensorInFirst J).adjoint Y

theorem phaseContractTest_pair (u : Amb n) (J : TensorCoordinates n) (Y : RankThree n) :
    ⟪phaseTensorProduct u J,Y⟫_ℝ=⟪u,phaseContractTest J Y⟫_ℝ := by
  exact ((phaseTensorInFirst J).adjoint_inner_right u Y).symm

theorem phaseContractTest_norm (J : TensorCoordinates n) (Y : RankThree n) :
    ‖phaseContractTest J Y‖≤‖J‖*‖Y‖ := by
  unfold phaseContractTest
  refine ((phaseTensorInFirst J).adjoint.le_opNorm Y).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (phaseTensorInFirst_opNorm J) (norm_nonneg _)

/-- Literal projected tensor in P25 sampled over the actual normal-line
law: the projector is applied to the first derivative before taking the
last two normal-line slots. -/
def phaseProjectedTensor {κ : Type*} [Fintype κ] (q : κ→ℝ) (ν : κ→Amb n) (d : Amb n) : RankThree n :=
  ∑ i,q i • phaseTensorProduct (lineComplement (ν i) d)
    (Geometry.tensorCoordinates (rankOne ℝ (ν i) (ν i)))

theorem phaseProjectedTensor_normSq {κ : Type*} [Fintype κ]
    {q : κ→ℝ} {ν : κ→Amb n} (hq : ∀ i,0≤q i) (hM : ∑ i,q i=1)
    (hν : ∀ i,‖ν i‖=1) {x d : Amb n} (hd : ⟪d,x⟫_ℝ=0)
    {A : Amb n→End n} (hLaw : (∑ i,q i • rankOne ℝ (ν i) (ν i))=complement A x) :
    ‖phaseProjectedTensor q ν d‖^2≤⟪A x d,d⟫_ℝ := by
  let F i := phaseTensorProduct (lineComplement (ν i) d)
    (Geometry.tensorCoordinates (rankOne ℝ (ν i) (ν i)))
  have hNorm (i : κ) : ‖F i‖^2=‖lineComplement (ν i) d‖^2 := by
    unfold F
    rw [phaseTensorProduct_normSq]
    have hi := rank_one_hs_sq (ν i) (ν i)
    change ‖Geometry.tensorCoordinates (rankOne ℝ (ν i) (ν i))‖^2=_ at hi
    rw [hi,hν i]
    ring
  have hT : ‖∑ i,q i • F i‖≤∑ i,q i*‖F i‖ := by
    simpa only [norm_smul,Real.norm_of_nonneg (hq _)] using norm_sum_le Finset.univ (fun i=>q i • F i)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i=>Real.sqrt (q i)) (fun i=>Real.sqrt (q i)*‖F i‖)
  have he (i : κ) : Real.sqrt (q i)*(Real.sqrt (q i)*‖F i‖)=q i*‖F i‖ := by
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (hq i)]
  simp only [he,mul_pow,Real.sq_sqrt (hq _),hM,one_mul] at hCS
  change ‖∑ i,q i • F i‖^2≤_
  refine (pow_le_pow_left₀ (norm_nonneg _) hT 2).trans (hCS.trans_eq ?_)
  simp_rw [hNorm]
  exact sampled_normal_projection_energy hd q ν hM hν hLaw

end YauGap.Recovery
