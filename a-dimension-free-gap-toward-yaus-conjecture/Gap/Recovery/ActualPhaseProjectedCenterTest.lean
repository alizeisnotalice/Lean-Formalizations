module
public import Gap.Recovery.ActualPhaseProjectedRankThree

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2000000
variable {n : ℕ}

def phaseTensorTestToProjector (Y : RankThree n) : Amb n→L[ℝ] TensorCoordinates n :=
  ({ toFun := fun u=>(phaseTensorInSecond u).adjoint Y
     map_add' := by
       intro u v
       have h : phaseTensorInSecond (u+v)=phaseTensorInSecond u+phaseTensorInSecond v := by
         ext J a
         change (u+v).ofLp a.1*J.ofLp a.2 = _
         simp [phaseTensorInSecond,phaseTensorProduct,add_mul]
       rw [h,map_add]
       rfl
     map_smul' := by
       intro c u
       have h : phaseTensorInSecond (c • u)=c • phaseTensorInSecond u := by
         ext J a
         change (c • u).ofLp a.1*J.ofLp a.2=_
         simp [phaseTensorInSecond,phaseTensorProduct,mul_assoc]
       rw [h,map_smulₛₗ]
       rfl } : Amb n→ₗ[ℝ] TensorCoordinates n).toContinuousLinearMap

theorem phaseTensorTestToProjector_pair (Y : RankThree n) (u : Amb n) (J : TensorCoordinates n) :
    ⟪phaseTensorTestToProjector Y u,J⟫_ℝ=⟪phaseTensorProduct u J,Y⟫_ℝ := by
  rw [real_inner_comm]
  exact (phaseTensorInSecond u).adjoint_inner_right J Y

theorem phaseTensorTestToProjector_opNorm (Y : RankThree n) :
    ‖phaseTensorTestToProjector Y‖≤‖Y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u=>by
    change ‖(phaseTensorInSecond u).adjoint Y‖≤_
    refine ((phaseTensorInSecond u).adjoint.le_opNorm Y).trans ?_
    rw [LinearIsometryEquiv.norm_map,mul_comm]
    exact mul_le_mul_of_nonneg_left (phaseTensorInSecond_opNorm u) (norm_nonneg _)

/-- Exact actual sampled-line good-center replacement for the full
three-tensor projection, not its antisymmetrization. -/
theorem actual_phase_projection_good_center_tensor
    {A : Amb n→End n} {hn : 0<n} {t : ℝ} {w : Amb n→ℝ} {x : Amb n}
    (C : CenterProjectionLaw hn t w A x) (hp : 0<centerNormalMass hn t w x)
    (V : RoundRotationGroup n×Fin (n+2)→Amb n) (hV : MemLp V 2 C.law)
    (Y : RankThree n) {a : ℝ} (ha₀ : 0≤a)
    (ha : centerNormalMass hn t w x - ‖centerNormalMoment hn t w (complement A) x‖^2 /
      centerNormalMass hn t w x ≤ a) :
    let m := (centerNormalMass hn t w x)⁻¹ • centerNormalMoment hn t w (complement A) x
    |∫ z,⟪phaseTensorProduct (V z) (C.tensor z-m),Y⟫_ℝ ∂C.law|^2≤
      ‖Y‖^2*(∫ z,‖V z‖^2 ∂C.law)*a := by
  dsimp only
  simp_rw [← phaseTensorTestToProjector_pair]
  have h := actual_center_replace_projector_good hn C hp V hV (phaseTensorTestToProjector Y) ha
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (phaseTensorTestToProjector_opNorm Y) 2)
    (integral_nonneg fun _=>sq_nonneg _)) ha₀)

end YauGap.Recovery
