module
public import R587.ActualTracialNormCore
public import R587.ActualBallCLM
public import Mathlib.Topology.Algebra.LinearMapCompletion
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open UniformSpace Completion CStarMatrix
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
set_option maxHeartbeats 2000000

def actual_tracial_complete_map (τ:ComplexTracialState A)(p:ℝ)[Fact (1<p)]
    (f:A→L[ℂ]A)(C:ℝ)(hC:∀X, freeTracialNorm τ.realTrace (f X) p≤C*freeTracialNorm τ.realTrace X p):
    Completion (TracialNormedCore τ p)→L[ℂ]Completion (TracialNormedCore τ p) :=
  ((show TracialNormedCore τ p→ₗ[ℂ]TracialNormedCore τ p from f.toLinearMap).mkContinuous C hC).completion

theorem actual_tracial_complete_map_coe (τ:ComplexTracialState A)(p:ℝ)[Fact (1<p)]
    (f:A→L[ℂ]A)(C:ℝ)(hC:∀X, freeTracialNorm τ.realTrace (f X) p≤C*freeTracialNorm τ.realTrace X p)
    (X:TracialNormedCore τ p):
    actual_tracial_complete_map τ p f C hC X=(show TracialNormedCore τ p from f X):=by
  unfold actual_tracial_complete_map
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

theorem actual_tracial_complete_map_bounds (τ:ComplexTracialState A)(p:ℝ)[Fact (1<p)]
    (f:A→L[ℂ]A)(C:ℝ)(hC:∀X,freeTracialNorm τ.realTrace (f X) p≤C*freeTracialNorm τ.realTrace X p)
    (D:ℝ):
    (∀X:A,freeTracialNorm τ.realTrace (f X) p≤D*freeTracialNorm τ.realTrace X p)↔
    (∀Y:Completion (TracialNormedCore τ p),‖actual_tracial_complete_map τ p f C hC Y‖≤D*‖Y‖):=by
  constructor
  · intro H Y
    induction Y using Completion.induction_on with
    | hp=>exact isClosed_le (by fun_prop) (by fun_prop)
    | ih X=>rw [actual_tracial_complete_map_coe,Completion.norm_coe,Completion.norm_coe]; exact H X
  · intro H X
    let X' : TracialNormedCore τ p := X
    have HH:=H (X':Completion (TracialNormedCore τ p))
    rw [actual_tracial_complete_map_coe,Completion.norm_coe,Completion.norm_coe] at HH
    exact HH

def ordinaryLpProjection (r N:ℕ)(p:ℝ)[Fact (1<p)]:
    Completion (TracialNormedCore (groupVNComplexTrace (Γ:=RankFree r)) p)→L[ℂ]
      Completion (TracialNormedCore (groupVNComplexTrace (Γ:=RankFree r)) p):=
  actual_tracial_complete_map groupVNComplexTrace p (ballVNCLM r N) ((freeWordBall r N).card:ℝ) (by
    intro X
    let hp:1<p:=Fact.out
    have H:=(actual_ballOrdinaryBounds_nonempty r N hp).2 (X:GroupOp (RankFree r)) X.property
    rw [ballVNCLM_apply]
    change groupTracialLp p (ballVN r N X:GroupOp (RankFree r))≤_*groupTracialLp p (X:GroupOp (RankFree r)) at H
    rwa [ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<p),ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<p)] at H)

theorem ordinaryLpProjection_norm (r N:ℕ)(p:ℝ)[Fact (1<p)]:
    ‖ordinaryLpProjection r N p‖=ballOrdinaryNorm r N p:=by
  unfold ballOrdinaryNorm
  apply Eq.symm
  apply IsLeast.csInf_eq
  have hp:1<p:=Fact.out
  have hP:0<p:=by linarith
  have hB:∀C:ℝ,0≤C→(C∈ballOrdinaryBounds r N p↔‖ordinaryLpProjection r N p‖≤C):=by
    intro C hC
    constructor
    · intro HC
      apply ContinuousLinearMap.opNorm_le_bound _ hC
      apply (actual_tracial_complete_map_bounds groupVNComplexTrace p _ _ _ C).mp
      intro X
      have H:=HC.2 (X:GroupOp (RankFree r)) X.property
      rw [ballVNCLM_apply]
      change groupTracialLp p (ballVN r N X:GroupOp (RankFree r))≤C*groupTracialLp p (X:GroupOp (RankFree r)) at H
      rwa [ordinaryGroupLp_eq_tracialNorm _ hP,ordinaryGroupLp_eq_tracialNorm _ hP] at H
    · intro H
      refine ⟨hC,?_⟩
      intro X hX
      let Y:GroupVNType (RankFree r):=⟨X,hX⟩
      change groupTracialLp p (ballVN r N Y:GroupOp (RankFree r))≤C*groupTracialLp p (Y:GroupOp (RankFree r))
      rw [ordinaryGroupLp_eq_tracialNorm _ hP,ordinaryGroupLp_eq_tracialNorm _ hP,←ballVNCLM_apply]
      let Y' : TracialNormedCore (groupVNComplexTrace (Γ:=RankFree r)) p := Y
      have HH:=(ordinaryLpProjection r N p).le_of_opNorm_le H (Y':Completion (TracialNormedCore (groupVNComplexTrace (Γ:=RankFree r)) p))
      unfold ordinaryLpProjection at HH
      rw [actual_tracial_complete_map_coe,Completion.norm_coe,Completion.norm_coe] at HH
      exact HH
  exact ⟨(hB _ (norm_nonneg _)).mpr le_rfl,fun C hC=>(hB _ hC.1).mp hC⟩

end R587
