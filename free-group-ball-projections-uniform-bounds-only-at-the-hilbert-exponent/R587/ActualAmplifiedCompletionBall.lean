module
public import R587.ActualTracialCompletionBall
public import R587.ActualMainBall
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open UniformSpace Completion CStarMatrix
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

def amplifiedLpProjection (r N k:ℕ)(hk:0<k)(p:ℝ)[Fact (1<p)]:
    let τ:=matrixTracialState (groupVNComplexTrace (Γ:=RankFree r)) hk
    Completion (TracialNormedCore τ p)→L[ℂ]Completion (TracialNormedCore τ p):=
  actual_tracial_complete_map (matrixTracialState groupVNComplexTrace hk) p (ballMatrixCLM r N k)
    ((freeWordBall r N).card:ℝ) (fun X=>by
      exact actual_ballMatrix_finite_bound r N hk X (Fact.out))

def completedAmplifiedBounds (r N:ℕ)(p:ℝ)[Fact (1<p)]:Set ℝ:=
  {C|0≤C∧∀k:ℕ,∀hk:0<k,‖amplifiedLpProjection r N k hk p‖≤C}

theorem completedAmplifiedBounds_eq (r N:ℕ)(p:ℝ)[Fact (1<p)]:
    completedAmplifiedBounds r N p=ballAmplifiedBounds r N p:=by
  have hp:1<p:=Fact.out
  have hP:0<p:=by linarith
  ext C
  constructor
  · intro H
    refine ⟨H.1,?_⟩
    intro k hk X hX
    let τ:=matrixTracialState (groupVNComplexTrace (Γ:=RankFree r)) hk
    let Y:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r)):=ofMatrix (fun i j=>⟨X i j,hX i j⟩)
    let Y':TracialNormedCore τ p:=Y
    have HH:=(amplifiedLpProjection r N k hk p).le_of_opNorm_le (H.2 k hk) (Y':Completion (TracialNormedCore τ p))
    unfold amplifiedLpProjection at HH
    rw [actual_tracial_complete_map_coe,Completion.norm_coe,Completion.norm_coe] at HH
    change freeTracialNorm τ.realTrace (ballMatrix r N Y) p≤C*freeTracialNorm τ.realTrace Y p at HH
    change ampTracialLp p (actualAmplifiedBallProjection r N k (ampEntries Y))≤C*ampTracialLp p (ampEntries Y)
    rwa [←ampEntries_ballMatrix,ampTraceHom_Lp hk _ hP,ampTraceHom_Lp hk _ hP]
  · intro H
    refine ⟨H.1,?_⟩
    intro k hk
    let τ:=matrixTracialState (groupVNComplexTrace (Γ:=RankFree r)) hk
    apply ContinuousLinearMap.opNorm_le_bound _ H.1
    apply (actual_tracial_complete_map_bounds τ p _ _ _ C).mp
    intro Y
    have HH:=H.2 k hk (ampEntries Y) (fun i j=>(Y i j).property)
    rw [←ampEntries_ballMatrix,ampTraceHom_Lp hk _ hP,ampTraceHom_Lp hk _ hP] at HH
    exact HH

def completedAmplifiedNorm (r N:ℕ)(p:ℝ)[Fact (1<p)]:ℝ:=sInf (completedAmplifiedBounds r N p)

theorem completedAmplifiedNorm_eq (r N:ℕ)(p:ℝ)[Fact (1<p)]:
    completedAmplifiedNorm r N p=ballAmplifiedNorm r N p:=by
  unfold completedAmplifiedNorm ballAmplifiedNorm
  rw [completedAmplifiedBounds_eq]

/-- Original lower estimates, now on the completed tracial normed spaces,
including every matrix amplification in the CB norm. -/
theorem actual_main_completed_ball_lower (p:ℝ)(hp:1<p)[Fact (1<p)]:
    ∃ c C:ℝ,0<c∧0<C∧∀r≥2,∀N:ℕ,C≤N→
      c*(N:ℝ)^(|1/p-1/2|/8)≤‖ordinaryLpProjection r N p‖ ∧
      c*(N:ℝ)^(|1/p-1/2|/3)≤completedAmplifiedNorm r N p:=by
  obtain ⟨c,C,hc,hC,H⟩:=actual_main_ball_lower p hp
  exact ⟨c,C,hc,hC,fun r hr N hN=>by rw [ordinaryLpProjection_norm,completedAmplifiedNorm_eq];exact H r hr N hN⟩
end R587
