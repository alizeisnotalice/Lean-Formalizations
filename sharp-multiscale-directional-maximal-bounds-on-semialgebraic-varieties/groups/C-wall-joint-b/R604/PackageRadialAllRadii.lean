module
public import R604.ActualRadialDiskAllRadii
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section

theorem paper_radial_disk_all_radii (n d:ℕ):
    ∃Ψ:AmbientPacket d,∃c:ℝ,0<c∧JointPsiRadial Ψ∧JointPsiUnitSupport Ψ∧
      (∀P:PlaneMatrix (n+1),∀hP:IsPlaneProjection d P,∀v:Fin d→Ambient (n+1),
      Orthonormal ℝ v→(∀i,v i∈planeRange P)→∀f:AmbientL2 (n+1),
      ∃R:(Fin d→ℝ)→Ambient (n+1)→ℂ,
      (∀r,(actualBoundedMultiplier (actualJointPsiSymbol Ψ v r) (ambientAbsLp f):Ambient (n+1)→ℂ)=ᵐ[volume]R r)∧
      (∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=>R r x))∧
      (∀ᵐx:Ambient (n+1)∂volume,∀r:ℝ,0<r→c*planeAverage d P r f x≤‖R (fun _=>r) x‖)):=by
  obtain ⟨Ψ,c,hc,hRad,hUnit,H⟩:=actual_radial_disk_all_radii n d
  refine ⟨Ψ,c,hc,hRad,hUnit,?_⟩
  intro P hP v hv hV f
  exact ⟨actualAllowedJointRep Ψ v (ambientAbsLp f),(actualAllowedJointRep_spec Ψ v (ambientAbsLp f)).1,
    (actualAllowedJointRep_spec Ψ v (ambientAbsLp f)).2,H P hP v hv hV f⟩
end
end R604
