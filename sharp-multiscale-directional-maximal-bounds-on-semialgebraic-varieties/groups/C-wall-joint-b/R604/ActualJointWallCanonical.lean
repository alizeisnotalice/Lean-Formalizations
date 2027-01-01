module
public import R604.ActualWallCanonicalSmooth
public import R604.ActualJointWallComparison

@[expose] public section
namespace R604
open Set Filter MeasureTheory
open scoped Classical ENNReal Topology
noncomputable section

/-- Canonical representative of the actual smooth Fourier average.
Any other continuous representative has the same values off a
single null set, simultaneously for every radius. -/
def actualAllowedJointRep {n s:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient (n+1))(f:AmbientL2 (n+1)):
    (Fin s→ℝ)→Ambient (n+1)→ℂ:=
  Classical.choose (actual_jointPsi_radius_continuous_rep Ψ v f)

theorem actualAllowedJointRep_spec {n s:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient (n+1))(f:AmbientL2 (n+1)):
    (∀r,(actualBoundedMultiplier (actualJointPsiSymbol Ψ v r) f:Ambient (n+1)→ℂ)=ᵐ[volume]actualAllowedJointRep Ψ v f r)∧
      ∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=>actualAllowedJointRep Ψ v f r x):=
  Classical.choose_spec (actual_jointPsi_radius_continuous_rep Ψ v f)

theorem actualAllowedJointRep_unique {n s:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient (n+1))(f:AmbientL2 (n+1))
    (R:(Fin s→ℝ)→Ambient (n+1)→ℂ)
    (hR:∀r,(actualBoundedMultiplier (actualJointPsiSymbol Ψ v r) f:Ambient (n+1)→ℂ)=ᵐ[volume]R r)
    (hCont:∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=>R r x)):
    ∀ᵐx:Ambient (n+1)∂volume,∀r:Fin s→ℝ,R r x=actualAllowedJointRep Ψ v f r x:=by
  let Q:=fun r:Fin s→ℚ=>fun i=>(r i:ℝ)
  have hQ:DenseRange Q:=DenseRange.piMap (fun _=>Rat.denseRange_cast)
  have hRat:∀ᵐx:Ambient (n+1)∂volume,∀r:Fin s→ℚ,R (Q r) x=actualAllowedJointRep Ψ v f (Q r) x:=
    ae_all_iff.mpr (fun r=>(hR (Q r)).symm.trans ((actualAllowedJointRep_spec Ψ v f).1 (Q r)))
  filter_upwards [hCont,(actualAllowedJointRep_spec Ψ v f).2,hRat] with x h1 h2 h3
  exact congrFun (hQ.equalizer h1 h2 (funext h3))

def actualAllowedJointMax {n s:ℕ}{α:Type*}(Ψ:AmbientPacket s)(E:Finset α)(v:α→Fin s→Ambient (n+1))
    (U:α→Set (Fin s→ℝ))(f:AmbientL2 (n+1)):Ambient (n+1)→ℝ≥0∞:=
  allowedRadiusMax E U (fun z=>actualAllowedJointRep Ψ (v z) f)

theorem actualAllowedJointMax_ae_measurable {n s:ℕ}{α:Type*}(Ψ:AmbientPacket s)(E:Finset α)
    (v:α→Fin s→Ambient (n+1))(U:α→Set (Fin s→ℝ))(f:AmbientL2 (n+1)):
    AEMeasurable (actualAllowedJointMax Ψ E v U f) volume:=by
  apply allowedRadiusMax_aemeasurable
  · intro z r
    exact (Lp.stronglyMeasurable _).aemeasurable.congr ((actualAllowedJointRep_spec Ψ (v z) f).1 r)
  · exact (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>(actualAllowedJointRep_spec Ψ (v z) f).2)

theorem actualAllowedJointMax_unique {n s:ℕ}{α:Type*}(Ψ:AmbientPacket s)(E:Finset α)
    (v:α→Fin s→Ambient (n+1))(U:α→Set (Fin s→ℝ))(f:AmbientL2 (n+1))
    (R:α→(Fin s→ℝ)→Ambient (n+1)→ℂ)
    (hR:∀z∈E,∀r,(actualBoundedMultiplier (actualJointPsiSymbol Ψ (v z) r) f:Ambient (n+1)→ℂ)=ᵐ[volume]R z r)
    (hCont:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,Continuous (fun r=>R z r x)):
    allowedRadiusMax E U R=ᵐ[volume]actualAllowedJointMax Ψ E v U f:=by
  have hEq:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r,R z r x=actualAllowedJointRep Ψ (v z) f r x:=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z hz=>
      actualAllowedJointRep_unique Ψ (v z) f (R z) (hR z hz) (hCont.mono fun x hx=>hx z hz))
  filter_upwards [hEq] with x hx
  unfold allowedRadiusMax actualAllowedJointMax
  apply le_antisymm <;> refine iSup₂_le fun z hz=>iSup₂_le fun r hr=>?_
  · rw [hx z hz r]
    exact le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  · dsimp only
    rw [←hx z hz r]
    exact le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))

end
end R604
