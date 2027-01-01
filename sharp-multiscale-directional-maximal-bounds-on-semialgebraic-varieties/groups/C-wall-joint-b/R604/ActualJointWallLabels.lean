module
public import R604.ActualWallAllLabels
public import R604.ActualJointWallPrepared
@[expose] public section
namespace R604
open Set MeasureTheory Filter MvPolynomial
open scoped Classical ENNReal
noncomputable section
/-- Reindexing by an injection preserves the original radius set
and actual smooth representatives exactly. -/
theorem actualAllowedJointMax_map {n s:ℕ}{α β:Type*}(Ψ:AmbientPacket s)(e:α↪β)(E:Finset α)
    (v:β→Fin s→Ambient (n+1))(U:β→Set (Fin s→ℝ))(f:AmbientL2 (n+1)):
    actualAllowedJointMax Ψ (E.map e) v U f=actualAllowedJointMax Ψ E (v∘e) (U∘e) f:=by
  funext x
  unfold actualAllowedJointMax allowedRadiusMax
  apply le_antisymm
  · refine iSup₂_le fun z hz=>?_
    obtain ⟨w,hw,rfl⟩:=Finset.mem_map.mp hz
    exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)
  · refine iSup₂_le fun z hz=>?_
    exact le_iSup_of_le (e z) (le_iSup_of_le (Finset.mem_map.mpr ⟨z,hz,rfl⟩) le_rfl)

theorem actual_joint_wall_full_label_split {m a n s q D:ℕ}(Ψ:AmbientPacket s)(P:WallPreparedGraphData m a (n+1) s q D)
    (Q:MvPolynomial (Fin a) ℝ)(E:Finset P.labels)(U:P.labels→Set (Fin s→ℝ))(f:AmbientL2 (n+1)):
    ennL2Size volume (actualAllowedJointMax Ψ E P.original U f)≤
      ennL2Size volume (actualAllowedJointMax Ψ (E.filter (P.onWall Q)) P.original U f)+
      ennL2Size volume (actualAllowedJointMax Ψ (P.offWallFinset Q E) (P.original∘P.offWallEmbed Q) (U∘P.offWallEmbed Q) f):=by
  have H:=actual_wall_allowed_partition E (P.onWall Q) U
      (fun z=>actualAllowedJointRep Ψ (P.original z) f)
      (fun z r=>(Lp.stronglyMeasurable _).aemeasurable.congr ((actualAllowedJointRep_spec Ψ (P.original z) f).1 r))
      ((ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>(actualAllowedJointRep_spec Ψ (P.original z) f).2))
  change ennL2Size volume (actualAllowedJointMax Ψ E P.original U f)≤
    ennL2Size volume (actualAllowedJointMax Ψ (E.filter (P.onWall Q)) P.original U f)+
    ennL2Size volume (actualAllowedJointMax Ψ (E.filter (fun z=>¬P.onWall Q z)) P.original U f) at H
  rw [←P.offWallFinset_exact Q E,actualAllowedJointMax_map Ψ] at H
  exact H

end
end R604
