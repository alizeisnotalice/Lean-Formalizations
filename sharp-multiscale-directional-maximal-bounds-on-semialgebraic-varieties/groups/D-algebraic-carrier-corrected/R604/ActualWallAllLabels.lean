module
public import R604.ActualWallPreparedOffwall

@[expose] public section
namespace R604
open Set MvPolynomial Polynomial MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000

def WallPreparedGraphData.labels {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D):Type:=
  {z:Ambient m×ℝ|z.1∈P.Y∧z.2∈Ioo (P.l z.1) (P.r z.1)}

def WallPreparedGraphData.onWall {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (Q:MvPolynomial (Fin a) ℝ)(z:P.labels):Prop:=saEval Q (P.graphPoint z.val.1 z.val.2)=0

def WallPreparedGraphData.offWallEmbed {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (Q:MvPolynomial (Fin a) ℝ):P.offWallLabels Q↪P.labels where
  toFun z:=⟨z.val,z.property.1,z.property.2.1⟩
  inj' :=fun x y h=>Subtype.ext (congrArg (fun z:P.labels=>z.val) h)

def WallPreparedGraphData.original {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (z:P.labels)(i:Fin s):Ambient n:=chainExtended (P.C z.val.1 i) 0 z.val.2

def WallPreparedGraphData.offWallFinset {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (Q:MvPolynomial (Fin a) ℝ)(E:Finset P.labels):Finset (P.offWallLabels Q):=
  E.preimage (P.offWallEmbed Q) (P.offWallEmbed Q).injective.injOn

theorem WallPreparedGraphData.offWallFinset_exact {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (Q:MvPolynomial (Fin a) ℝ)(E:Finset P.labels):
    (P.offWallFinset Q E).map (P.offWallEmbed Q)=E.filter (fun z=>¬P.onWall Q z):=by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hx,x.property.2.2⟩
  · intro hz
    obtain ⟨hE,hW⟩:=Finset.mem_filter.mp hz
    let x:P.offWallLabels Q:=⟨z.val,z.property.1,z.property.2,hW⟩
    have hx:P.offWallEmbed Q x=z:=rfl
    exact Finset.mem_map.mpr ⟨x,Finset.mem_preimage.mpr (hx.symm ▸ hE),hx⟩

/-- Reindexing by an injection preserves the original radius set
and actual smooth representatives exactly. -/
theorem actualAllowedSmoothMax_map {n s:ℕ}{α β:Type*}(e:α↪β)(E:Finset α)
    (v:β→Fin s→Ambient (n+1))(U:β→Set (Fin s→ℝ))(f:AmbientL2 (n+1)):
    actualAllowedSmoothMax (E.map e) v U f=actualAllowedSmoothMax E (v∘e) (U∘e) f:=by
  funext x
  unfold actualAllowedSmoothMax allowedRadiusMax
  apply le_antisymm
  · refine iSup₂_le fun z hz=>?_
    obtain ⟨w,hw,rfl⟩:=Finset.mem_map.mp hz
    exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)
  · refine iSup₂_le fun z hz=>?_
    exact le_iSup_of_le (e z) (le_iSup_of_le (Finset.mem_map.mpr ⟨z,hz,rfl⟩) le_rfl)

theorem actual_wall_full_label_split {m a n s q D:ℕ}(P:WallPreparedGraphData m a (n+1) s q D)
    (Q:MvPolynomial (Fin a) ℝ)(E:Finset P.labels)(U:P.labels→Set (Fin s→ℝ))(f:AmbientL2 (n+1)):
    ennL2Size volume (actualAllowedSmoothMax E P.original U f)≤
      ennL2Size volume (actualAllowedSmoothMax (E.filter (P.onWall Q)) P.original U f)+
      ennL2Size volume (actualAllowedSmoothMax (P.offWallFinset Q E) (P.original∘P.offWallEmbed Q) (U∘P.offWallEmbed Q) f):=by
  have H:=actual_wall_allowed_partition E (P.onWall Q) U
      (fun z=>actualAllowedSmoothRep (P.original z) f)
      (fun z r=>(Lp.stronglyMeasurable _).aemeasurable.congr ((actualAllowedSmoothRep_spec (P.original z) f).1 r))
      ((ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>(actualAllowedSmoothRep_spec (P.original z) f).2))
  change ennL2Size volume (actualAllowedSmoothMax E P.original U f)≤
    ennL2Size volume (actualAllowedSmoothMax (E.filter (P.onWall Q)) P.original U f)+
    ennL2Size volume (actualAllowedSmoothMax (E.filter (fun z=>¬P.onWall Q z)) P.original U f) at H
  rw [←P.offWallFinset_exact Q E,actualAllowedSmoothMax_map] at H
  exact H

end
end R604
