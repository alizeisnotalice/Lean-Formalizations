module
public import R604.ActualTheorem91

@[expose] public section
namespace R604
open Set MvPolynomial Polynomial MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- If the wall contains the entire original prepared graph, all
finite labels remain in the wall term and no false dimension
descent or fictitious empty comparison family is required. -/
theorem actual_remark_9_2_wall_contained {m a n s q D:ℕ}
    (P:WallPreparedGraphData m a (n+1) s q D)(Q:MvPolynomial (Fin a) ℝ)
    (hQ:∀z∈P.S,saEval Q z=0)(E:Finset P.labels):
    E.filter (P.onWall Q)=E∧P.offWallFinset Q E=∅:=by
  have hWall:∀z:P.labels,P.onWall Q z:=fun z=>hQ _ (P.graphPoint_mem z.property.1 z.property.2)
  constructor
  · ext z;simp [hWall]
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact z.property.2.2 (hQ _ (P.graphPoint_mem z.property.1 z.property.2.1))

/-- Every smaller prepared graph piece uses the same labels and
allowable radii; its actual smooth operator is bounded by the
corresponding original component operator. -/
theorem actual_remark_9_2_same_radii_mono {α:Type*}{n s:ℕ}
    {E F:Finset α}(hEF:E⊆F)(v:α→Fin s→Ambient (n+1))
    (U:α→Set (Fin s→ℝ))(f:AmbientL2 (n+1)):
    actualAllowedSmoothMax E v U f≤actualAllowedSmoothMax F v U f:=by
  intro x
  unfold actualAllowedSmoothMax allowedRadiusMax
  exact iSup₂_le fun z hz=>le_iSup_of_le z (le_iSup_of_le (hEF hz) le_rfl)

/-- Several prepared graphs: exact square-sum gluing and explicit
square-root-cardinality factor. Thus a polynomial number of
prepared pieces incurs only a polynomial complexity factor. -/
theorem actual_remark_9_2_square_sum {α β:Type*}{n s:ℕ}
    (I:Finset β)(E:Finset α)(F:β→Finset α)(hCover:∀z∈E,∃i∈I,z∈F i)
    (v:α→Fin s→Ambient (n+1))(U:α→Set (Fin s→ℝ))(f:AmbientL2 (n+1)):
    ennL2Size volume (actualAllowedSmoothMax E v U f)≤
      (∑i∈I,(ennL2Size volume (actualAllowedSmoothMax (F i) v U f))^2)^(1/2:ℝ)∧
    (∑i∈I,(ennL2Size volume (actualAllowedSmoothMax (F i) v U f))^2)^(1/2:ℝ)≤
      (I.card:ℝ≥0∞)^(1/2:ℝ)*(⨆i∈I,ennL2Size volume (actualAllowedSmoothMax (F i) v U f)):=by
  let H:=fun i=>actualAllowedSmoothMax (F i) v U f
  have hPoint:actualAllowedSmoothMax E v U f≤fun x=>(∑i∈I,(H i x)^2)^(1/2:ℝ):=by
    intro x
    unfold actualAllowedSmoothMax allowedRadiusMax
    refine iSup₂_le fun z hz=>?_
    obtain ⟨i,hi,hzF⟩:=hCover z hz
    have hZ:(⨆r∈U z,ENNReal.ofReal ‖actualAllowedSmoothRep (v z) f r x‖)≤H i x:=
      le_iSup_of_le z (le_iSup_of_le hzF le_rfl)
    have hI:(H i x)^2≤∑i∈I,(H i x)^2:=Finset.single_le_sum (f:=fun j=>(H j x)^2) (fun _ _=>zero_le) hi
    have hI':H i x≤(∑i∈I,(H i x)^2)^(1/2:ℝ):=by
      have H':=ENNReal.rpow_le_rpow hI (by norm_num:0≤(1/2:ℝ))
      simpa only [ennreal_half_square] using H'
    exact hZ.trans hI'
  constructor
  · apply (ennL2Size_mono_ae (Filter.Eventually.of_forall hPoint)).trans
    exact le_of_eq (ennL2Size_square_sum volume I H (fun i _=>actualAllowedSmoothMax_ae_measurable _ _ _ _))
  · let K:ℝ≥0∞:=⨆i∈I,ennL2Size volume (H i)
    have hTerm:∀i∈I,ennL2Size volume (H i)≤K:=fun i hi=>le_iSup_of_le i (le_iSup_of_le hi le_rfl)
    have hS:∑i∈I,(ennL2Size volume (H i))^2≤(I.card:ℝ≥0∞)*K^2:=by
      simpa using (Finset.sum_le_sum (s:=I) (f:=fun i=>(ennL2Size volume (H i))^2)
        (g:=fun _=>K^2) (fun i hi=>pow_le_pow_left' (hTerm i hi) 2))
    have H':=ENNReal.rpow_le_rpow hS (by norm_num:0≤(1/2:ℝ))
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),ennreal_half_square,K,H] using H'

end
end R604
