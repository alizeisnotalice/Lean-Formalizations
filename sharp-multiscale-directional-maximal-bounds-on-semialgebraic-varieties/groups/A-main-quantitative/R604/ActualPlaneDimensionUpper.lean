module
public import R604.ActualPlaneFrameComparison
public import R604.ActualWallL2OperatorNorm

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

theorem actual_plane_finite_ae_eq {n d:ℕ}(E:Finset (PlaneMatrix n))
    (hE:∀P∈E,IsPlaneProjection d P){f g:Ambient n→ℂ}(hfg:f=ᵐ[volume]g):
    planeMaximal d E f=ᵐ[volume]planeMaximal d E g:=by
  have hAll:∀ᵐx:Ambient n∂volume,∀P∈E,planeMaximal d {P} f x=planeMaximal d {P} g x:=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun P hp=>plane_maximal_ae_eq P (hE P hp) hfg)
  filter_upwards [hAll] with x hx
  rw [planeMaximal_eq_biSup,planeMaximal_eq_biSup]
  apply le_antisymm <;> refine iSup₂_le fun P hP=>?_
  · rw [hx P hP];exact le_iSup_of_le P (le_iSup_of_le hP le_rfl)
  · rw [←hx P hP];exact le_iSup_of_le P (le_iSup_of_le hP le_rfl)

/-- Physical positive plane maximal norm is bounded by the group
operator on the canonical Stiefel frame. This compares all genuine
L² inputs in their original ambient dimension. -/
theorem actual_plane_frame_norm_compare {n d:ℕ}(hd:0<d)(E:Finset (PlaneMatrix (n+1)))
    (hE:∀P∈E,IsPlaneProjection d P):
    strongOperatorNorm 2 (planeMaximal d E)≤(2:ℝ≥0∞)^d*
      strongOperatorNorm 2 (groupMaximal (E.image flattenPlane) (actualPlaneGroupVectors (n+1) d)):=by
  unfold strongOperatorNorm
  refine iSup_le fun f=>iSup_le fun hf=>iSup_le fun h0=>?_
  let g:=hf.aestronglyMeasurable.mk f
  have hg:Measurable g:=hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg:f=ᵐ[volume]g:=hf.aestronglyMeasurable.ae_eq_mk
  have hgLp:MemLp g 2 volume:=hf.ae_eq hfg
  have hFin:=memLp_two_power_finite hf
  have hP:=actual_plane_finite_ae_eq E hE hfg
  have hG:=groupMaximal_ae_eq (E.image flattenPlane) (actualPlaneGroupVectors (n+1) d) hfg
  have hComp:=actual_plane_finite_frame_majorant E hE g hg (memLp_two_power_finite hgLp)
  have hPt:planeMaximal d E f≤ᵐ[volume]fun x=>(2:ℝ≥0∞)^d*groupMaximal (E.image flattenPlane) (actualPlaneGroupVectors (n+1) d) f x:=by
    filter_upwards [hComp,hP,hG] with x h1 h2 h3
    rw [h2,h3];exact h1
  have hMf: AEMeasurable (planeMaximal d E f) volume:=
    (plane_finite_strong_two hd E hE f hf.aestronglyMeasurable hFin).1
  let F:AmbientL2 (n+1):=hf.toLp f
  have hF:F=ᵐ[volume]f:=MemLp.coeFn_toLp hf
  have hGroup:AEMeasurable (groupMaximal (E.image flattenPlane) (actualPlaneGroupVectors (n+1) d) f) volume:=
    (groupMaximalL2_aemeasurable _ _ F).congr (groupMaximal_ae_eq _ _ hF)
  have hN:=ennL2Size_mono_ae hPt
  rw [ennL2Size_const_mul _ _ _ hGroup] at hN
  unfold ennL2Size at hN
  rw [←eLpNorm_ENN_two_power hMf,←eLpNorm_ENN_two_power hGroup] at hN
  have hRatio:=ENNReal.div_le_div hN (le_refl (eLpNorm f 2 volume))
  have hRatio':eLpNorm (planeMaximal d E f) 2 volume/eLpNorm f 2 volume≤
      (2:ℝ≥0∞)^d*(eLpNorm (groupMaximal (E.image flattenPlane) (actualPlaneGroupVectors (n+1) d) f) 2 volume/eLpNorm f 2 volume):=by
    simpa only [div_eq_mul_inv,mul_assoc] using hRatio
  exact hRatio'.trans (mul_le_mul' le_rfl (le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le h0 le_rfl))))

/-- Dimension-k part of the plane upper bound, preserving actual
carrier dimension and arbitrary at-most-N finite label sets. The
codimension improvement is a separate genuine estimate. -/
theorem actual_plane_dimension_upper (n d k:ℕ)(hd:0<d):
    ∃C M:ℕ,∀{D N:ℕ},1≤D→1≤N→∀{Z:Set (PlaneMatrix (n+1))},
      PlaneCarrier d k D Z→worstSubsetNorm Z N (planeMaximal d) 2≤
        (2:ℝ≥0∞)^d*(M:ℝ≥0∞)*((D+C:ℕ):ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N):=by
  obtain ⟨C,hC⟩:=actual_plane_frame_group_carrier (n+1) d
  obtain ⟨M,hM,H⟩:=actual_theorem_2_1 ((n+1)*(n+1)) n d k
  refine ⟨C+1,M,?_⟩
  intro D N hD hN Z hZ
  have hCarrier:=hC hZ
  let B:=D+C+1
  have hCarrier':GroupCarrier B k (flattenPlane '' Z) (actualPlaneGroupVectors (n+1) d):=by
    obtain ⟨hS,hG,hDim⟩:=hCarrier
    obtain ⟨A,hAS,hAD,hA⟩:=hS
    obtain ⟨G,hGS,hGD,hG⟩:=hG
    exact ⟨⟨A,by omega,by omega,hA⟩,⟨G,by omega,by omega,hG⟩,hDim⟩
  unfold worstSubsetNorm
  refine iSup_le fun E=>iSup_le fun hE=>iSup_le fun hCard=>?_
  have hG:=H (D:=B) (N:=N) (by omega) hN hCarrier' (E.image flattenPlane)
      (fun z hz=>by obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hz;exact ⟨P,hE hP,rfl⟩)
      ((Finset.card_image_le).trans hCard)
  have HH:=actual_plane_frame_norm_compare hd E (fun P hP=>hZ.1 P (hE hP))
  exact HH.trans (by simpa only [B,Nat.add_assoc,mul_assoc] using (mul_le_mul' (le_refl ((2:ℝ≥0∞)^d)) hG))

end
end R604
