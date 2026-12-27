module

public import R248.ActualSphereFluxIdentity

/-! ## R248.ActualSphereInvariance -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric
open scoped ENNReal NNReal Pointwise RealInnerProductSpace
noncomputable section

lemma orthogonal_preserves_volume {d:ℕ} (U:Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving U volume volume := by
  let b:=stdOrthonormalBasis ℝ (Space d)
  let c:=b.map U
  have h:=c.measurePreserving_repr_symm.comp b.measurePreserving_repr
  have he : (c.repr.symm ∘ b.repr) = U := by
    funext x
    change U (b.repr.symm (b.repr x))=U x
    simp
  rwa [he] at h

def sphereIsometry {d:ℕ} (U:Space d ≃ₗᵢ[ℝ] Space d) : UnitSphere d ≃ᵐ UnitSphere d where
  toFun u:=⟨U u.1,mem_sphere_zero_iff_norm.mpr (by rw [U.norm_map,sphere_unit_norm])⟩
  invFun u:=⟨U.symm u.1,mem_sphere_zero_iff_norm.mpr (by rw [U.symm.norm_map,sphere_unit_norm])⟩
  left_inv u:= by ext; simp
  right_inv u:=by ext; simp
  measurable_toFun:=(Continuous.subtype_mk (U.continuous.comp continuous_subtype_val) _).measurable
  measurable_invFun:=(Continuous.subtype_mk (U.symm.continuous.comp continuous_subtype_val) _).measurable

lemma sphereIsometry_val {d:ℕ} (U:Space d ≃ₗᵢ[ℝ] Space d) (u:UnitSphere d):
    (sphereIsometry U u:Space d)=U (u:Space d):=rfl

lemma sphereIsometry_cone_preimage {d:ℕ} (U:Space d ≃ₗᵢ[ℝ] Space d) (s:Set (UnitSphere d)):
    Ioo (0:ℝ) 1 • (Subtype.val '' (sphereIsometry U ⁻¹' s)) =
      U ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r,hr,y,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨r,hr,U u.1,⟨sphereIsometry U u,hu,rfl⟩,?_⟩
    rw [map_smul]
  · rintro ⟨r,hr,y,⟨v,hv,rfl⟩,h⟩
    let u:= (sphereIsometry U).symm v
    refine ⟨r,hr,u.1,⟨u,by simpa [u] using hv,rfl⟩,?_⟩
    apply U.injective
    rw [map_smul]
    have he:U u.1=v.1:=congrArg Subtype.val ((sphereIsometry U).apply_symm_apply v)
    rw [he]
    exact h

lemma sphereSurface_invariant {d:ℕ} (U:Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving (sphereIsometry U) (sphereSurface d) (sphereSurface d) := by
  refine ⟨(sphereIsometry U).measurable,?_⟩
  ext s hs
  rw [Measure.map_apply (sphereIsometry U).measurable hs]
  unfold sphereSurface
  rw [Measure.toSphere_apply' _ ((sphereIsometry U).measurable hs),
    Measure.toSphere_apply' _ hs,sphereIsometry_cone_preimage]
  congr 1
  have hU:=orthogonal_preserves_volume U
  have hcone : MeasurableSet (Ioo (0:ℝ) 1 • (Subtype.val '' s) : Set (Space d)) := by
    have he : (Ioo (0:ℝ) 1 • (Subtype.val '' s) : Set (Space d)) =
        Subtype.val '' (homeomorphUnitSphereProd (Space d) ⁻¹'
          (s ×ˢ Iio ⟨(1:ℝ),Set.mem_Ioi.2 one_pos⟩)) := by
      rw [← Homeomorph.image_symm, image_image]
      ext x
      constructor
      · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
        refine ⟨(v,⟨r,hr.1⟩),⟨hv,hr.2⟩,rfl⟩
      · rintro ⟨⟨v,r⟩,⟨hv,hr⟩,rfl⟩
        exact ⟨r.1,⟨r.2,hr⟩,v.1,⟨v,hv,rfl⟩,rfl⟩
    rw [he]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.mpr
      ((homeomorphUnitSphereProd (Space d)).measurable (hs.prod measurableSet_Iio))
  exact hU.measure_preimage hcone.nullMeasurableSet

end
end R248.Actual

end

/-! ## R248.ActualSphereIsotropy -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Pointwise
noncomputable section

lemma sphereProb_invariant {d:ℕ} (U:Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving (sphereIsometry U) (sphereProb d) (sphereProb d) := by
  refine ⟨(sphereIsometry U).measurable,?_⟩
  unfold sphereProb
  rw [Measure.map_smul,(sphereSurface_invariant U).map_eq]
  exact (sphereIsometry U).measurable.aemeasurable

def reflectCoordinate {d:ℕ} (i:Fin d) : Space d ≃ₗᵢ[ℝ] Space d :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j:Fin d=>
    if j=i then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) else LinearIsometryEquiv.refl ℝ ℝ)
lemma reflectCoordinate_apply {d:ℕ} (i j:Fin d) (x:Space d):
    reflectCoordinate i x j = if j=i then -x j else x j := by
  unfold reflectCoordinate
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  change (if j=i then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) else LinearIsometryEquiv.refl ℝ ℝ) (x j)=_
  split_ifs <;> rfl

def swapCoordinate {d:ℕ} (i j:Fin d) : Space d ≃ₗᵢ[ℝ] Space d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
lemma swapCoordinate_apply {d:ℕ} (i j k:Fin d) (x:Space d):
    swapCoordinate i j x k = x (Equiv.swap i j k) := by
  unfold swapCoordinate
  simp [LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft']
lemma sphere_coord_cont {d:ℕ} (i:Fin d):
    Continuous (fun u:UnitSphere d=>(u:Space d) i) :=
  ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _:Fin d=>ℝ))).comp continuous_subtype_val
lemma sphere_coord_abs_le {d:ℕ} (i:Fin d) (u:UnitSphere d) : |(u:Space d) i|≤1 := by
  have h:=PiLp.norm_apply_le u.1 i
  simpa [Real.norm_eq_abs,sphere_unit_norm u] using h
lemma sphere_coord_sq_sum {d:ℕ} (u:UnitSphere d) :
    ∑ i:Fin d,((u:Space d) i)^2=1 := by
  have h:=PiLp.norm_sq_eq_of_L2 (fun _:Fin d=>ℝ) u.1
  rw [sphere_unit_norm u,one_pow] at h
  simpa [Real.norm_eq_abs,sq_abs] using h.symm

lemma sphere_coord_integrable {d:ℕ} (hd:0<d) (i:Fin d):
    Integrable (fun u:UnitSphere d=>(u:Space d) i) (sphereProb d) := by
  letI:=sphereProb_probability hd
  letI : CompactSpace (UnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (sphere_coord_cont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma sphere_coord_prod_integrable {d:ℕ} (hd:0<d) (i j:Fin d):
    Integrable (fun u:UnitSphere d=>(u:Space d) i*(u:Space d) j) (sphereProb d) := by
  letI := sphereProb_probability hd
  letI : CompactSpace (UnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact ((sphere_coord_cont i).mul (sphere_coord_cont j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma sphere_coord_first_moment {d:ℕ} (i:Fin d) :
    (∫ u,(u:Space d) i ∂sphereProb d)=0 := by
  have h:=(sphereProb_invariant (reflectCoordinate i)).integral_comp
    (sphereIsometry (reflectCoordinate i)).measurableEmbedding (fun u=>u.1 i)
  change (∫ u,(reflectCoordinate i u.1) i ∂sphereProb d)=_ at h
  simp [reflectCoordinate_apply,integral_neg] at h
  linarith

lemma sphere_coord_pair_moment {d:ℕ} (hd:0<d) (i j:Fin d) :
    (∫ u,(u:Space d) i*(u:Space d) j ∂sphereProb d) = if i=j then (d:ℝ)⁻¹ else 0 := by
  let μ:=sphereProb d
  letI:=sphereProb_probability hd
  by_cases hij:i=j
  · subst j
    rw [if_pos rfl]
    have hl (j:Fin d):
      (∫ u,(u:Space d) j*(u:Space d) j ∂μ)=(∫ u,(u:Space d) i*(u:Space d) i ∂μ) := by
      have h:=(sphereProb_invariant (swapCoordinate i j)).integral_comp
        (sphereIsometry (swapCoordinate i j)).measurableEmbedding
        (fun u:UnitSphere d=>u.1 i*u.1 i)
      change (∫ u,(swapCoordinate i j u.1) i*(swapCoordinate i j u.1) i ∂μ)=_ at h
      have hh (x:Space d):(swapCoordinate i j x) i=x j := by
        rw [swapCoordinate_apply]
        exact congrArg x (Equiv.swap_apply_left i j)
      simp_rw [hh] at h
      exact h
    have hs : ∑ k:Fin d, (∫ u,(u:Space d) k*(u:Space d) k ∂μ) = 1 := by
      rw [←integral_finsetSum _ (fun k hk=>sphere_coord_prod_integrable hd k k)]
      simp_rw [←pow_two,sphere_coord_sq_sum,integral_const]
      simp
    simp_rw [hl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    have hdn:(d:ℝ)≠0:=by exact_mod_cast hd.ne'
    apply (mul_left_cancel₀ hdn)
    rw [mul_inv_cancel₀ hdn]
    exact hs
  · rw [if_neg hij]
    have h:=(sphereProb_invariant (reflectCoordinate i)).integral_comp
      (sphereIsometry (reflectCoordinate i)).measurableEmbedding (fun u:UnitSphere d=>u.1 i*u.1 j)
    change (∫ u,(reflectCoordinate i u.1) i*(reflectCoordinate i u.1) j ∂μ)=_ at h
    simp [reflectCoordinate_apply,Ne.symm hij,neg_mul,integral_neg] at h
    change -(∫ u,(u:Space d) i*(u:Space d) j ∂sphereProb d)=_ at h
    linarith

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end
