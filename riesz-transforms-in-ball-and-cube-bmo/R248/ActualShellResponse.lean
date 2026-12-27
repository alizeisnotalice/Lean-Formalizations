module

public import R248.ActualSphereGreenRegular
public import R248.ActualSphereInverseMoment
public import Mathlib.Analysis.Calculus.MeanValue
public import R248.ActualCubeLowerLaw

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

lemma sphere_coord_integrable {d:ℕ} (hd:0< d) (i:Fin d):
    Integrable (fun u:UnitSphere d=>(u:Space d) i) (sphereProb d) := by
  letI:=sphereProb_probability hd
  letI : CompactSpace (UnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (sphere_coord_cont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma sphere_coord_prod_integrable {d:ℕ} (hd:0< d) (i j:Fin d):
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

lemma sphere_coord_pair_moment {d:ℕ} (hd:0< d) (i j:Fin d) :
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

/-! ## R248.ActualSphereAngularMass -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section

def sphereAxisUnit {d:ℕ} (j:Fin d):UnitSphere d :=
  ⟨sphereAxis j,by simp [UnitSphere,sphereAxis_norm]⟩
lemma sphereAxisUnit_inner {d:ℕ} (j:Fin d) (u:UnitSphere d):
    ⟪u.1,(sphereAxisUnit j).1⟫_ℝ=u.1 j:=sphereAxis_inner _ _
def sphereAngularA (d:ℕ) (ρ:ℝ):ℝ:=sphereTau d 0 ρ

lemma spherePotential_mass {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,spherePotentialScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=sphereAngularA d ρ := by
  have hH:=sphereHom_degree_zero_harmonic (sphereHom_const (d:=d) 1)
  simpa [spherePotentialOp,sphereAngularA] using spherePotential_harmonic_multiplier hd hρ hρ1 hH v

lemma spherePotential_first_moment {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,⟪u.1,v.1⟫_ℝ * spherePotentialScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=sphereTau d 1 ρ :=by
  have hH:=sphereHom_degree_one_harmonic (sphereHom_inner v.1)
  have h:=spherePotential_harmonic_multiplier hd hρ hρ1 hH v
  change (∫ u:UnitSphere d,⟪u.1,v.1⟫_ℝ * spherePotentialScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=
    sphereTau d 1 ρ*⟪v.1,v.1⟫_ℝ at h
  rwa [real_inner_self_eq_norm_sq,sphere_unit_norm,one_pow,mul_one] at h

lemma sphereAngularA_beta {d:ℕ} (hd:2≤ d) (ρ:ℝ):
    sphereAngularA d ρ=∫ v,sphereBetaWeight ρ v ∂sphereBetaProb d :=by
  unfold sphereAngularA
  rw [sphereTau_beta_prob hd]
  simp

lemma sphereBetaProb_one_sub_moment {d:ℕ} (hd:2≤ d):
    (∫ v,1-v ∂sphereBetaProb d)=1/(d:ℝ) :=by
  letI:=sphereBetaProb_probability hd
  have hi:Integrable (fun v:ℝ=>v) (sphereBetaProb d):=sphereBetaProb_integrable_contOn hd continuousOn_id measurable_id
  rw [integral_sub (integrable_const _) hi,integral_const,sphereBetaProb_first_moment hd]
  simp

/-- Direct lower mass bound using the true beta first moment. The linear
minorant below is a Markov-type receiver, so no Jensen theorem is assumed. -/
lemma sphereAngularA_lower {d:ℕ} (hd:2≤ d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1):
    (1/2:ℝ)*(1-ρ^2+2/(d:ℝ))^(-(1/2:ℝ)) ≤ sphereAngularA d ρ := by
  letI:=sphereBetaProb_probability hd
  let C:ℝ:=(1-ρ^2+2/(d:ℝ))^(-(1/2:ℝ))
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0< d by omega)
  have hρsq:ρ^2<1:=by nlinarith
  have hC:0< C:=Real.rpow_pos_of_pos (by linarith [show 0<2/(d:ℝ) by positivity]) _
  rw [sphereAngularA_beta hd]
  have hw:=sphereBetaProb_integrable_contOn hd (sphereBetaWeight_contOn hρ hρ1) (sphereBetaWeight_measurable ρ)
  have hi : Integrable (fun v:ℝ=>1-v) (sphereBetaProb d):=
    (integrable_const _).sub (sphereBetaProb_integrable_contOn hd (f:=id) continuousOn_id measurable_id)
  have hlin (v:ℝ) (hv:v∈Icc 0 1):C*(1-(d:ℝ)/2*(1-v))≤ sphereBetaWeight ρ v:=by
    by_cases hv1:1-v≤2/(d:ℝ)
    · have hW:C≤ sphereBetaWeight ρ v:=by
        unfold C sphereBetaWeight
        have hD:0<1-ρ^2*v:=by nlinarith [mul_le_mul_of_nonneg_left hv.2 (sq_nonneg ρ)]
        apply Real.rpow_le_rpow_of_nonpos hD _ (by norm_num)
        have he:1-ρ^2*v=1-ρ^2+ρ^2*(1-v):=by ring
        rw [he]
        nlinarith [mul_le_mul_of_nonneg_right hρsq.le (sub_nonneg.mpr hv.2)]
      calc
        _≤ C*1:=mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hdR.le (sub_nonneg.mpr hv.2)]) hC.le
        _≤_:=by simpa using hW
    · have hvlt:2/(d:ℝ)<1-v:=lt_of_not_ge hv1
      have he:2<(1-v)*(d:ℝ):=(div_lt_iff₀ hdR).mp hvlt
      exact (mul_nonpos_of_nonneg_of_nonpos hC.le (by nlinarith)).trans
        (sphereBetaWeight_pos hρ hρ1 hv).le
  calc
    _=∫ v:ℝ,C*(1-(d:ℝ)/2*(1-v)) ∂sphereBetaProb d :=by
      rw [integral_const_mul,integral_sub (integrable_const _) (hi.const_mul _),
        integral_const,integral_const_mul,sphereBetaProb_one_sub_moment hd]
      simp only [probReal_univ,smul_eq_mul,one_mul]
      change (1/2:ℝ)*C=C*(1-(d:ℝ)/2*(1/(d:ℝ)))
      rw [show 1-(d:ℝ)/2*(1/(d:ℝ))=1/2 by field_simp [hdR.ne'] <;> ring]
      ring
    _≤_:=integral_mono_ae ((integrable_const _).sub (hi.const_mul _) |>.const_mul _) hw
      ((sphereBetaProb_ae_mem d).mono (fun v hv=>hlin v ⟨hv.1.le,hv.2.le⟩))

lemma sphereAngularA_upper {d:ℕ} (hd:2≤ d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1):
    sphereAngularA d ρ≤(1-ρ)^(-(1/2:ℝ)) :=by
  have h:=(sphereTau_nonneg_le hd 0 hρ hρ1).2
  simpa [sphereAngularA] using h

/-- A bound for the actual angular first gap: A−τ₁, with a true beta moment,
uniform for h=1−ρ≥1/d. -/
lemma sphereAngular_gap_bound {d:ℕ} (hd:2≤ d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1):
    sphereAngularA d ρ-sphereTau d 1 ρ≤
      (1-ρ)^(-(1/2:ℝ))*((1-ρ)+1/(d:ℝ)) :=by
  letI:=sphereBetaProb_probability hd
  let w:=sphereBetaWeight ρ
  let C:ℝ:=(1-ρ)^(-(1/2:ℝ))
  have hi:=sphereBetaProb_integrable_contOn hd (sphereBetaWeight_contOn hρ hρ1) (sphereBetaWeight_measurable ρ)
  have hj:Integrable (fun v=>sphereBetaWeight ρ v*(ρ*v)) (sphereBetaProb d):=sphereBetaProb_integrable_contOn hd
    ((sphereBetaWeight_contOn hρ hρ1).mul (continuous_const.mul continuous_id).continuousOn)
    ((sphereBetaWeight_measurable ρ).mul (measurable_const.mul measurable_id))
  rw [sphereAngularA_beta hd,sphereTau_beta_prob hd]
  simp only [pow_one]
  rw [←integral_sub hi hj]
  have he: (∫ v,w v-w v*(ρ*v) ∂sphereBetaProb d)=
      ∫ v,w v*(1-ρ*v) ∂sphereBetaProb d:=integral_congr_ae (Eventually.of_forall (fun _=>by ring))
  change (∫ v,w v-w v*(ρ*v) ∂sphereBetaProb d)≤_
  rw [he]
  have hI:Integrable (fun v:ℝ=>1-ρ*v) (sphereBetaProb d):=
    sphereBetaProb_integrable_contOn hd (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      (measurable_const.sub (measurable_const.mul measurable_id))
  have hM:(∫ v,w v*(1-ρ*v) ∂sphereBetaProb d)≤∫ v,C*(1-ρ*v) ∂sphereBetaProb d:=by
    apply integral_mono_ae
      (by
        have he : (fun v=>w v*(1-ρ*v)) = w - (fun v=>w v*(ρ*v)) := by funext v; rw [Pi.sub_apply,mul_sub,mul_one]
        rw [he]; exact hi.sub hj) (hI.const_mul _)
    filter_upwards [sphereBetaProb_ae_mem d] with v hv
    exact mul_le_mul_of_nonneg_right (sphereBetaWeight_le hρ hρ1 ⟨hv.1.le,hv.2.le⟩)
      (by nlinarith [mul_le_mul_of_nonneg_left hv.2.le hρ])
  calc
    _≤_:=hM
    _=C*(1-ρ*(1-1/(d:ℝ))):=by
      rw [integral_const_mul,integral_sub (integrable_const _)
        ((sphereBetaProb_integrable_contOn hd (f:=fun v:ℝ=>v) continuousOn_id measurable_id).const_mul ρ),
        integral_const,integral_const_mul,sphereBetaProb_first_moment hd]
      simp
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (sub_nonneg.mpr hρ1.le) _)
      have hdR:0<(d:ℝ):=by exact_mod_cast (show 0< d by omega)
      have hh : ρ*(1/(d:ℝ))≤1/(d:ℝ):=mul_le_of_le_one_left (by positivity) hρ1.le
      nlinarith

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereRotation -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000

/-- Actual orthonormal two-frame extension. No conditional-coordinate law is
assumed: the extension comes from finite-dimensional Euclidean geometry. -/
lemma sphere_frame_isometry {d:ℕ} {i j:Fin d} (hij:i≠j) {x y:Space d}
    (hx:‖x‖=1) (hy:‖y‖=1) (hxy:⟪x,y⟫_ℝ=0):
    ∃ U:Space d≃ₗᵢ[ℝ]Space d,U (sphereAxis i)=x ∧ U (sphereAxis j)=y := by
  let w:Fin d→Space d:=fun k=>if k=i then x else y
  let s:Set (Fin d):={i,j}
  have hw:Orthonormal ℝ (s.restrict w) := by
    classical
    rw [orthonormal_iff_ite]
    intro a b
    change ⟪w a.1,w b.1⟫_ℝ = (if a=b then 1 else 0)
    have ha:a.1=i∨a.1=j:=by exact (Set.mem_insert_iff.mp a.2).imp id (fun h=>Set.mem_singleton_iff.mp h)
    have hb:b.1=i∨b.1=j:=by exact (Set.mem_insert_iff.mp b.2).imp id (fun h=>Set.mem_singleton_iff.mp h)
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · have hab:a=b:=Subtype.ext (ha.trans hb.symm)
      simp only [Set.restrict_apply,w,ha,hb,ite_true,hab,ite_true,real_inner_self_eq_norm_sq,hx,one_pow]
    · have hab:a≠b:=by intro h;apply hij;rw [←ha,←hb,h]
      simp [w,ha,hb,hij,Ne.symm hij,hab,hxy]
    · have hab:a≠b:=by intro h;apply hij;rw [←hb,←ha,h]
      simp [w,ha,hb,hij,Ne.symm hij,hab,real_inner_comm x y,hxy]
    · have hab:a=b:=Subtype.ext (ha.trans hb.symm)
      simp only [Set.restrict_apply,w,ha,hb,if_neg (Ne.symm hij),hab,ite_true,real_inner_self_eq_norm_sq,hy,one_pow]
  obtain ⟨B,hB⟩:=hw.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace_fin] : Module.finrank ℝ (Space d)=Fintype.card (Fin d))
  refine ⟨B.repr.symm,?_,?_⟩
  · unfold sphereAxis
    rw [B.repr_symm_single,hB i (by simp [s])]
    simp [w]
  · unfold sphereAxis
    rw [B.repr_symm_single,hB j (by simp [s])]
    simp [w,Ne.symm hij]

/-- A genuine orthogonal frame in the plane of a unit point and coordinate
axis, yielding the exact transverse coordinate map. -/
lemma sphere_axis_frame {d:ℕ} {i j:Fin d} (hij:i≠j) (v:UnitSphere d)
    (hv:|v.1 i|<1):
    ∃ U:Space d≃ₗᵢ[ℝ]Space d,
      U (sphereAxis j)=v.1 ∧
      ∀ u:Space d,(U u) i=v.1 i*u j+Real.sqrt (1-(v.1 i)^2)*u i := by
  let t:=v.1 i
  let a:=Real.sqrt (1-t^2)
  have ha0:0<1-t^2:=by
    have h:=abs_lt.mp hv
    dsimp [t] at *
    nlinarith
  have ha:0< a:=Real.sqrt_pos.mpr ha0
  have ha2:a^2=1-t^2:=Real.sq_sqrt ha0.le
  let w:Space d:=a⁻¹ • (sphereAxis i-t • v.1)
  have hvnorm:=sphere_unit_norm v
  have hvi:⟪v.1,sphereAxis i⟫_ℝ=t:=sphereAxis_inner _ _
  have hin:⟪v.1,v.1⟫_ℝ=1:=by rw [real_inner_self_eq_norm_sq,hvnorm,one_pow]
  have hnorm:‖sphereAxis i-t • v.1‖=a:=by
    apply (sq_eq_sq₀ (norm_nonneg _) ha.le).mp
    rw [norm_sub_sq_real,sphereAxis_norm,norm_smul,Real.norm_eq_abs,hvnorm,mul_one,sq_abs,
      real_inner_smul_right,real_inner_comm v.1 (sphereAxis i),hvi,ha2]
    ring
  have hw:‖w‖=1:=by unfold w;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),hnorm,inv_mul_cancel₀ ha.ne']
  have hwv:⟪w,v.1⟫_ℝ=0:=by
    unfold w
    rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_comm v.1 (sphereAxis i),hvi,hin]
    ring
  obtain ⟨U,hUi,hUj⟩:=sphere_frame_isometry hij hw hvnorm hwv
  refine ⟨U,hUj,?_⟩
  intro u
  have he:sphereAxis i=t • v.1+a • w:=by
    unfold w
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    abel
  rw [←sphereAxis_inner (U u) i,he,inner_add_right,real_inner_smul_right,real_inner_smul_right,←hUj,←hUi,
    U.inner_map_map,U.inner_map_map,sphereAxis_inner,sphereAxis_inner,hUj]

def sphereAngularFunction (d:ℕ) (ω:ℝ) (i j:Fin d) (ρ z:ℝ):ℝ:=
  ∫ u:UnitSphere d,Real.cos (ω*(z*u.1 j+Real.sqrt ((d:ℝ)-z^2)*u.1 i))*
    spherePotentialScalar d ρ (u.1 j) ∂sphereProb d

/-- Actual zonal law in a fixed reference frame. The varying physical pole
is moved by a true orthogonal transformation, and its coordinate along the
original axis becomes the explicit two-coordinate expression. -/
theorem sphereAngularFunction_eq {d:ℕ} {i j:Fin d} (hij:i≠j) (v:UnitSphere d)
    (hv:|v.1 i|<1) (ω ρ:ℝ):
    spherePotentialOp ρ (fun u=>Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)) v=
      sphereAngularFunction d ω i j ρ (Real.sqrt (d:ℝ)*v.1 i) := by
  obtain ⟨U,hUj,hUi⟩:=sphere_axis_frame hij v hv
  have h:=(sphereProb_invariant U).integral_comp (sphereIsometry U).measurableEmbedding
    (fun u:UnitSphere d=>Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)*
      spherePotentialScalar d ρ ⟪u.1,v.1⟫_ℝ)
  unfold spherePotentialOp sphereAngularFunction
  rw [←h]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  change Real.cos (ω*Real.sqrt (d:ℝ)*(U u.1) i)*spherePotentialScalar d ρ ⟪U u.1,v.1⟫_ℝ=_
  have hD:0≤(d:ℝ):=by positivity
  have hv2:0≤1-(v.1 i)^2:=by nlinarith [abs_lt.mp hv]
  have hs:Real.sqrt (d:ℝ)*Real.sqrt (1-(v.1 i)^2)=
      Real.sqrt ((d:ℝ)-(Real.sqrt (d:ℝ)*v.1 i)^2):=by
    rw [←Real.sqrt_mul hD, mul_pow,Real.sq_sqrt hD]
    congr 1
    ring
  rw [hUi,←hUj,U.inner_map_map,sphereAxis_inner,hUj]
  congr 1
  congr 1
  calc
    _=ω*(Real.sqrt (d:ℝ)*v.1 i*u.1 j+
      (Real.sqrt (d:ℝ)*Real.sqrt (1-(v.1 i)^2))*u.1 i):=by ring
    _=_:=by rw [hs]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSpherePotentialCS -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereIntegral_CS_pos {d:ℕ} (hd:0< d) {f g:UnitSphere d→ℝ}
    (hf:Continuous f) (hg:Continuous g)
    (hA:0<∫ u,f u^2 ∂sphereProb d) (hB:0<∫ u,g u^2 ∂sphereProb d):
    (∫ u,f u*g u ∂sphereProb d)≤
      Real.sqrt ((∫ u,f u^2 ∂sphereProb d)*(∫ u,g u^2 ∂sphereProb d)) := by
  let A:=∫ u,f u^2 ∂sphereProb d
  let B:=∫ u,g u^2 ∂sphereProb d
  let C:=∫ u,f u*g u ∂sphereProb d
  let c:=Real.sqrt (B/A)
  have hA0:0< A:=hA
  have hB0:0< B:=hB
  have hc:0< c:=Real.sqrt_pos.mpr (div_pos hB0 hA0)
  have hcs:c^2=B/A:=Real.sq_sqrt (div_nonneg hB0.le hA0.le)
  have hi1:Integrable (fun u=>c^2*f u^2) (sphereProb d):=
    sphereProb_integrable_cont hd (continuous_const.mul (hf.pow 2))
  have hi2:Integrable (fun u=>2*c*(f u*g u)) (sphereProb d):=
    sphereProb_integrable_cont hd (continuous_const.mul (hf.mul hg))
  have hi3:Integrable (fun u=>g u^2) (sphereProb d):=
    sphereProb_integrable_cont hd (hg.pow 2)
  have hnon:0≤∫ u,(c*f u-g u)^2 ∂sphereProb d:=integral_nonneg (fun _=>sq_nonneg _)
  have he:(∫ u,(c*f u-g u)^2 ∂sphereProb d)=c^2*A-2*c*C+B:=by
    calc
      _=∫ u,c^2*f u^2-2*c*(f u*g u)+g u^2 ∂sphereProb d:=
        integral_congr_ae (Eventually.of_forall (fun _=>by ring))
      _=_:=by
        have ha:=integral_add (hi1.sub hi2) hi3
        have hb:=integral_sub hi1 hi2
        rw [show (∫ u,c^2*f u^2-2*c*(f u*g u)+g u^2 ∂sphereProb d)=
          (∫ u,c^2*f u^2-2*c*(f u*g u) ∂sphereProb d)+(∫ u,g u^2 ∂sphereProb d) from ha,
          show (∫ u,c^2*f u^2-2*c*(f u*g u) ∂sphereProb d)=
          (∫ u,c^2*f u^2 ∂sphereProb d)-(∫ u,2*c*(f u*g u) ∂sphereProb d) from hb,
          integral_const_mul,integral_const_mul]
  rw [he,hcs,div_mul_cancel₀ _ hA0.ne'] at hnon
  have hcb : c*Real.sqrt (A*B)=B:=by
    apply (sq_eq_sq₀ (mul_nonneg hc.le (Real.sqrt_nonneg _)) hB0.le).mp
    rw [mul_pow,hcs,Real.sq_sqrt (mul_nonneg hA0.le hB0.le)]
    field_simp [hA0.ne'] <;> ring
  change C≤ Real.sqrt (A*B)
  apply le_of_mul_le_mul_left (a:=c) _ hc
  rw [hcb]
  linarith

lemma spherePoissonKernel_pos {d:ℕ} {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    (u v:UnitSphere d):0< spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ := by
  unfold spherePoissonScalar
  exact div_pos (by nlinarith) (Real.rpow_pos_of_pos (D_rho_pos hρ hρ1 (sphereInner_abs_le u v)) _)

lemma spherePotentialRadial_L1 {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (hgap:1/(d:ℝ)≤1-ρ^2) (v:UnitSphere d):
    (∫ u:UnitSphere d,|spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ| ∂sphereProb d)
      ≤ 3*Real.sqrt (d:ℝ)/(1-ρ^2) := by
  let s:=1-ρ^2
  let t (u:UnitSphere d):ℝ:=⟪u.1,v.1⟫_ℝ
  let D (u:UnitSphere d):ℝ:=D_rho ρ (t u)
  let P (u:UnitSphere d):ℝ:=spherePoissonScalar d ρ (t u)
  let f (u:UnitSphere d):ℝ:=|t u-ρ| *Real.sqrt (P u)
  let g (u:UnitSphere d):ℝ:=Real.sqrt (P u/D u)
  have hs:0< s:=by unfold s;nlinarith
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0< d by omega)
  have hD:∀ u,0< D u:=fun u=>D_rho_pos hρ.le hρ1 (sphereInner_abs_le u v)
  have hP:∀ u,0< P u:=fun u=>spherePoissonKernel_pos hρ.le hρ1 u v
  have hPc:Continuous P:=spherePoissonKernel_cont hρ.le hρ1 v
  have htc:Continuous t:=continuous_subtype_val.inner continuous_const
  have hDc:Continuous D:=by unfold D D_rho;fun_prop
  have hf:Continuous f:=((htc.sub continuous_const).abs).mul hPc.sqrt
  have hg:Continuous g:=(hPc.div hDc (fun u=>(hD u).ne')).sqrt
  have hf2 : (∫ u,f u^2 ∂sphereProb d)=s/(d:ℝ) :=by
    rw [←spherePoisson_variance hd hρ hρ1 v]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    dsimp only [f]
    rw [mul_pow,sq_abs,Real.sq_sqrt (hP u).le]
  have hg2 : (∫ u,g u^2 ∂sphereProb d)=s⁻¹+4*ρ^2/((d:ℝ)*s^2) :=by
    rw [←spherePoisson_inverse_moment hd hρ hρ1 v]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    change (Real.sqrt (P u/D u))^2=_
    rw [Real.sq_sqrt (div_nonneg (hP u).le (hD u).le)]
    rfl
  have hcs:=sphereIntegral_CS_pos (by omega) hf hg (by rw [hf2];positivity) (by rw [hg2];positivity)
  rw [hf2,hg2] at hcs
  have hbound:(s/(d:ℝ))*(s⁻¹+4*ρ^2/((d:ℝ)*s^2))≤5/(d:ℝ) := by
    have hds:1≤(d:ℝ)*s:=(div_le_iff₀ hdR).mp hgap |>.trans_eq (mul_comm _ _)
    have hρsq:ρ^2≤1:=by nlinarith
    have hh:4*ρ^2≤4*((d:ℝ)*s):=by linarith
    calc
      _=1/(d:ℝ)+4*ρ^2/((d:ℝ)*(d:ℝ)*s):=by field_simp [hdR.ne',hs.ne'] <;> ring
      _≤1/(d:ℝ)+4/(d:ℝ):=by
        gcongr
        · nlinarith
        · nlinarith [mul_le_mul_of_nonneg_left hds hdR.le]
      _=5/(d:ℝ):=by ring
  have hroot:Real.sqrt ((s/(d:ℝ))*(s⁻¹+4*ρ^2/((d:ℝ)*s^2)))≤3/Real.sqrt (d:ℝ) := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    calc
      _≤5/(d:ℝ):=hbound
      _≤(3/Real.sqrt (d:ℝ))^2:=by
        rw [div_pow,Real.sq_sqrt hdR.le]
        gcongr
        norm_num
  have he : ∀ u,|spherePotentialDr d ρ (t u)|=((d:ℝ)-1)/s*(f u*g u) :=by
    intro u
    have hdn:0≤(d:ℝ)-1:=by exact sub_nonneg.mpr (by exact_mod_cast (show 1≤ d by omega))
    unfold spherePotentialDr f g
    rw [abs_mul,abs_mul,abs_of_nonneg hdn,abs_of_pos (Real.rpow_pos_of_pos (hD u) _)]
    have hpw:Real.sqrt (P u)*Real.sqrt (P u/D u)=P u*(D u)^(-(1/2:ℝ)) :=by
      rw [Real.sqrt_div (hP u).le,←mul_div_assoc,Real.mul_self_sqrt (hP u).le,Real.sqrt_eq_rpow,
        Real.rpow_neg (hD u).le,div_eq_mul_inv]
    rw [mul_assoc (|t u-ρ|),hpw]
    change ((d:ℝ)-1)*|t u-ρ| *(D u)^(-((d:ℝ)+1)/2) =
      ((d:ℝ)-1)/s*(|t u-ρ| *((s/(D u)^((d:ℝ)/2))*(D u)^(-(1/2:ℝ))))
    rw [div_eq_mul_inv s,←Real.rpow_neg (hD u).le]
    rw [show (D u)^(-((d:ℝ)+1)/2)=(D u)^(-((d:ℝ)/2))*(D u)^(-(1/2:ℝ)) by
      rw [←Real.rpow_add (hD u)];congr 1;ring]
    field_simp [hs.ne'] <;> ring
  change (∫ u,|spherePotentialDr d ρ (t u)| ∂sphereProb d)≤3*Real.sqrt (d:ℝ)/s
  simp_rw [he,integral_const_mul]
  have hc0:0≤((d:ℝ)-1)/s:=div_nonneg (by linarith [show (3:ℝ)≤ d by exact_mod_cast hd]) hs.le
  calc
    _≤((d:ℝ)-1)/s*(3/Real.sqrt (d:ℝ)):=mul_le_mul_of_nonneg_left (hcs.trans hroot) hc0
    _≤_:=by
      have hsd:=Real.sq_sqrt hdR.le
      have h1:0< Real.sqrt (d:ℝ):=Real.sqrt_pos.mpr hdR
      calc
        _≤(d:ℝ)/s*(3/Real.sqrt (d:ℝ)):=by gcongr;linarith
        _=3*Real.sqrt (d:ℝ)/s:=by
          field_simp [h1.ne',hs.ne']
          nlinarith

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereAngularMoment -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000

def sphereAngularMeasureWeight {d:ℕ} (ρ:ℝ) (j:Fin d) (u:UnitSphere d):ℝ:=
  spherePotentialScalar d ρ (u.1 j)
lemma sphereAngularMeasureWeight_pos {d:ℕ} {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    (j:Fin d) (u:UnitSphere d):
    0< sphereAngularMeasureWeight ρ j u :=
  Real.rpow_pos_of_pos (D_rho_pos hρ hρ1 (sphere_coord_abs_le j u)) _
lemma sphereAngularMeasureWeight_cont {d:ℕ} {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (j:Fin d):
    Continuous (sphereAngularMeasureWeight ρ j) :=by
  unfold sphereAngularMeasureWeight spherePotentialScalar
  simpa only [sphereAxisUnit_inner] using sphereZonalPower_cont hρ hρ1 (-((d:ℝ)-1)/2) (sphereAxisUnit j)
lemma sphereAngular_weight_mass {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (j:Fin d):
    (∫ u:UnitSphere d,sphereAngularMeasureWeight ρ j u ∂sphereProb d)=sphereAngularA d ρ :=by
  unfold sphereAngularMeasureWeight
  simpa only [sphereAxisUnit_inner] using spherePotential_mass hd hρ hρ1 (sphereAxisUnit j)
lemma sphereAngular_weight_first {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (j:Fin d):
    (∫ u:UnitSphere d,u.1 j*sphereAngularMeasureWeight ρ j u ∂sphereProb d)=sphereTau d 1 ρ :=by
  unfold sphereAngularMeasureWeight
  simpa only [sphereAxisUnit_inner] using spherePotential_first_moment hd hρ hρ1 (sphereAxisUnit j)
lemma sphereAngular_weight_gap {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (j:Fin d):
    (∫ u:UnitSphere d,(1-u.1 j)*sphereAngularMeasureWeight ρ j u ∂sphereProb d) =
      sphereAngularA d ρ-sphereTau d 1 ρ :=by
  have hw:=sphereAngularMeasureWeight_cont hρ.le hρ1 j
  simp_rw [sub_mul,one_mul]
  rw [integral_sub (sphereProb_integrable_cont (by omega) hw)
    (sphereProb_integrable_cont (by omega) ((sphere_coord_cont j).fun_mul hw)),
    sphereAngular_weight_mass hd hρ hρ1,sphereAngular_weight_first hd hρ hρ1]

/-- All actual transverse coordinates have identical second moments after
the zonal weight. Reflection and permutation act on true surface measure. -/
lemma sphereAngular_transverse_eq {d:ℕ} {ρ:ℝ} (j i k:Fin d) (hij:i≠j) (hkj:k≠j):
    (∫ u:UnitSphere d,(u.1 i)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d)=
      (∫ u:UnitSphere d,(u.1 k)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d) := by
  have h:=(sphereProb_invariant (swapCoordinate i k)).integral_comp
    (sphereIsometry (swapCoordinate i k)).measurableEmbedding
    (fun u:UnitSphere d=>(u.1 i)^2*sphereAngularMeasureWeight ρ j u)
  change (∫ u:UnitSphere d,((swapCoordinate i k) u.1 i)^2*
    spherePotentialScalar d ρ ((swapCoordinate i k) u.1 j) ∂sphereProb d)=_ at h
  have he (u:Space d):(swapCoordinate i k u) i=u k := by
    rw [swapCoordinate_apply,Equiv.swap_apply_left]
  have he2 (u:Space d):(swapCoordinate i k u) j=u j :=by
    rw [swapCoordinate_apply,Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) (Ne.symm hkj)]
  simp_rw [he,he2] at h
  exact h.symm

lemma sphereAngular_transverse_sum {d:ℕ} (hd:2≤ d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    (j i:Fin d) (hij:i≠j):
    ((d:ℝ)-1)*(∫ u:UnitSphere d,(u.1 i)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d) =
      ∫ u:UnitSphere d,(1-(u.1 j)^2)*sphereAngularMeasureWeight ρ j u ∂sphereProb d := by
  classical
  let s:Finset (Fin d):=univ.erase j
  have hcard:s.card=d-1:=by simp [s]
  have hw:=sphereAngularMeasureWeight_cont hρ hρ1 j
  have hi (k:Fin d):Integrable (fun u:UnitSphere d=>(u.1 k)^2*sphereAngularMeasureWeight ρ j u)
    (sphereProb d):=sphereProb_integrable_cont (by omega) (((sphere_coord_cont k).pow 2).mul hw)
  have hsum :(∑ k∈s,∫ u:UnitSphere d,(u.1 k)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d)=
      ∫ u:UnitSphere d,(1-(u.1 j)^2)*sphereAngularMeasureWeight ρ j u ∂sphereProb d :=by
    rw [←integral_finsetSum _ (fun k hk=>hi k)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    dsimp only
    rw [←Finset.sum_mul]
    have h:=Finset.sum_erase_add _ (fun k:Fin d=>(u.1 k)^2) (mem_univ j)
    rw [sphere_coord_sq_sum u] at h
    dsimp only at h
    congr 1
    change (∑ k∈univ.erase j,(u.1 k)^2)=1-(u.1 j)^2
    linarith
  have he : (∑ k∈s,∫ u:UnitSphere d,(u.1 k)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d)=
      ∑ _k∈s,∫ u:UnitSphere d,(u.1 i)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d :=by
    apply Finset.sum_congr rfl
    intro k hk
    exact sphereAngular_transverse_eq j k i (Finset.mem_erase.mp hk).1 hij
  rw [he,Finset.sum_const,nsmul_eq_mul,hcard,Nat.cast_sub (by omega)] at hsum
  push_cast at hsum
  exact hsum

lemma sphereAngular_transverse_bound {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (j i:Fin d) (hij:i≠j):
    (∫ u:UnitSphere d,(u.1 i)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d) ≤
      2*(sphereAngularA d ρ-sphereTau d 1 ρ)/((d:ℝ)-1) :=by
  have h:=sphereAngular_transverse_sum (by omega) hρ.le hρ1 j i hij
  have hw:=sphereAngularMeasureWeight_cont hρ.le hρ1 j
  have h1:Integrable (fun u:UnitSphere d=>(1-(u.1 j)^2)*sphereAngularMeasureWeight ρ j u) (sphereProb d):=
    sphereProb_integrable_cont (by omega) ((continuous_const.sub ((sphere_coord_cont j).pow 2)).mul hw)
  have h2:Integrable (fun u:UnitSphere d=>2*(1-u.1 j)*sphereAngularMeasureWeight ρ j u) (sphereProb d):=
    sphereProb_integrable_cont (by omega)
    ((continuous_const.mul (continuous_const.sub (sphere_coord_cont j))).mul hw)
  have hh:(∫ u:UnitSphere d,(1-(u.1 j)^2)*sphereAngularMeasureWeight ρ j u ∂sphereProb d)≤
      ∫ u:UnitSphere d,2*(1-u.1 j)*sphereAngularMeasureWeight ρ j u ∂sphereProb d :=by
    apply integral_mono h1 h2
    intro u
    apply mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1-u.1 j)]) (sphereAngularMeasureWeight_pos hρ.le hρ1 j u).le
  simp_rw [mul_assoc (2:ℝ),integral_const_mul,sphereAngular_weight_gap hd hρ hρ1] at hh
  have hd3:(3:ℝ)≤ d:=by exact_mod_cast hd
  have hdR:0<(d:ℝ)-1:=by linarith
  apply (le_div_iff₀ hdR).mpr
  rw [mul_comm,h]
  exact hh

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereAngularCoefficient -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000

def sphereAngularB {d:ℕ} (ω ρ:ℝ) (i j:Fin d):ℝ:=
  ∫ u:UnitSphere d,u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)*
    sphereAngularMeasureWeight ρ j u ∂sphereProb d

lemma sphereAngularB_le {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (ω:ℝ) (i j:Fin d):
    sphereAngularB ω ρ i j≤ sphereAngularA d ρ :=by
  unfold sphereAngularB
  rw [←sphereAngular_weight_mass hd hρ hρ1 j]
  have hw:=sphereAngularMeasureWeight_cont hρ.le hρ1 j
  have hf:Continuous (fun u:UnitSphere d=>u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)) :=
    (sphere_coord_cont j).mul (Real.continuous_cos.comp (continuous_const.mul (sphere_coord_cont i)))
  apply integral_mono (sphereProb_integrable_cont (by omega) (hf.mul hw))
    (sphereProb_integrable_cont (by omega) hw)
  intro u
  have hu:|u.1 j|≤1:=sphere_coord_abs_le j u
  have hp:u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)≤1 :=by
    calc
      _≤|u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)|:=le_abs_self _
      _≤1:=by rw [abs_mul];exact mul_le_one₀ hu (abs_nonneg _) (Real.abs_cos_le_one _)
  exact (mul_le_mul_of_nonneg_right hp (sphereAngularMeasureWeight_pos hρ.le hρ1 j u).le).trans_eq (one_mul _)

lemma sphereAngularB_lower {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (ω:ℝ) (i j:Fin d) (hij:i≠j):
    sphereAngularA d ρ-(1+(ω^2*(d:ℝ))/((d:ℝ)-1))*(sphereAngularA d ρ-sphereTau d 1 ρ) ≤
      sphereAngularB ω ρ i j :=by
  let A:=sphereAngularA d ρ
  let G:=A-sphereTau d 1 ρ
  let W:=sphereAngularMeasureWeight ρ j
  let Z (u:UnitSphere d):ℝ:=ω*Real.sqrt (d:ℝ)*u.1 i
  have hw:=sphereAngularMeasureWeight_cont hρ.le hρ1 j
  have hZ:Continuous Z:=continuous_const.mul (sphere_coord_cont i)
  have hP:∀ u,0≤ W u:=fun u=>(sphereAngularMeasureWeight_pos hρ.le hρ1 j u).le
  have h1:Integrable (fun u:UnitSphere d=>u.1 j*Real.cos (Z u)*W u) (sphereProb d):=
    sphereProb_integrable_cont (by omega) (((sphere_coord_cont j).mul (Real.continuous_cos.comp hZ)).mul hw)
  have h2:Integrable (fun u:UnitSphere d=>(u.1 i)^2*W u) (sphereProb d):=
    sphereProb_integrable_cont (by omega) (((sphere_coord_cont i).pow 2).mul hw)
  have h3:Integrable (fun u:UnitSphere d=>u.1 j*W u) (sphereProb d):=
    sphereProb_integrable_cont (by omega) ((sphere_coord_cont j).mul hw)
  let c:=ω^2*(d:ℝ)/2
  have hc:0≤ c:=by unfold c;positivity
  have he:∀ u:UnitSphere d,u.1 j*W u-c*((u.1 i)^2*W u)≤ u.1 j*Real.cos (Z u)*W u :=by
    intro u
    have hu:=abs_le.mp (sphere_coord_abs_le j u)
    have hcos:1-Real.cos (Z u)≤(Z u)^2/2:=by
      linarith [(show 1-(Z u)^2/2≤ Real.cos (Z u) from Real.one_sub_sq_div_two_le_cos)]
    have hnon:0≤1-Real.cos (Z u):=by linarith [Real.cos_le_one (Z u)]
    have hh:u.1 j*(1-Real.cos (Z u))≤(Z u)^2/2:=
      (mul_le_mul_of_nonneg_right hu.2 hnon).trans (by simpa using hcos)
    have hZ2:(Z u)^2/2=c*(u.1 i)^2 :=by
      unfold Z c
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      ring
    rw [hZ2] at hh
    have h:=mul_le_mul_of_nonneg_right hh (hP u)
    linarith
  have hlow:(∫ u:UnitSphere d,u.1 j*W u-c*((u.1 i)^2*W u) ∂sphereProb d)≤
      sphereAngularB ω ρ i j:=integral_mono (h3.sub (h2.const_mul _)) h1 he
  rw [integral_sub h3 (h2.const_mul _),integral_const_mul,sphereAngular_weight_first hd hρ hρ1 j] at hlow
  have hT:=sphereAngular_transverse_bound hd hρ hρ1 j i hij
  have ht:=mul_le_mul_of_nonneg_left hT hc
  change A-(1+(ω^2*(d:ℝ))/((d:ℝ)-1))*G≤_
  change c*(∫ u:UnitSphere d,(u.1 i)^2*W u ∂sphereProb d)≤ c*(2*G/((d:ℝ)-1)) at ht
  have heq:c*(2*G/((d:ℝ)-1))=(ω^2*(d:ℝ))/((d:ℝ)-1)*G:=by
    unfold c
    ring
  rw [heq] at ht
  dsimp [A,G] at *
  linarith

lemma sphereAngularB_eq_potential {d:ℕ} (ω ρ:ℝ) (i j:Fin d):
    sphereAngularB ω ρ i j=
      spherePotentialOp ρ (fun u=>u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)) (sphereAxisUnit j) :=by
  simp only [sphereAngularB,spherePotentialOp,sphereAngularMeasureWeight,sphereAxisUnit_inner]

/-- The coefficient varies in radial parameter at the same actual
dimension-sensitive rate as the potential derivative. -/
lemma sphereAngularB_hasDeriv {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (ω:ℝ) (i j:Fin d):
    ∃ D:ℝ, HasDerivAt (fun r=>sphereAngularB ω r i j) D ρ ∧
      (1/(d:ℝ)≤1-ρ^2→|D|≤3*Real.sqrt (d:ℝ)/(1-ρ^2)) :=by
  let f:UnitSphere d→ℝ:=fun u=>u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)
  let v:=sphereAxisUnit j
  have hf:Continuous f:=(sphere_coord_cont j).mul (Real.continuous_cos.comp (continuous_const.mul (sphere_coord_cont i)))
  let D:=∫ u:UnitSphere d,f u*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d
  refine ⟨D,?_,?_⟩
  · have h:=spherePotentialIntegral_hasDeriv (by omega) hρ hρ1 hf v
    have he:(fun r=>sphereAngularB ω r i j)=(fun r=>∫ u:UnitSphere d,f u*spherePotentialScalar d r ⟪u.1,v.1⟫_ℝ ∂sphereProb d):=
      funext (fun r=>sphereAngularB_eq_potential ω r i j)
    rw [he]
    exact h
  · intro hgap
    calc
      |D|≤∫ u:UnitSphere d,|f u*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ| ∂sphereProb d:=by
        unfold D
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ:=sphereProb d) (fun u=>f u*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ)
      _≤∫ u:UnitSphere d,|spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ| ∂sphereProb d:=by
        have hc:Continuous (fun u:UnitSphere d=>spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ):=
          (continuous_const.mul ((continuous_subtype_val.inner continuous_const).sub continuous_const)).mul
            (sphereZonalPower_cont hρ.le hρ1 _ v)
        apply integral_mono (sphereProb_integrable_cont (by omega) (hf.mul hc).abs)
          (sphereProb_integrable_cont (by omega) hc.abs)
        intro u
        change |f u*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ|≤_
        rw [abs_mul]
        have hab:|f u|≤1:=by
          unfold f
          rw [abs_mul]
          exact mul_le_one₀ (sphere_coord_abs_le j u) (abs_nonneg _) (Real.abs_cos_le_one _)
        exact (mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans_eq (one_mul _)
      _≤_:=spherePotentialRadial_L1 hd hρ hρ1 hgap v

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereAngularDerivative -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Metric
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

def sphereAngularDz {d:ℕ} (ω ρ:ℝ) (i j:Fin d) (z:ℝ):ℝ :=
  ∫ u:UnitSphere d,(-ω)*Real.sin (ω*(z*u.1 j+Real.sqrt ((d:ℝ)-z^2)*u.1 i))*
    (u.1 j-z/Real.sqrt ((d:ℝ)-z^2)*u.1 i)*sphereAngularMeasureWeight ρ j u ∂sphereProb d

lemma sphereAngularSqrt_hasDeriv {D z:ℝ} (hz:0< D-z^2):
    HasDerivAt (fun x=>Real.sqrt (D-x^2)) (-z/Real.sqrt (D-z^2)) z :=by
  have h:=((hasDerivAt_const z D).fun_sub (hasDerivAt_pow 2 z)).sqrt hz.ne'
  convert! h using 1
  simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,zero_sub]
  field_simp [Real.sqrt_ne_zero'.mpr hz] <;> ring

lemma sphereAngular_integrand_hasDeriv {d:ℕ} {z:ℝ} (hz:0<(d:ℝ)-z^2)
    (ω ρ:ℝ) (i j:Fin d) (u:UnitSphere d):
    HasDerivAt (fun x=>Real.cos (ω*(x*u.1 j+Real.sqrt ((d:ℝ)-x^2)*u.1 i))*
      sphereAngularMeasureWeight ρ j u)
      ((-ω)*Real.sin (ω*(z*u.1 j+Real.sqrt ((d:ℝ)-z^2)*u.1 i))*
      (u.1 j-z/Real.sqrt ((d:ℝ)-z^2)*u.1 i)*sphereAngularMeasureWeight ρ j u) z :=by
  have h:=(((((hasDerivAt_id z).mul_const (u.1 j)).add
    ((sphereAngularSqrt_hasDeriv hz).mul_const (u.1 i))).const_mul ω).cos).mul_const
      (sphereAngularMeasureWeight ρ j u)
  convert! h using 1
  simp
  ring_nf
  simp

theorem sphereAngularFunction_hasDeriv {d:ℕ} (hd:0< d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    {z:ℝ} (hz:|z|< Real.sqrt (d:ℝ)) (ω:ℝ) (i j:Fin d):
    HasDerivAt (sphereAngularFunction d ω i j ρ) (sphereAngularDz ω ρ i j z) z :=by
  let S:=Real.sqrt (d:ℝ)
  let a:ℝ:=(z-S)/2
  let b:ℝ:=(z+S)/2
  have hz0:=abs_lt.mp hz
  have ha:a< z:=by unfold a S;linarith
  have hb:z< b:=by unfold b S;linarith
  have hpos:∀ r∈Icc a b,0<(d:ℝ)-r^2:=by
    intro r hr
    have h1:-S< r:=by have:=hr.1;unfold a S at *;linarith
    have h2:r< S:=by have:=hr.2;unfold b S at *;linarith
    have hS0:0≤ S:=Real.sqrt_nonneg _
    have hsq:= (sq_lt_sq₀ (abs_nonneg r) hS0).mpr (abs_lt.mpr ⟨h1,h2⟩)
    rw [sq_abs,Real.sq_sqrt (by positivity)] at hsq
    linarith
  let K:Set (ℝ×UnitSphere d):=Icc a b ×ˢ univ
  let g (p:ℝ×UnitSphere d):ℝ:=ω*(p.1*p.2.1 j+Real.sqrt ((d:ℝ)-p.1^2)*p.2.1 i)
  have hG:Continuous g:=by
    unfold g
    exact continuous_const.mul ((continuous_fst.mul ((sphere_coord_cont j).comp continuous_snd)).add
      (((continuous_const.sub (continuous_fst.pow 2)).sqrt).mul ((sphere_coord_cont i).comp continuous_snd)))
  have hw:Continuous (sphereAngularMeasureWeight ρ j):=sphereAngularMeasureWeight_cont hρ hρ1 j
  let F (r:ℝ) (u:UnitSphere d):ℝ:=Real.cos (g (r,u))*sphereAngularMeasureWeight ρ j u
  let H (r:ℝ) (u:UnitSphere d):ℝ:=(-ω)*Real.sin (g (r,u))*
    (u.1 j-r/Real.sqrt ((d:ℝ)-r^2)*u.1 i)*sphereAngularMeasureWeight ρ j u
  have hF:ContinuousOn (Function.uncurry F) K:=
    ((Real.continuous_cos.comp hG).mul (hw.comp continuous_snd)).continuousOn
  have hH:ContinuousOn (Function.uncurry H) K :=by
    have hi:Continuous (fun p:ℝ×UnitSphere d=>p.2.1 i):=(sphere_coord_cont i).comp continuous_snd
    have hj:Continuous (fun p:ℝ×UnitSphere d=>p.2.1 j):=(sphere_coord_cont j).comp continuous_snd
    have hs:Continuous (fun p:ℝ×UnitSphere d=>Real.sqrt ((d:ℝ)-p.1^2)):=(continuous_const.sub (continuous_fst.pow 2)).sqrt
    have hdiv:(ContinuousOn (fun p:ℝ×UnitSphere d=>p.1/Real.sqrt ((d:ℝ)-p.1^2)) K):=
      continuous_fst.continuousOn.div hs.continuousOn (fun p hp=>Real.sqrt_ne_zero'.mpr (hpos p.1 hp.1))
    exact ((continuous_const.mul (Real.continuous_sin.comp hG)).continuousOn.mul (hj.continuousOn.sub (hdiv.mul hi.continuousOn))).mul
      (hw.comp continuous_snd).continuousOn
  exact sphereParam_hasDeriv hd ha hb hF hH (fun r hr u=>sphereAngular_integrand_hasDeriv (hpos r hr) ω ρ i j u)

/-- Reflection of the true transverse coordinate annihilates the odd sine
part, yielding the coefficient that will remain after freezing the phase. -/
lemma sphereAngular_sin_reflect {d:ℕ} {ρ:ℝ} (hρ0:0≤ρ) (hρ1:ρ<1) (ω z:ℝ) (i j:Fin d) (hij:i≠j):
    (∫ u:UnitSphere d,u.1 j*Real.sin (ω*(z+Real.sqrt (d:ℝ)*u.1 i))*
      sphereAngularMeasureWeight ρ j u ∂sphereProb d)=
      sphereAngularB ω ρ i j*Real.sin (ω*z) :=by
  let W:=sphereAngularMeasureWeight ρ j
  let F (u:UnitSphere d):ℝ:=u.1 j*Real.sin (ω*(z+Real.sqrt (d:ℝ)*u.1 i))*W u
  have h:=(sphereProb_invariant (reflectCoordinate i)).integral_comp
    (sphereIsometry (reflectCoordinate i)).measurableEmbedding F
  have he:(fun u:UnitSphere d=>F (sphereIsometry (reflectCoordinate i) u))=
      fun u=>u.1 j*Real.sin (ω*(z-Real.sqrt (d:ℝ)*u.1 i))*W u :=by
    funext u
    change (reflectCoordinate i u.1) j*Real.sin (ω*(z+Real.sqrt (d:ℝ)*(reflectCoordinate i u.1) i))*
      spherePotentialScalar d ρ ((reflectCoordinate i u.1) j)=_
    rw [reflectCoordinate_apply,reflectCoordinate_apply,if_neg (Ne.symm hij),if_pos rfl,mul_neg,←sub_eq_add_neg]
    rfl
  rw [he] at h
  have he2:(fun u:UnitSphere d=>F u+
      u.1 j*Real.sin (ω*(z-Real.sqrt (d:ℝ)*u.1 i))*W u)=
      fun u=>2*(u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)*W u)*Real.sin (ω*z):=by
    funext u
    unfold F
    rw [mul_add,mul_sub,Real.sin_add,Real.sin_sub]
    ring
  have hW:=sphereAngularMeasureWeight_cont hρ0 hρ1 j
  have hd:0< d:=Fin.pos_iff_nonempty.mpr ⟨i⟩
  have hFc:Continuous F:=((sphere_coord_cont j).mul (Real.continuous_sin.comp
    (continuous_const.mul (continuous_const.add (continuous_const.mul (sphere_coord_cont i)))))).mul hW
  have hGc:Continuous (fun u:UnitSphere d=>u.1 j*Real.sin (ω*(z-Real.sqrt (d:ℝ)*u.1 i))*W u):=
    ((sphere_coord_cont j).mul (Real.continuous_sin.comp
      (continuous_const.mul (continuous_const.sub (continuous_const.mul (sphere_coord_cont i)))))).mul hW
  have hI:=integral_add (sphereProb_integrable_cont hd hFc) (sphereProb_integrable_cont hd hGc)
  rw [he2,integral_mul_const,integral_const_mul,h] at hI
  change 2*sphereAngularB ω ρ i j*Real.sin (ω*z)=_ at hI
  unfold F at hI
  linarith

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereAngularError -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

lemma sphere_sin_lipschitz (a b:ℝ):|Real.sin a-Real.sin b|≤|a-b|:=by
  rw [Real.sin_sub_sin]
  simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  calc
    _≤2*|(a-b)/2| *1:=mul_le_mul
      (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num))
      (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _=_:=by rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))];ring

/-- Fully actual pointwise error in the frozen angular-frequency response.
The gap and mass are true beta moments; reflection is a genuine orthogonal
symmetry, and no independent-coordinate approximation is assumed. -/
theorem sphereAngularDz_error {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    {z:ℝ} (hz:0<(d:ℝ)-z^2) (ω:ℝ) (i j:Fin d) (hij:i≠j):
    |sphereAngularDz ω ρ i j z+ω*sphereAngularB ω ρ i j*Real.sin (ω*z)| ≤
      |ω| *(|ω| *|z| *(sphereAngularA d ρ-sphereTau d 1 ρ)+
      (|ω| *|Real.sqrt ((d:ℝ)-z^2)-Real.sqrt (d:ℝ)|+|z| /Real.sqrt ((d:ℝ)-z^2))*sphereAngularA d ρ) :=by
  let W:=sphereAngularMeasureWeight ρ j
  let t (u:UnitSphere d):ℝ:=u.1 j
  let w (u:UnitSphere d):ℝ:=u.1 i
  let r:=Real.sqrt ((d:ℝ)-z^2)
  let R:=Real.sqrt (d:ℝ)
  let S (u:UnitSphere d):ℝ:=Real.sin (ω*(z*t u+r*w u))
  let S0 (u:UnitSphere d):ℝ:=Real.sin (ω*(z+R*w u))
  let E (u:UnitSphere d):ℝ:=(-ω)*(S u*(t u-z/r*w u)-S0 u*t u)*W u
  have hr:0< r:=Real.sqrt_pos.mpr hz
  have hw:=sphereAngularMeasureWeight_cont hρ.le hρ1 j
  have hW:∀ u,0≤ W u:=fun u=>(sphereAngularMeasureWeight_pos hρ.le hρ1 j u).le
  have ht:=sphere_coord_cont j
  have hwi:=sphere_coord_cont i
  have hS:Continuous S:=Real.continuous_sin.comp (continuous_const.mul
    ((continuous_const.mul ht).add (continuous_const.mul hwi)))
  have hS0:Continuous S0:=Real.continuous_sin.comp (continuous_const.mul
    (continuous_const.add (continuous_const.mul hwi)))
  have hD:Continuous (fun u:UnitSphere d=>(-ω)*S u*(t u-z/r*w u)*W u):=
    ((continuous_const.mul hS).mul (ht.sub (continuous_const.mul hwi))).mul hw
  have hB:Continuous (fun u:UnitSphere d=>ω*(t u*S0 u*W u)):=
    continuous_const.mul ((ht.mul hS0).mul hw)
  have hE : Continuous E:=by unfold E;exact (continuous_const.mul
    ((hS.mul (ht.sub (continuous_const.mul hwi))).sub (hS0.mul ht))).mul hw
  have heq:
      sphereAngularDz ω ρ i j z+ω*sphereAngularB ω ρ i j*Real.sin (ω*z) =
        ∫ u,E u ∂sphereProb d :=by
    have hsin:=sphereAngular_sin_reflect hρ.le hρ1 ω z i j hij
    rw [mul_assoc ω,←hsin,←integral_const_mul]
    unfold sphereAngularDz
    have hsum:=integral_add (sphereProb_integrable_cont (by omega) hD) (sphereProb_integrable_cont (by omega) hB)
    calc
      _ = ∫ u:UnitSphere d,(-ω)*S u*(t u-z/r*w u)*W u+ω*(t u*S0 u*W u) ∂sphereProb d:=hsum.symm
      _=_:=integral_congr_ae (Eventually.of_forall (fun _=>by unfold E;ring))
  let c:=|ω| *|r-R|+|z| /r
  let G (u:UnitSphere d):ℝ:=|ω| *(|ω| *|z| *(1-t u)*W u+c*W u)
  have hc:0≤ c:=by unfold c;positivity
  have hG:Continuous G:=continuous_const.mul
    (((continuous_const.mul (continuous_const.sub ht)).mul hw).add (continuous_const.mul hw))
  have hpoint:∀ u:UnitSphere d,|E u|≤ G u :=by
    intro u
    have htab:|t u|≤1:=sphere_coord_abs_le j u
    have hwab:|w u|≤1:=sphere_coord_abs_le i u
    have ht1:0≤1-t u:=sub_nonneg.mpr (abs_le.mp htab).2
    have hphase:|S u-S0 u|≤|ω| *(|z| *(1-t u)+|r-R|) :=by
      unfold S S0
      calc
        _≤|ω*(z*t u+r*w u)-ω*(z+R*w u)|:=sphere_sin_lipschitz _ _
        _=|ω*(z*(t u-1)+(r-R)*w u)|:=by congr 1;ring
        _≤|ω| *(|z*(t u-1)|+|(r-R)*w u|):=by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _≤_:=by
          rw [abs_mul,abs_mul,abs_of_nonpos (by linarith: t u-1≤0)]
          gcongr
          · linarith
          · exact (mul_le_mul_of_nonneg_left hwab (abs_nonneg _)).trans_eq (mul_one _)
    have hsin:|S u|≤1:=Real.abs_sin_le_one _
    have hinner:|S u*(t u-z/r*w u)-S0 u*t u|≤|ω| *(|z| *(1-t u)+|r-R|)+|z| /r :=by
      rw [show S u*(t u-z/r*w u)-S0 u*t u=(S u-S0 u)*t u-S u*(z/r*w u) by ring]
      calc
        _≤|(S u-S0 u)*t u|+|S u*(z/r*w u)|:=abs_sub _ _
        _≤_:=by
          rw [abs_mul,abs_mul,abs_mul,abs_div,abs_of_pos hr]
          have hA:|S u-S0 u| *|t u|≤|ω| *(|z| *(1-t u)+|r-R|):=
            (mul_le_mul_of_nonneg_left htab (abs_nonneg _)).trans (by simpa using hphase)
          have hB:|S u| *(|z| /r*|w u|)≤|z| /r:=by
            have hh:|z| /r*|w u|≤|z| /r:=by
              exact (mul_le_mul_of_nonneg_left hwab (by positivity)).trans_eq (mul_one _)
            exact (mul_le_mul_of_nonneg_right hsin (by positivity)).trans (by simpa using hh)
          linarith
    unfold E G c
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (hW u)]
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner (abs_nonneg ω)) (hW u)
    convert! hh using 1 <;> ring
  rw [heq]
  calc
    _ ≤ ∫ u,|E u| ∂sphereProb d:=by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=sphereProb d) E
    _ ≤ ∫ u,G u ∂sphereProb d:=integral_mono (sphereProb_integrable_cont (by omega) hE.abs)
      (sphereProb_integrable_cont (by omega) hG) hpoint
    _ = _ :=by
      unfold G c
      rw [integral_const_mul,integral_add
        (sphereProb_integrable_cont (by omega) ((continuous_const.fun_mul (continuous_const.fun_sub ht)).fun_mul hw))
        (sphereProb_integrable_cont (by omega) (continuous_const.fun_mul hw))]
      simp_rw [mul_assoc (|ω| *|z|),integral_const_mul]
      change |ω| *(|ω| *|z| *(∫ u,(1-u.1 j)*sphereAngularMeasureWeight ρ j u ∂sphereProb d)+
        (|ω| *|r-R|+|z| /r)*(∫ u,sphereAngularMeasureWeight ρ j u ∂sphereProb d))=_
      rw [sphereAngular_weight_gap hd hρ hρ1,sphereAngular_weight_mass hd hρ hρ1]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSpherePotentialCurve -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereBallDerivative {d:ℕ} (f:UnitSphere d→ℝ) (x q:Space d):ℝ:=
  ∫ u:UnitSphere d,f u*(((d:ℝ)-1)*(‖u.1-x‖^2)^(-((d:ℝ)+1)/2)*
    ⟪q,u.1-x⟫_ℝ) ∂sphereProb d

lemma sphereBallDerivative_pole {d:ℕ} (ρ:ℝ) (v:UnitSphere d) (q:Space d) (f:UnitSphere d→ℝ):
    sphereBallDerivative f (ρ • v.1) q =
      ∫ u:UnitSphere d,f u*⟪q,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d :=by
  unfold sphereBallDerivative sphereDerivativeKernel
  simp_rw [sphere_D_eq_norm,real_inner_smul_right]

lemma sphereBallPotential_curve_point {d:ℕ} (u:UnitSphere d) {X:ℝ→Space d} {q:Space d}
    {r:ℝ} (hX:HasDerivAt X q r) (hr:‖X r‖<1):
    HasDerivAt (fun t:ℝ=>(‖u.1-X t‖^2)^(-((d:ℝ)-1)/2))
      (((d:ℝ)-1)*(‖u.1-X r‖^2)^(-((d:ℝ)+1)/2)*⟪q,u.1-X r⟫_ℝ) r :=by
  have hn:0<‖u.1-X r‖:=by
    have h:=norm_sub_norm_le u.1 (X r)
    rw [sphere_unit_norm u] at h
    linarith
  have h1:HasDerivAt (fun t:ℝ=>u.1-X t) (-q) r:=by
    simpa using (hasDerivAt_const r u.1).fun_sub hX
  have H:=h1.norm_sq.rpow_const (p:=-((d:ℝ)-1)/2) (Or.inl (pow_ne_zero 2 hn.ne'))
  convert! H using 1
  rw [show -((d:ℝ)-1)/2-1= -((d:ℝ)+1)/2 by ring,inner_neg_right,real_inner_comm q]
  ring

/-- Actual differentiation along any smooth curve inside an open ball. The
derivative is the true spatial kernel, with compact local domination. -/
theorem sphereBallPotential_curve_hasDeriv {d:ℕ} (hd:0< d) {f:UnitSphere d→ℝ} (hf:Continuous f)
    {a b z:ℝ} (ha:a< z) (hb:z< b) {X V:ℝ→Space d}
    (hX:ContinuousOn X (Icc a b)) (hV:ContinuousOn V (Icc a b))
    (hN:∀ t∈Icc a b,‖X t‖<1) (hD:∀ t∈Icc a b,HasDerivAt X (V t) t):
    HasDerivAt (fun t:ℝ=>sphereBallPotential f (X t)) (sphereBallDerivative f (X z) (V z)) z :=by
  let K:Set (ℝ×UnitSphere d):=Icc a b ×ˢ univ
  let F (t:ℝ) (u:UnitSphere d):ℝ:=f u*(‖u.1-X t‖^2)^(-((d:ℝ)-1)/2)
  let G (t:ℝ) (u:UnitSphere d):ℝ:=f u*(((d:ℝ)-1)*(‖u.1-X t‖^2)^(-((d:ℝ)+1)/2)*⟪V t,u.1-X t⟫_ℝ)
  have hXc:ContinuousOn (fun p:ℝ×UnitSphere d=>X p.1) K:=
    hX.comp continuous_fst.continuousOn (fun p hp=>hp.1)
  have hVc:ContinuousOn (fun p:ℝ×UnitSphere d=>V p.1) K:=
    hV.comp continuous_fst.continuousOn (fun p hp=>hp.1)
  have hDiff:ContinuousOn (fun p:ℝ×UnitSphere d=>p.2.1-X p.1) K :=
    (continuous_subtype_val.comp continuous_snd).continuousOn.sub hXc
  have hSq:ContinuousOn (fun p:ℝ×UnitSphere d=>‖p.2.1-X p.1‖^2) K:=hDiff.norm.pow 2
  have hPos:∀ p∈K,0<‖p.2.1-X p.1‖^2:=by
    intro p hp
    have h:=norm_sub_norm_le p.2.1 (X p.1)
    rw [sphere_unit_norm p.2] at h
    have hh:=hN p.1 hp.1
    exact sq_pos_of_pos (by linarith)
  have hFc:ContinuousOn (Function.uncurry F) K:=
    (hf.comp continuous_snd).continuousOn.mul (hSq.rpow_const (fun p hp=>Or.inl (hPos p hp).ne'))
  have hGc:ContinuousOn (Function.uncurry G) K:=
    (hf.comp continuous_snd).continuousOn.mul ((continuous_const.continuousOn.mul
      (hSq.rpow_const (fun p hp=>Or.inl (hPos p hp).ne'))).mul (hVc.inner hDiff))
  have hdG:∀ t∈Icc a b,∀ u:UnitSphere d,HasDerivAt (fun r=>F r u) (G t u) t:=
    fun t ht u=>(sphereBallPotential_curve_point u (hD t ht) (hN t ht)).const_mul (f u)
  exact sphereParam_hasDeriv hd ha hb hFc hGc hdG

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereLatitude -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

def sphereLatitude {d:ℕ} (i:Fin d) (w:Space d) (t:ℝ):Space d :=
  t • sphereAxis i+Real.sqrt (1-t^2) • w
def sphereLatitudeDr {d:ℕ} (i:Fin d) (w:Space d) (t:ℝ):Space d :=
  sphereAxis i-(t/Real.sqrt (1-t^2)) • w

lemma sphereLatitude_norm {d:ℕ} (i:Fin d) {w:Space d} (hw:‖w‖=1) (hwi:⟪w,sphereAxis i⟫_ℝ=0)
    {t:ℝ} (ht:|t|<1):‖sphereLatitude i w t‖=1 :=by
  have ht2:0<1-t^2:=by nlinarith [abs_lt.mp ht]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  unfold sphereLatitude
  rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,sphereAxis_norm,hw,
    mul_one,mul_one,sq_abs,sq_abs,Real.sq_sqrt ht2.le,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm w (sphereAxis i),hwi,one_pow]
  ring
lemma sphereLatitude_coord {d:ℕ} (i:Fin d) {w:Space d} (hwi:⟪w,sphereAxis i⟫_ℝ=0)
    (t:ℝ):(sphereLatitude i w t) i=t :=by
  have hw0:w i=0:=by simpa only [sphereAxis_inner] using hwi
  unfold sphereLatitude
  change t*sphereAxis i i+Real.sqrt (1-t^2)*w i=t
  rw [sphereAxis_apply,if_pos rfl,hw0,mul_one,mul_zero,add_zero]
lemma sphereLatitude_hasDeriv {d:ℕ} (i:Fin d) (w:Space d) {t:ℝ} (ht:|t|<1):
    HasDerivAt (sphereLatitude i w) (sphereLatitudeDr i w t) t :=by
  have h:=((hasDerivAt_id t).smul_const (sphereAxis i)).add
    ((sphereAngularSqrt_hasDeriv (D:=1) (by nlinarith [abs_lt.mp ht])).smul_const w)
  unfold sphereLatitude sphereLatitudeDr
  convert! h using 1
  simp [neg_div,neg_smul,sub_eq_add_neg]

lemma sphereLatitude_cont {d:ℕ} (i:Fin d) (w:Space d):Continuous (sphereLatitude i w) :=
  (continuous_id.smul continuous_const).add (((continuous_const.sub (continuous_id.pow 2)).sqrt).smul continuous_const)
lemma sphereLatitudeDr_contOn {d:ℕ} (i:Fin d) (w:Space d) :
    ContinuousOn (sphereLatitudeDr i w) (Ioo (-1:ℝ) 1) :=by
  unfold sphereLatitudeDr
  exact continuous_const.continuousOn.sub
    ((continuous_id.continuousOn.div ((continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn)
      (fun t ht=>Real.sqrt_ne_zero'.mpr (by change 0<1-t^2; nlinarith [ht.1,ht.2]))).smul continuous_const.continuousOn)

lemma sphereLatitude_witness {d:ℕ} (v:UnitSphere d) (i:Fin d) (hv:|v.1 i|<1):
    ∃ w:Space d,‖w‖=1 ∧ ⟪w,sphereAxis i⟫_ℝ=0 ∧
      sphereLatitude i w (v.1 i)=v.1 ∧
      sphereLatitudeDr i w (v.1 i)=(1-(v.1 i)^2)⁻¹ • (sphereAxis i-v.1 i • v.1) :=by
  let t:=v.1 i
  let a:=Real.sqrt (1-t^2)
  have ha0:0<1-t^2:=by nlinarith [abs_lt.mp hv]
  have ha:0< a:=Real.sqrt_pos.mpr ha0
  have ha2:a^2=1-t^2:=Real.sq_sqrt ha0.le
  let w:Space d:=a⁻¹ • (v.1-t • sphereAxis i)
  have hin:⟪v.1,sphereAxis i⟫_ℝ=t:=sphereAxis_inner _ _
  have hnorm:‖v.1-t • sphereAxis i‖=a:=by
    apply (sq_eq_sq₀ (norm_nonneg _) ha.le).mp
    rw [norm_sub_sq_real,sphere_unit_norm,norm_smul,Real.norm_eq_abs,sphereAxis_norm,mul_one,sq_abs,
      real_inner_smul_right,hin,ha2]
    ring
  have hw:‖w‖=1:=by unfold w;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),hnorm,inv_mul_cancel₀ ha.ne']
  have hwi:⟪w,sphereAxis i⟫_ℝ=0:=by
    unfold w
    rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,hin,real_inner_self_eq_norm_sq,sphereAxis_norm,one_pow]
    ring
  refine ⟨w,hw,hwi,?_,?_⟩
  · change t • sphereAxis i+a • w=v.1
    unfold w
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    abel
  · change sphereAxis i-(t/a) • w=(1-t^2)⁻¹ • (sphereAxis i-t • v.1)
    unfold w
    rw [smul_smul,←ha2]
    apply PiLp.ext
    intro k
    change sphereAxis i k-(t/a*a⁻¹)*(v.1 k-t*sphereAxis i k)=(a^2)⁻¹*(sphereAxis i k-t*v.1 k)
    field_simp [ha.ne']
    nlinarith [congrArg (fun q:ℝ=>q*sphereAxis i k) ha2]
    
/-- Exact genuine coordinate derivative decomposed into radial and angular
pieces. This is the physical bridge used for the exterior shell response. -/
theorem sphereAngular_chain {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (ω:ℝ) {i j:Fin d} (hij:i≠j) (v:UnitSphere d) (hv:|v.1 i|<1):
    (∫ u:UnitSphere d,Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)*
      ⟪sphereAxis i,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d)=
      v.1 i*(∫ u:UnitSphere d,Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)*
        spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)+
      (Real.sqrt (d:ℝ)/ρ)*(1-(v.1 i)^2)*sphereAngularDz ω ρ i j (Real.sqrt (d:ℝ)*v.1 i) :=by
  let t:=v.1 i
  let S:=Real.sqrt (d:ℝ)
  let f (u:UnitSphere d):ℝ:=Real.cos (ω*S*u.1 i)
  let Z:=S*t
  have hf:Continuous f:=Real.continuous_cos.comp (continuous_const.mul (sphere_coord_cont i))
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0< d by omega)
  have hS:0< S:=Real.sqrt_pos.mpr hdR
  have hZ:|Z|< S:=by unfold Z;rw [abs_mul,abs_of_pos hS];simpa using mul_lt_mul_of_pos_left hv hS
  have ht:0<1-t^2:=by nlinarith [abs_lt.mp hv]
  obtain ⟨w,hw,hwi,hLat,hDr⟩:=sphereLatitude_witness v i hv
  let a:ℝ:=(t-1)/2
  let b:ℝ:=(t+1)/2
  have hax:a< t:=by unfold a;linarith [(abs_lt.mp hv).1]
  have hbx:t< b:=by unfold b;linarith [(abs_lt.mp hv).2]
  have hsub:Icc a b⊆Ioo (-1:ℝ) 1:=by
    intro r hr
    have ht1:=abs_lt.mp hv
    exact ⟨by unfold a at hr;linarith [hr.1],by unfold b at hr;linarith [hr.2]⟩
  let X (r:ℝ):Space d:=ρ • sphereLatitude i w r
  let V (r:ℝ):Space d:=ρ • sphereLatitudeDr i w r
  have hX:ContinuousOn X (Icc a b):=((sphereLatitude_cont i w).const_smul ρ).continuousOn
  have hV:ContinuousOn V (Icc a b):=((sphereLatitudeDr_contOn i w).mono hsub).const_smul ρ
  have hN:∀ r∈Icc a b,‖X r‖<1:=by
    intro r hr
    unfold X
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphereLatitude_norm i hw hwi (abs_lt.mpr (hsub hr)),mul_one]
    exact hρ1
  have hD:∀ r∈Icc a b,HasDerivAt X (V r) r:=fun r hr=>
    (sphereLatitude_hasDeriv i w (abs_lt.mpr (hsub hr))).const_smul ρ
  have hL:=sphereBallPotential_curve_hasDeriv (by omega) hf hax hbx hX hV hN hD
  have he:(fun r=>sphereBallPotential f (X r))=ᶠ[𝓝 t]
      (fun r=>sphereAngularFunction d ω i j ρ (S*r)) :=by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hv).1 (abs_lt.mp hv).2] with r hr
    let u:UnitSphere d:=⟨sphereLatitude i w r,by simp [UnitSphere,sphereLatitude_norm i hw hwi (abs_lt.mpr hr)]⟩
    have hu:|u.1 i|<1:=by change |sphereLatitude i w r i|<1;rw [sphereLatitude_coord i hwi];exact abs_lt.mpr hr
    rw [show sphereBallPotential f (X r)=spherePotentialOp ρ f u from sphereBallPotential_pole ρ f u]
    have h:=sphereAngularFunction_eq hij u hu ω ρ
    change spherePotentialOp ρ f u=sphereAngularFunction d ω i j ρ (S*u.1 i) at h
    rw [h]
    congr 2
    exact sphereLatitude_coord i hwi r
  have hR:= (sphereAngularFunction_hasDeriv (by omega) hρ.le hρ1 hZ ω i j).comp t
    ((hasDerivAt_id t).const_mul S)
  have hR':HasDerivAt (fun r=>sphereAngularFunction d ω i j ρ (S*r))
    (sphereAngularDz ω ρ i j Z*S) t:=by
    convert hR using 1 <;> simp [Function.comp_def,Z] <;> try ring
    funext r
    rfl
  have hEq:=hL.unique (hR'.congr_of_eventuallyEq he)
  have hXt:X t=ρ • v.1:=by unfold X t;rw [hLat]
  have hVt:V t=(ρ*(1-t^2)⁻¹) • (sphereAxis i-t • v.1):=by unfold V t;rw [hDr,smul_smul]
  rw [hXt,hVt,sphereBallDerivative_pole] at hEq
  have hInt : (∫ u:UnitSphere d,f u*⟪sphereAxis i-t • v.1,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d)=
      (S/ρ)*(1-t^2)*sphereAngularDz ω ρ i j Z :=by
    have heq:(ρ*(1-t^2)⁻¹)*(∫ u:UnitSphere d,f u*⟪sphereAxis i-t • v.1,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d)=
        sphereAngularDz ω ρ i j Z*S :=by
      rw [←hEq]
      simp_rw [←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun _=>by dsimp only;rw [real_inner_smul_left];ring)
    apply mul_left_cancel₀ (mul_ne_zero hρ.ne' (inv_ne_zero ht.ne'))
    rw [heq]
    field_simp [hρ.ne',ht.ne'] <;> ring
  have hrad:∀ u:UnitSphere d,⟪v.1,sphereDerivativeKernel ρ u v⟫_ℝ =
      spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ :=by
    intro u
    unfold sphereDerivativeKernel spherePotentialDr
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_comm u.1 v.1,
      real_inner_self_eq_norm_sq,sphere_unit_norm,one_pow,mul_one]
    ring
  have hK:Continuous (fun u:UnitSphere d=>sphereDerivativeKernel ρ u v):=
    ((continuous_const.mul (sphereZonalPower_cont hρ.le hρ1 _ v)).smul
      (continuous_subtype_val.sub continuous_const))
  have hA:Integrable (fun u=>f u*⟪sphereAxis i,sphereDerivativeKernel ρ u v⟫_ℝ) (sphereProb d):=
    sphereProb_integrable_cont (by omega) (hf.mul (continuous_const.inner hK))
  have hB:Integrable (fun u=>f u*⟪v.1,sphereDerivativeKernel ρ u v⟫_ℝ) (sphereProb d):=
    sphereProb_integrable_cont (by omega) (hf.mul (continuous_const.inner hK))
  have hsplit:(∫ u:UnitSphere d,f u*⟪sphereAxis i-t • v.1,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d)=
      (∫ u:UnitSphere d,f u*⟪sphereAxis i,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d)-
      t*(∫ u:UnitSphere d,f u*⟪v.1,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d) :=by
    rw [←integral_const_mul,←integral_sub hA (hB.const_mul _)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    dsimp only
    rw [inner_sub_left,real_inner_smul_left]
    ring
  rw [hsplit] at hInt
  simp_rw [hrad] at hInt
  change (∫ u:UnitSphere d,f u*⟪sphereAxis i,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d)=
    t*(∫ u:UnitSphere d,f u*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)+(S/ρ)*(1-t^2)*sphereAngularDz ω ρ i j Z
  linarith

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereShellBounds -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

lemma sphereAngular_shell_mass {d:ℕ} (hd:3≤ d) {ρ ω:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hω:1≤ω)
    (hlo:1/(2000*ω^2)≤1-ρ) (hhi:1-ρ≤3/(1000*ω^2)) (hdh:1/(d:ℝ)≤1-ρ):
    4*ω≤ sphereAngularA d ρ ∧ sphereAngularA d ρ≤50*ω ∧
      sphereAngularA d ρ-sphereTau d 1 ρ≤(3/10:ℝ)/ω :=by
  let h:=1-ρ
  let A:=sphereAngularA d ρ
  have hh:0< h:=sub_pos.mpr hρ1
  have hω0:0<ω:=by linarith
  have hω2:0<ω^2:=sq_pos_of_pos hω0
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0< d by omega)
  have hU:=sphereAngularA_upper (show 2≤ d by omega) hρ.le hρ1
  have hL:=sphereAngularA_lower (show 2≤ d by omega) hρ.le hρ1
  have hGap:=sphereAngular_gap_bound (show 2≤ d by omega) hρ.le hρ1
  have hS:0<1-ρ^2+2/(d:ℝ):=by
    have hρsq:ρ^2<1:=by nlinarith
    linarith [show 0<2/(d:ℝ) by positivity]
  have hSle:1-ρ^2+2/(d:ℝ)≤4*h:=by
    have hρsq:0≤(1-ρ)^2:=sq_nonneg _
    have htwo:2/(d:ℝ)≤2*h:=by
      rw [←mul_one_div]
      exact mul_le_mul_of_nonneg_left hdh (by norm_num)
    have hquad:1-ρ^2≤2*h:=by unfold h;nlinarith
    linarith
  have hM:Real.sqrt (1-ρ^2+2/(d:ℝ))≤1/(8*ω) :=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _≤4*h:=hSle
      _≤4*(3/(1000*ω^2)):=mul_le_mul_of_nonneg_left hhi (by norm_num)
      _≤(1/(8*ω))^2:=by
        rw [←mul_div_assoc,div_pow,mul_pow]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        norm_num
        nlinarith [sq_nonneg ω]
  have hlow:4*ω≤ A:=by
    change 4*ω≤ sphereAngularA d ρ
    apply le_trans _ hL
    rw [Real.rpow_neg hS.le,←Real.sqrt_eq_rpow]
    have hp:=Real.sqrt_pos.mpr hS
    apply (le_mul_inv_iff₀ hp).mpr
    calc
      _≤4*ω*(1/(8*ω)):=mul_le_mul_of_nonneg_left hM (by positivity)
      _=1/2:=by field_simp [hω0.ne'] <;> ring
  have hr:1/(50*ω)≤ Real.sqrt h:=by
    apply (Real.le_sqrt (by positivity) hh.le).mpr
    calc
      _≤1/(2000*ω^2):=by
        rw [div_pow,mul_pow]
        gcongr <;> norm_num
      _≤_:=hlo
  have hupper: h^(-(1/2:ℝ))≤50*ω:=by
    rw [Real.rpow_neg hh.le,←Real.sqrt_eq_rpow]
    apply (inv_le_comm₀ (Real.sqrt_pos.mpr hh) (by positivity)).mpr
    simpa [one_div] using hr
  have hUp:A≤50*ω:=hU.trans hupper
  have hgap:A-sphereTau d 1 ρ≤(3/10:ℝ)/ω:=by
    calc
      _≤ h^(-(1/2:ℝ))*(h+1/(d:ℝ)):=hGap
      _≤50*ω*(2*h):=mul_le_mul hupper (by linarith [hdh]) (by positivity) (by positivity)
      _≤50*ω*(2*(3/(1000*ω^2))):=by gcongr
      _=(3/10:ℝ)/ω:=by field_simp [hω0.ne'] <;> ring
  exact ⟨hlow,hUp,hgap⟩

lemma sphereAngular_shell_B {d:ℕ} (hd:3≤ d) {ρ ω:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hω:1≤ω)
    (hlo:1/(2000*ω^2)≤1-ρ) (hhi:1-ρ≤3/(1000*ω^2)) (hdh:1/(d:ℝ)≤1-ρ)
    (i j:Fin d) (hij:i≠j):
    3*ω≤ sphereAngularB ω ρ i j ∧ sphereAngularB ω ρ i j≤50*ω :=by
  obtain ⟨hA0,hA1,hGap⟩:=sphereAngular_shell_mass hd hρ hρ1 hω hlo hhi hdh
  have hB0:=sphereAngularB_lower hd hρ hρ1 ω i j hij
  have hB1:=sphereAngularB_le hd hρ hρ1 ω i j
  have hω0:0<ω:=by linarith
  have hdR:(3:ℝ)≤ d:=by exact_mod_cast hd
  have hcoef:0≤1+ω^2*(d:ℝ)/((d:ℝ)-1):=by
    have hdR1:0<(d:ℝ)-1:=by linarith
    positivity
  have hfr: (d:ℝ)/((d:ℝ)-1)≤2:=by rw [div_le_iff₀ (by linarith)];linarith
  have hGB:(1+ω^2*(d:ℝ)/((d:ℝ)-1))*(sphereAngularA d ρ-sphereTau d 1 ρ)≤ω :=by
    calc
      _≤(1+ω^2*(d:ℝ)/((d:ℝ)-1))*((3/10:ℝ)/ω):=mul_le_mul_of_nonneg_left hGap hcoef
      _≤(3*ω^2)*((3/10:ℝ)/ω):=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [mul_div_assoc]
        nlinarith [mul_le_mul_of_nonneg_left hfr (sq_nonneg ω)]
      _=(9/10:ℝ)*ω:=by field_simp [hω0.ne'] <;> ring
      _≤_:=by linarith
  exact ⟨by linarith,hB1.trans hA1⟩

lemma sphereAngular_shell_Dz {d:ℕ} (hd:32≤ d) {ρ ω z:ℝ}
    (hρ:0<ρ) (hρ1:ρ<1) (hω:1≤ω) (hz:|z|≤4)
    (hlo:1/(2000*ω^2)≤1-ρ) (hhi:1-ρ≤3/(1000*ω^2)) (hdh:1/(d:ℝ)≤1-ρ)
    (i j:Fin d) (hij:i≠j):
    |sphereAngularDz ω ρ i j z+ω*sphereAngularB ω ρ i j*Real.sin (ω*z)| ≤
      2*ω+1200*ω^3/Real.sqrt (d:ℝ) :=by
  obtain ⟨hA0,hA1,hGap⟩:=sphereAngular_shell_mass (by omega) hρ hρ1 hω hlo hhi hdh
  have hdR:(32:ℝ)≤ d:=by exact_mod_cast hd
  have hz2:z^2≤16:=by nlinarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have hz0:0<(d:ℝ)-z^2:=by linarith
  let R:=Real.sqrt (d:ℝ)
  let r:=Real.sqrt ((d:ℝ)-z^2)
  have hR:0< R:=Real.sqrt_pos.mpr (by linarith)
  have hr:0< r:=Real.sqrt_pos.mpr hz0
  have hRs:R^2=(d:ℝ):=Real.sq_sqrt (by linarith)
  have hrs:r^2=(d:ℝ)-z^2:=Real.sq_sqrt hz0.le
  have hrle:r≤ R:=Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])
  have hrlo:R/2≤ r:=by
    apply (sq_le_sq₀ (by positivity) hr.le).mp
    nlinarith
  have hdiff:|r-R|≤16/R :=by
    rw [abs_of_nonpos (sub_nonpos.mpr hrle)]
    apply (le_div_iff₀ hR).mpr
    have he:(R-r)*(R+r)=z^2:=by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hrle) hr.le]
  have hratio:|z| /r≤8/R :=by
    apply (div_le_div_iff₀ hr hR).mpr
    nlinarith [mul_le_mul_of_nonneg_right hz hR.le]
  have h:=sphereAngularDz_error (by omega) hρ hρ1 hz0 ω i j hij
  rw [abs_of_nonneg (by linarith:0≤ω)] at h
  have hω0:0<ω:=by linarith
  have hGap0:0≤ sphereAngularA d ρ-sphereTau d 1 ρ:=by
    rw [←sphereAngular_weight_gap (by omega) hρ hρ1 j]
    apply integral_nonneg
    intro u
    exact mul_nonneg (sub_nonneg.mpr (abs_le.mp (sphere_coord_abs_le j u)).2)
      (sphereAngularMeasureWeight_pos hρ.le hρ1 j u).le
  calc
    _≤_:=h
    _≤ω*(ω*4*((3/10:ℝ)/ω)+(ω*(16/R)+8/R)*(50*ω)):=by
      apply mul_le_mul_of_nonneg_left _ hω0.le
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hz hω0.le) hGap hGap0 (by positivity)
      · apply mul_le_mul _ _ (by linarith) (by positivity)
        · exact add_le_add (mul_le_mul_of_nonneg_left hdiff hω0.le) hratio
        · exact hA1
    _≤_:=by
      change ω*(ω*4*((3/10:ℝ)/ω)+(ω*(16/R)+8/R)*(50*ω))≤2*ω+1200*ω^3/R
      calc
        _=(6/5:ℝ)*ω+800*ω^3/R+400*ω^2/R:=by field_simp [hω0.ne',hR.ne'] <;> ring
        _≤2*ω+800*ω^3/R+400*ω^3/R:=by
          have hpow:ω^2≤ω^3:=by nlinarith [mul_nonneg (sub_nonneg.mpr hω) (sq_nonneg ω)]
          gcongr <;> linarith
        _=_:=by ring

lemma sphereAngular_shell_radial {d:ℕ} (hd:3≤ d) {ρ ω:ℝ}
    (hρ:0<ρ) (hρ1:ρ<1) (hω:1≤ω) (hlo:1/(2000*ω^2)≤1-ρ) (hdh:1/(d:ℝ)≤1-ρ)
    (v:UnitSphere d) (i:Fin d):
    |∫ u:UnitSphere d,Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)*
      spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d|≤6000*Real.sqrt (d:ℝ)*ω^2 :=by
  let R:=Real.sqrt (d:ℝ)
  have hS:0<1-ρ^2:=by nlinarith
  have hgap:1/(d:ℝ)≤1-ρ^2:=hdh.trans (by nlinarith)
  have hK:Continuous (fun u:UnitSphere d=>spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ):=
    (continuous_const.mul ((continuous_subtype_val.inner continuous_const).sub continuous_const)).mul
      (sphereZonalPower_cont hρ.le hρ1 _ v)
  have hf:Continuous (fun u:UnitSphere d=>Real.cos (ω*R*u.1 i)):=
    Real.continuous_cos.comp (continuous_const.mul (sphere_coord_cont i))
  have hω0:0<ω:=by linarith
  calc
    _≤∫ u:UnitSphere d,|Real.cos (ω*R*u.1 i)*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ| ∂sphereProb d:=by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=sphereProb d)
        (fun u:UnitSphere d=>Real.cos (ω*R*u.1 i)*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ)
    _≤∫ u:UnitSphere d,|spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ| ∂sphereProb d:=by
      apply integral_mono (sphereProb_integrable_cont (by omega) (hf.mul hK).abs)
        (sphereProb_integrable_cont (by omega) hK.abs)
      intro u
      change |Real.cos (ω*R*u.1 i)*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ|≤_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (one_mul _)
    _≤3*R/(1-ρ^2):=spherePotentialRadial_L1 hd hρ hρ1 hgap v
    _≤6000*R*ω^2:=by
      have hh:1/(2000*ω^2)≤1-ρ^2:=hlo.trans (by nlinarith)
      have hInv: (1-ρ^2)⁻¹≤2000*ω^2:=(inv_le_comm₀ hS (by positivity)).mpr (by simpa [one_div] using hh)
      rw [div_eq_mul_inv]
      nlinarith [mul_le_mul_of_nonneg_left hInv (by positivity:0≤3*R)]
      
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereConstants -/

@[expose] public section
namespace R248.Actual
open scoped RealInnerProductSpace
noncomputable section

lemma gamma_mid_sq {s t:ℝ} (hs:0< s) (ht:0< t):
    Real.Gamma ((s+t)/2)^2 ≤ Real.Gamma s*Real.Gamma t := by
  have h:=Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs ht
    (show 0<(1/2:ℝ) by norm_num) (show 0<(1/2:ℝ) by norm_num) (by norm_num)
  rw [show 1/2*s+1/2*t=(s+t)/2 by ring,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at h
  have hm :0<(s+t)/2:=by positivity
  have hG:=Real.Gamma_pos_of_pos hm
  have hsq:=(sq_le_sq₀ hG.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr h
  simpa [mul_pow,Real.sq_sqrt (Real.Gamma_pos_of_pos hs).le,
    Real.sq_sqrt (Real.Gamma_pos_of_pos ht).le] using hsq

lemma gamma_half_ratio_bounds {x:ℝ} (hx:0< x):
    Real.Gamma (x+1/2)^2≤ x*Real.Gamma x^2 ∧
      x^2*Real.Gamma x^2≤(x+1/2)*Real.Gamma (x+1/2)^2 := by
  have h1:=gamma_mid_sq hx (show 0< x+1 by positivity)
  have h2:=gamma_mid_sq (show 0< x+1/2 by positivity) (show 0< x+3/2 by positivity)
  rw [show (x+(x+1))/2=x+1/2 by ring,Real.Gamma_add_one hx.ne'] at h1
  rw [show (x+1/2+(x+3/2))/2=x+1 by ring,show x+3/2=x+1/2+1 by ring,
    Real.Gamma_add_one (show x+1/2≠0 by positivity),Real.Gamma_add_one hx.ne'] at h2
  constructor
  · nlinarith
  · simpa [mul_pow,mul_comm,mul_left_comm,mul_assoc,pow_two] using h2

theorem sphereRieszConstant_scaled_bounds {d:ℕ} (hd:2≤ d):
    1/2≤ sphereRieszConstant d*Real.sqrt (d:ℝ) ∧
      sphereRieszConstant d*Real.sqrt (d:ℝ)≤3 := by
  let D:ℝ:=d
  have hD:2≤ D:=by dsimp [D]; exact_mod_cast hd
  have hD0:0< D:=by linarith
  let x:= (D-1)/2
  let a:=Real.Gamma x
  let b:=Real.Gamma (x+1/2)
  have hx:0< x:=by unfold x;linarith
  have ha:0< a:=Real.Gamma_pos_of_pos hx
  have hb:0< b:=Real.Gamma_pos_of_pos (by positivity)
  have hX:=gamma_half_ratio_bounds hx
  change b^2≤ x*a^2 ∧ x^2*a^2≤(x+1/2)*b^2 at hX
  have hxa:D/4≤ x:=by unfold x;linarith
  have hxD:x≤ D:=by unfold x;linarith
  have hxl:x+1/2=D/2:=by unfold x;ring
  have hCL : sphereRieszConstant d = a/(Real.sqrt Real.pi*b) := by
    rw [sphereRieszConstant_gamma hd]
    change Real.Gamma x/(Real.sqrt Real.pi*Real.Gamma (D/2)) = _
    rw [←hxl]
  rw [hCL]
  change 1/2≤ a/(Real.sqrt Real.pi*b)*Real.sqrt D ∧
    a/(Real.sqrt Real.pi*b)*Real.sqrt D≤3
  let Y:=a/(Real.sqrt Real.pi*b)*Real.sqrt D
  have hY:0< Y:=by unfold Y; positivity
  have hY2:Y^2=D*a^2/(Real.pi*b^2):=by
    unfold Y
    rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt hD0.le]
    ring
  have hπ:0< Real.pi:=Real.pi_pos
  have hπlt:Real.pi<4:=Real.pi_lt_four
  have hπgt:3< Real.pi:=Real.pi_gt_three
  have hlo: (1/4:ℝ)≤ Y^2 := by
    rw [hY2,le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hX.1 hπ.le
    have h2 : Real.pi*x≤4*D := by nlinarith [mul_le_mul_of_nonneg_right hπlt.le hx.le]
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg a)
    nlinarith
  have hhi : Y^2≤9 := by
    rw [hY2,div_le_iff₀ (by positivity)]
    have h1 : (D/4)^2≤ x^2 := (sq_le_sq₀ (by positivity) hx.le).mpr hxa
    have h2:= (mul_le_mul_of_nonneg_right h1 (sq_nonneg a)).trans hX.2
    rw [hxl] at h2
    have h3:D*(D*a^2)≤ D*(8*b^2) := by nlinarith
    have h4 := le_of_mul_le_mul_left h3 hD0
    nlinarith [mul_le_mul_of_nonneg_right hπgt.le (sq_nonneg b)]
  change 1/2≤ Y ∧ Y≤3
  constructor <;> nlinarith
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualShellCoefficient -/

@[expose] public section

/-! Exact shell geometry, coefficient bounds and Lipschitz receiver, from
the actual spherical derivative bounds. -/
namespace R248.Actual
open Real MeasureTheory Filter Set
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def shellWindow (d:ℕ):Set ℝ:=Icc (1-8/Real.sqrt (d:ℝ)) (1+8/Real.sqrt (d:ℝ))

theorem shellWindow_mem_iff (d:ℕ) (s:ℝ):
    s∈shellWindow d ↔|s-1| ≤ 8/Real.sqrt (d:ℝ):=by
  unfold shellWindow
  rw [Set.mem_Icc,abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem shellWindow_radius_bounds {d:ℕ} (hd:256≤ d) {s:ℝ} (hs:s∈shellWindow d):
    1/2≤ s ∧ s≤2:=by
  have hD:(256:ℝ)≤ d:=by exact_mod_cast hd
  have hR:16≤ Real.sqrt (d:ℝ):=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hE:8/Real.sqrt (d:ℝ)≤1/2:=(div_le_iff₀ (Real.sqrt_pos.2 (by linarith))).mpr (by linarith)
  change 1-8/Real.sqrt (d:ℝ)≤ s ∧ s≤1+8/Real.sqrt (d:ℝ) at hs
  exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem shellInterval_radial_bounds {ω r:ℝ} (hω:1≤ω) (hr:r∈shellInterval ω):
    1≤ r ∧ r≤3/2:=by
  change 1+(1/1000:ℝ)/ω^2≤ r ∧ r≤1+(2/1000:ℝ)/ω^2 at hr
  have hP:0≤(1/1000:ℝ)/ω^2:=by positivity
  have H: (2/1000:ℝ)/ω^2≤2/1000:=div_le_self (by norm_num) (one_le_pow₀ hω)
  exact ⟨by linarith [hr.1],by linarith [hr.2]⟩

theorem shellParameter_bounds {d:ℕ} (hd:256≤ d) {ω s r:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2))
    (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) (hr:r∈shellInterval ω):
    0< s/r ∧ s/r<1 ∧
      1/(2000*ω^2)≤1-s/r ∧ 1-s/r≤3/(1000*ω^2) ∧ 1/(d:ℝ)≤1-s/r:=by
  have hω0:0<ω:=by linarith
  have hω2:0<ω^2:=by positivity
  obtain ⟨hs0,hs1⟩:=shellWindow_radius_bounds hd hs
  obtain ⟨hr0,hr1⟩:=shellInterval_radial_bounds hω hr
  have hrp:0< r:=by linarith
  have hS:=((shellWindow_mem_iff d s).mp hs).trans hMargin
  have hD1: (3/4000:ℝ)/ω^2≤ r-s:=by
    have H1:1+(1/1000:ℝ)/ω^2≤ r:=hr.1
    have H2:= (abs_le.mp hS).2
    have H3:(3/4000:ℝ)/ω^2=(1/1000:ℝ)/ω^2-1/(4000*ω^2):=by ring
    rw [H3]
    linarith
  have hD2:r-s≤(9/4000:ℝ)/ω^2:=by
    have H1:r≤1+(2/1000:ℝ)/ω^2:=hr.2
    have H2: -(1/(4000*ω^2))≤ s-1:=(abs_le.mp hS).1
    rw [show (9/4000:ℝ)/ω^2=(2/1000:ℝ)/ω^2+1/(4000*ω^2) by ring]
    linarith
  have hPos:0< r-s:=(div_pos (by norm_num : 0<(3/4000:ℝ)) hω2).trans_le hD1
  have hρ:0< s/r:=div_pos (by linarith) hrp
  have hρ1:s/r<1:=(div_lt_one hrp).mpr (by linarith)
  rw [show 1-s/r=(r-s)/r by field_simp [hrp.ne']]
  have hlo:1/(2000*ω^2)≤(r-s)/r:=by
    apply (le_div_iff₀ hrp).mpr
    calc
      _≤1/(2000*ω^2)*(3/2:ℝ):=mul_le_mul_of_nonneg_left hr1 (by positivity)
      _=(3/4000:ℝ)/ω^2:=by ring
      _≤_:=hD1
  have hhi:(r-s)/r≤3/(1000*ω^2):=by
    apply (div_le_iff₀ hrp).mpr
    calc
      _≤(9/4000:ℝ)/ω^2:=hD2
      _≤3/(1000*ω^2):=by
        rw [show 3/(1000*ω^2)=(3/1000:ℝ)/ω^2 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hω2.le
      _≤_:=le_mul_of_one_le_right (by positivity) hr0
  exact ⟨hρ,hρ1,hlo,hhi,hD.trans hlo⟩

def shellCoeff {d:ℕ} (ω s:ℝ) (i j:Fin d):ℝ:=
  (sphereRieszConstant d*Real.sqrt (d:ℝ))*ω/s*∫ r in shellInterval ω,sphereAngularB ω (s/r) i j

theorem shellInterval_volume {ω:ℝ} (hω:1≤ω):
    volume.real (shellInterval ω)=(1/1000:ℝ)/ω^2:=by
  unfold shellInterval Measure.real
  rw [Real.volume_Icc,ENNReal.toReal_ofReal]
  · ring
  · have H:0≤(1/1000:ℝ)/ω^2:=by positivity
    rw [show 1+(2/1000:ℝ)/ω^2-(1+(1/1000:ℝ)/ω^2)=(1/1000:ℝ)/ω^2 by ring]
    exact H

theorem shellAngularB_contOn {d:ℕ} (hd:256≤ d) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) (i j:Fin d):
    ContinuousOn (fun r=>sphereAngularB ω (s/r) i j) (shellInterval ω):=by
  intro r hr
  obtain ⟨hρ,hρ1,_,_,_⟩:=shellParameter_bounds hd hω hMargin hD hs hr
  obtain ⟨B',hB,_⟩:=sphereAngularB_hasDeriv (by omega : 3≤ d) hρ hρ1 ω i j
  have hRp:0< r:=by linarith [(shellInterval_radial_bounds hω hr).1]
  have HC:ContinuousAt (fun x:ℝ=>s/x) r:=continuousAt_const.div continuousAt_id hRp.ne'
  exact (hB.continuousAt.comp HC).continuousWithinAt

theorem shellAngularB_integrableOn {d:ℕ} (hd:256≤ d) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) (i j:Fin d):
    IntegrableOn (fun r=>sphereAngularB ω (s/r) i j) (shellInterval ω):=
  (shellAngularB_contOn hd hω hMargin hD hs i j).integrableOn_compact isCompact_Icc

theorem shellAngularB_integral_bounds {d:ℕ} (hd:256≤ d) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) {i j:Fin d} (hij:i≠j):
    (3/1000:ℝ)/ω≤(∫ r in shellInterval ω,sphereAngularB ω (s/r) i j) ∧
      (∫ r in shellInterval ω,sphereAngularB ω (s/r) i j)≤(1/20:ℝ)/ω:=by
  have hω0:0<ω:=by linarith
  have hI:=shellAngularB_integrableOn hd hω hMargin hD hs i j
  let μ:Measure ℝ:=volume.restrict (shellInterval ω)
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact isCompact_Icc.measure_lt_top⟩
  have H:∀ r∈shellInterval ω,3*ω≤ sphereAngularB ω (s/r) i j ∧ sphereAngularB ω (s/r) i j≤50*ω:=by
    intro r hr
    obtain ⟨hρ,hρ1,hlo,hhi,hdh⟩:=shellParameter_bounds hd hω hMargin hD hs hr
    exact sphereAngular_shell_B (by omega) hρ hρ1 hω hlo hhi hdh i j hij
  have hA:∀ᵐ r∂μ,3*ω≤ sphereAngularB ω (s/r) i j ∧ sphereAngularB ω (s/r) i j≤50*ω:=by
    filter_upwards [ae_restrict_mem (show MeasurableSet (shellInterval ω) from measurableSet_Icc)] with r hr
    exact H r hr
  have hLo:=integral_mono_ae (integrable_const (3*ω)) hI (hA.mono fun _ h=>h.1)
  have hHi:=integral_mono_ae hI (integrable_const (50*ω)) (hA.mono fun _ h=>h.2)
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,shellInterval_volume hω] at hLo hHi
  have e1:(1/1000:ℝ)/ω^2*(3*ω)=(3/1000:ℝ)/ω:=by field_simp [hω0.ne'] <;> ring
  have e2:(1/1000:ℝ)/ω^2*(50*ω)=(1/20:ℝ)/ω:=by field_simp [hω0.ne'] <;> ring
  rw [e1] at hLo
  rw [e2] at hHi
  exact ⟨hLo,hHi⟩

theorem shellCoeff_bounds {d:ℕ} (hd:256≤ d) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) {i j:Fin d} (hij:i≠j):
    1/2000≤ shellCoeff ω s i j ∧ shellCoeff ω s i j≤3/10:=by
  let C:=sphereRieszConstant d*Real.sqrt (d:ℝ)
  have hC:=sphereRieszConstant_scaled_bounds (by omega : 2≤ d)
  change 1/2≤ C ∧ C≤3 at hC
  have hC0:0≤ C:=by linarith [hC.1]
  have hω0:0<ω:=by linarith
  obtain ⟨hs0,hs1⟩:=shellWindow_radius_bounds hd hs
  have hsp:0< s:=by linarith
  obtain ⟨hB0,hB1⟩:=shellAngularB_integral_bounds hd hω hMargin hD hs hij
  let B:=∫ r in shellInterval ω,sphereAngularB ω (s/r) i j
  have hB:0≤ B:=(div_nonneg (by norm_num) hω0.le).trans hB0
  have hCL:(1/4:ℝ)*ω≤ C*ω/s:=by
    apply (le_div_iff₀ hsp).mpr
    calc
      _≤(1/4:ℝ)*ω*2:=mul_le_mul_of_nonneg_left hs1 (by positivity)
      _=(1/2:ℝ)*ω:=by ring
      _≤_:=mul_le_mul_of_nonneg_right hC.1 hω0.le
  have hCU:C*ω/s≤6*ω:=by
    apply (div_le_iff₀ hsp).mpr
    calc
      _≤3*ω:=mul_le_mul_of_nonneg_right hC.2 hω0.le
      _=6*ω*(1/2:ℝ):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hs0 (by positivity)
  change 1/2000≤ C*ω/s*B ∧ C*ω/s*B≤3/10
  constructor
  · calc
      _≤((1/4:ℝ)*ω)*((3/1000:ℝ)/ω):=by
        rw [show ((1/4:ℝ)*ω)*((3/1000:ℝ)/ω)=3/4000 by field_simp [hω0.ne'] <;> ring]
        norm_num
      _≤_:=mul_le_mul hCL hB0 (by positivity) (by positivity)
  · calc
      _≤6*ω*((1/20:ℝ)/ω):=mul_le_mul hCU hB1 hB (by positivity)
      _=_:=by field_simp [hω0.ne'] <;> ring

theorem shellAngularB_s_lipschitz {d:ℕ} (hd:256≤ d) {ω s t r:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) (ht:t∈shellWindow d) (hr:r∈shellInterval ω) (i j:Fin d):
    |sphereAngularB ω (s/r) i j-sphereAngularB ω (t/r) i j| ≤ 6000*Real.sqrt (d:ℝ)*ω^2*|s-t|:=by
  let F:=fun x=>sphereAngularB ω (x/r) i j
  have hr1:= (shellInterval_radial_bounds hω hr).1
  have hrp:0< r:=by linarith
  have hDeriv:∀ x∈shellWindow d,∃ D:ℝ,HasDerivAt F D x ∧ |D| ≤ 6000*Real.sqrt (d:ℝ)*ω^2:=by
    intro x hx
    obtain ⟨hρ,hρ1,hlo,hhi,hdh⟩:=shellParameter_bounds hd hω hMargin hD hx hr
    obtain ⟨D,hD',hB⟩:=sphereAngularB_hasDeriv (by omega:3≤ d) hρ hρ1 ω i j
    have hGap:1/(d:ℝ)≤1-(x/r)^2:=hdh.trans (by nlinarith)
    have hPos:0<1-(x/r)^2:=by nlinarith
    have Hinv:(1-(x/r)^2)⁻¹≤2000*ω^2:=(inv_le_comm₀ hPos (by positivity)).mpr
      (by simpa only [one_div] using hlo.trans (by nlinarith : 1-x/r≤1-(x/r)^2))
    have hDb:|D| ≤ 6000*Real.sqrt (d:ℝ)*ω^2:=by
      refine (hB hGap).trans ?_
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left Hinv (by positivity : 0≤3*Real.sqrt (d:ℝ))).trans_eq (by ring)
    have H:=hD'.comp x ((hasDerivAt_id x).div_const r)
    refine ⟨D*(1/r),by simpa only [F,Function.comp_def,id_eq] using H,?_⟩
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/r)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by rwa [div_le_one hrp])).trans hDb
  have H:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=F) (s:=shellWindow d)
    (fun x hx=>(hDeriv x hx).choose_spec.1.differentiableAt)
    (fun x hx=>by rw [(hDeriv x hx).choose_spec.1.deriv,Real.norm_eq_abs];exact (hDeriv x hx).choose_spec.2)
    (convex_Icc _ _) ht hs
  simpa only [F,Real.norm_eq_abs] using H

theorem shellAngularB_integral_lipschitz {d:ℕ} (hd:256≤ d) {ω s t:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) (ht:t∈shellWindow d) (i j:Fin d):
    |(∫ r in shellInterval ω,sphereAngularB ω (s/r) i j)-
     (∫ r in shellInterval ω,sphereAngularB ω (t/r) i j)| ≤ 6*Real.sqrt (d:ℝ)*|s-t|:=by
  have hω0:0<ω:=by linarith
  have hIs:=shellAngularB_integrableOn hd hω hMargin hD hs i j
  have hIt:=shellAngularB_integrableOn hd hω hMargin hD ht i j
  let μ:Measure ℝ:=volume.restrict (shellInterval ω)
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact isCompact_Icc.measure_lt_top⟩
  rw [←integral_sub hIs hIt,←Real.norm_eq_abs]
  have H:=norm_integral_le_of_norm_le (μ:=μ)
    (integrable_const (6000*Real.sqrt (d:ℝ)*ω^2*|s-t|))
    (f:=fun r=>sphereAngularB ω (s/r) i j-sphereAngularB ω (t/r) i j)
    (by
      filter_upwards [ae_restrict_mem (show MeasurableSet (shellInterval ω) from measurableSet_Icc)] with r hr
      rw [Real.norm_eq_abs]
      exact shellAngularB_s_lipschitz hd hω hMargin hD hs ht hr i j)
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,shellInterval_volume hω] at H
  exact H.trans_eq (by field_simp [hω0.ne'] <;> ring)


theorem shellCoeff_lipschitz {d:ℕ} (hd:256≤ d) {ω s t:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) (ht:t∈shellWindow d) {i j:Fin d} (hij:i≠j):
    |shellCoeff ω s i j-shellCoeff ω t i j| ≤ 100*(1+Real.sqrt (d:ℝ)*ω)*|s-t|:=by
  let C:=sphereRieszConstant d*Real.sqrt (d:ℝ)
  let Bs:=∫ r in shellInterval ω,sphereAngularB ω (s/r) i j
  let Bt:=∫ r in shellInterval ω,sphereAngularB ω (t/r) i j
  have hC:=sphereRieszConstant_scaled_bounds (by omega : 2≤ d)
  change 1/2≤ C ∧ C≤3 at hC
  have hC0:0≤ C:=by linarith [hC.1]
  have hω0:0<ω:=by linarith
  obtain ⟨hs0,hs1⟩:=shellWindow_radius_bounds hd hs
  obtain ⟨ht0,ht1⟩:=shellWindow_radius_bounds hd ht
  have hsp:0< s:=by linarith
  have htp:0< t:=by linarith
  obtain ⟨hBt0,hBt1⟩:=shellAngularB_integral_bounds hd hω hMargin hD ht hij
  have hBt:0≤ Bt:=(div_nonneg (by norm_num) hω0.le).trans hBt0
  have hDiff:=shellAngularB_integral_lipschitz hd hω hMargin hD hs ht i j
  change |Bs-Bt| ≤ 6*Real.sqrt (d:ℝ)*|s-t| at hDiff
  have hInvs:s⁻¹≤2:=(inv_le_iff_one_le_mul₀ hsp).mpr (by linarith)
  have hInvt:t⁻¹≤2:=(inv_le_iff_one_le_mul₀ htp).mpr (by linarith)
  have hInv:|s⁻¹-t⁻¹| ≤ 4*|s-t|:=by
    rw [show s⁻¹-t⁻¹=(t-s)/(s*t) by field_simp [hsp.ne',htp.ne'] <;> ring,abs_div,abs_sub_comm,abs_of_pos (mul_pos hsp htp)]
    have H:1/(s*t)≤4:=by
      have Hp:(1/4:ℝ)≤ s*t:=by
        have HH:=mul_le_mul hs0 ht0 (by norm_num : 0≤(1/2:ℝ)) hsp.le
        linarith
      exact (div_le_iff₀ (mul_pos hsp htp)).mpr (by linarith)
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (by simpa [one_div] using H) (abs_nonneg _)).trans_eq (by ring)
  have hP:|s⁻¹*Bs-t⁻¹*Bt| ≤ (12*Real.sqrt (d:ℝ)+(1/5:ℝ)/ω)*|s-t|:=by
    rw [show s⁻¹*Bs-t⁻¹*Bt=s⁻¹*(Bs-Bt)+(s⁻¹-t⁻¹)*Bt by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hsp.le),abs_of_nonneg hBt]
    have H1:s⁻¹*|Bs-Bt| ≤ 2*(6*Real.sqrt (d:ℝ)*|s-t|):=mul_le_mul hInvs hDiff (abs_nonneg _) (by norm_num)
    have H2:|s⁻¹-t⁻¹| * Bt≤4*|s-t| * ((1/20:ℝ)/ω):=mul_le_mul hInv hBt1 hBt (by positivity)
    exact (add_le_add H1 H2).trans_eq (by ring)
  change |C*ω/s*Bs-C*ω/t*Bt| ≤ _
  rw [show C*ω/s*Bs-C*ω/t*Bt=(C*ω)*(s⁻¹*Bs-t⁻¹*Bt) by ring,abs_mul,abs_of_nonneg (mul_nonneg hC0 hω0.le)]
  refine (mul_le_mul_of_nonneg_left hP (mul_nonneg hC0 hω0.le)).trans ?_
  calc
    _≤3*ω*((12*Real.sqrt (d:ℝ)+(1/5:ℝ)/ω)*|s-t|):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC.2 hω0.le) (by positivity)
    _=(36*Real.sqrt (d:ℝ)*ω+3/5)*|s-t|:=by field_simp [hω0.ne'] <;> ring
    _≤_:=mul_le_mul_of_nonneg_right (by nlinarith [show 0≤ Real.sqrt (d:ℝ)*ω by positivity]) (abs_nonneg _)

end
end R248.Actual

end

/-! ## R248.ActualShellResponse -/

@[expose] public section

/-! The actual shell angular expansion, with all physical and
sphere-derivative bridges already proved. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Finset
open R248.SphereBetaAlgebra
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

theorem angularShellResponse_contOn {n:ℕ} (hd:256≤ n+1) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt ((n+1:ℕ):ℝ)≤1/(4000*ω^2)) (hD:1/((n+1:ℕ):ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow (n+1)) (v:UnitSphere (n+1)) (i:Fin (n+1)):
    ContinuousOn (fun r=>(1/r)*angularShellResponse ω (s/r) v i i) (shellInterval ω):=by
  let d:=n+1
  let lo:=1+(1/1000:ℝ)/ω^2
  let hi:=1+(2/1000:ℝ)/ω^2
  let R:=fun x:ℝ=>max lo (min x hi)
  have hR:Continuous R:=continuous_const.max (continuous_id.min continuous_const)
  have hW:lo≤ hi:=by
    unfold lo hi
    have H:0≤(1/1000:ℝ)/ω^2:=by positivity
    have HE:(2/1000:ℝ)/ω^2=2*((1/1000:ℝ)/ω^2):=by ring
    rw [HE]
    linarith
  have hRI:∀ x,R x∈shellInterval ω:=by
    intro x
    exact ⟨le_max_left _ _,max_le hW (min_le_right _ _)⟩
  have hPos:∀ x,0< R x:=fun x=>zero_lt_one.trans_le (shellInterval_radial_bounds hω (hRI x)).1
  let ρ:=fun x=>s/R x
  have hρC:Continuous ρ:=continuous_const.div hR (fun x=>(hPos x).ne')
  have hρ (x:ℝ):0<ρ x ∧ ρ x<1:=by
    have H:=shellParameter_bounds hd hω hMargin hD hs (hRI x)
    exact ⟨H.1,H.2.1⟩
  let T:=fun p:ℝ×UnitSphere d=>D_rho (ρ p.1) ⟪p.2.1,v.1⟫_ℝ
  have hTC:Continuous T:=by unfold T D_rho;fun_prop
  have hTP:∀ p,0< T p:=fun p=>D_rho_pos (hρ p.1).1.le (hρ p.1).2 (sphereInner_abs_le p.2 v)
  let G:=fun p:ℝ×UnitSphere d=>Real.cos (ω*Real.sqrt (d:ℝ)*p.2.1 i)*
    ⟪sphereAxis i,sphereDerivativeKernel (ρ p.1) p.2 v⟫_ℝ
  have hG:Continuous G:=by
    unfold G sphereDerivativeKernel
    have hA:Continuous (fun p:ℝ×UnitSphere d=>((d:ℝ)-1)*(T p)^(-((d:ℝ)+1)/2)):=
      continuous_const.mul (hTC.rpow_const (fun p=>Or.inl (hTP p).ne'))
    have hB:Continuous (fun p:ℝ×UnitSphere d=>p.2.1-ρ p.1 • v.1):=
      (continuous_subtype_val.comp continuous_snd).sub ((hρC.comp continuous_fst).smul continuous_const)
    exact (Real.continuous_cos.comp (continuous_const.mul ((sphere_coord_cont i).comp continuous_snd))).mul
      (continuous_const.inner (hA.smul hB))
  have hInt:Continuous (fun r:ℝ=>∫ u:UnitSphere d,G (r,u) ∂sphereProb d):=by
    have H:=sphereParamIntegral_cont hG
    unfold sphereProb
    simp_rw [integral_smul_measure,smul_eq_mul]
    exact continuous_const.mul H
  have hC:Continuous (fun r=> (1/R r)*∫ u:UnitSphere d,G (r,u) ∂sphereProb d):=
    (continuous_const.div hR (fun x=>(hPos x).ne')).mul hInt
  apply hC.continuousOn.congr
  intro r hr
  have hmin:min r hi=r:=min_eq_left hr.2
  have hmax:max lo r=r:=max_eq_right hr.1
  have hEq:R r=r:=by unfold R;rw [hmin,hmax]
  unfold G ρ
  dsimp only
  rw [hEq]
  rfl

theorem angularShellResponse_integrableOn {n:ℕ} (hd:256≤ n+1) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt ((n+1:ℕ):ℝ)≤1/(4000*ω^2)) (hD:1/((n+1:ℕ):ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow (n+1)) (v:UnitSphere (n+1)) (i:Fin (n+1)):
    IntegrableOn (fun r=>(1/r)*angularShellResponse ω (s/r) v i i) (shellInterval ω):=
  (angularShellResponse_contOn hd hω hMargin hD hs v i).integrableOn_compact isCompact_Icc

theorem one_shell_expansion_error {n:ℕ} (hd:256≤ n+1) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt ((n+1:ℕ):ℝ)≤1/(4000*ω^2)) (hD:1/((n+1:ℕ):ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow (n+1)) (v:UnitSphere (n+1)) {i j:Fin (n+1)} (hij:i≠j)
    (hv:|Real.sqrt ((n+1:ℕ):ℝ)*v.1 i|≤4):
    |(-sphereRieszConstant (n+1))*(∫ r in shellInterval ω,(1/r)*angularShellResponse ω (s/r) v i i)
      -(1-(v.1 i)^2)*shellCoeff ω s i j*Real.sin (ω*(Real.sqrt ((n+1:ℕ):ℝ)*v.1 i))|≤
      100/Real.sqrt ((n+1:ℕ):ℝ)+1/ω+10*ω/Real.sqrt ((n+1:ℕ):ℝ):=by
  let d:=n+1
  let R:=Real.sqrt (d:ℝ)
  let C:=sphereRieszConstant d
  let z:=R*v.1 i
  let P:=1-(v.1 i)^2
  let F:=fun r=> -C*((1/r)*angularShellResponse ω (s/r) v i i)
  let G:=fun r=>C*R*ω/s*P*Real.sin (ω*z)*sphereAngularB ω (s/r) i j
  have hdR:(256:ℝ)≤ d:=by unfold d;exact_mod_cast hd
  have hR:0< R:=by unfold R;positivity
  have hR2:R^2=(d:ℝ):=Real.sq_sqrt (by linarith)
  have hRL:16≤ R:=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hω0:0<ω:=by linarith
  obtain ⟨hs0,hs1⟩:=shellWindow_radius_bounds hd hs
  have hsp:0< s:=by linarith
  have hV:|v.1 i|≤4/R:=by
    apply (le_div_iff₀ hR).mpr
    change |R*v.1 i|≤4 at hv
    rw [abs_mul,abs_of_pos hR] at hv
    linarith
  have hVi:|v.1 i|<1:=hV.trans_lt ((div_lt_iff₀ hR).mpr (by linarith))
  have hP:0≤ P:=by unfold P;nlinarith [(abs_lt.mp hVi).1,(abs_lt.mp hVi).2]
  have hP1:P≤1:=by unfold P;linarith [sq_nonneg (v.1 i)]
  have hC:=sphereRieszConstant_scaled_bounds (d:=d) (by omega)
  have hCR:0≤ C:=by
    have H:0< C*R:=by linarith [hC.1]
    exact (mul_nonneg_iff_of_pos_right hR).mp H.le
  have hCR3:C≤3/R:=(le_div_iff₀ hR).mpr hC.2
  have hFI:IntegrableOn F (shellInterval ω):=(angularShellResponse_integrableOn hd hω hMargin hD hs v i).const_mul _
  have hGI:IntegrableOn G (shellInterval ω):=(shellAngularB_integrableOn hd hω hMargin hD hs i j).const_mul _
  have hBound:∀ r∈shellInterval ω,|F r-G r|≤72000*ω^2/R+12*ω+7200*ω^3/R:=by
    intro r hr
    obtain ⟨hρ,hρ1,hlo,hhi,hdh⟩:=shellParameter_bounds hd hω hMargin hD hs hr
    obtain ⟨hr0,_⟩:=shellInterval_radial_bounds hω hr
    have hrp:0< r:=by linarith
    let D:=∫ u:UnitSphere d,Real.cos (ω*R*u.1 i)*spherePotentialDr d (s/r) ⟪u.1,v.1⟫_ℝ ∂sphereProb d
    let W:=sphereAngularDz ω (s/r) i j z+ω*sphereAngularB ω (s/r) i j*Real.sin (ω*z)
    have hD' := sphereAngular_shell_radial (d:=d) (by omega) hρ hρ1 hω hlo hdh v i
    have hW := sphereAngular_shell_Dz (d:=d) (by omega) hρ hρ1 hω (show |z|≤4 from hv) hlo hhi hdh i j hij
    have hChain:=sphereAngular_chain (d:=d) (by omega) hρ hρ1 ω hij v hVi
    change angularShellResponse ω (s/r) v i i=v.1 i*D+(R/(s/r))*P*sphereAngularDz ω (s/r) i j z at hChain
    have hEq:F r-G r= -(C/r)*v.1 i*D-(C*R/s)*P*W:=by
      unfold F G W
      rw [hChain]
      field_simp [hrp.ne',hsp.ne'] <;> ring
    rw [hEq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (div_nonneg hCR hrp.le),
      abs_of_nonneg (div_nonneg (mul_nonneg hCR hR.le) hsp.le),abs_of_nonneg hP]
    have h1:C/r≤3/R:=by
      exact (div_le_self hCR hr0).trans hCR3
    have hD'':|D|≤6000*R*ω^2:=hD'
    have hW':|W|≤2*ω+1200*ω^3/R:=hW
    have H1:C/r*|v.1 i| *|D|≤(3/R)*(4/R)*(6000*R*ω^2):=
      mul_le_mul (mul_le_mul h1 hV (abs_nonneg _) (by positivity)) hD'' (abs_nonneg _) (by positivity)
    have h2:C*R/s≤6:=by
      apply (div_le_iff₀ hsp).mpr
      exact hC.2.trans (by linarith)
    have H2:(C*R/s)*P*|W|≤6*(2*ω+1200*ω^3/R):=by
      apply mul_le_mul _ hW' (abs_nonneg _) (by norm_num : (0:ℝ)≤6)
      exact (mul_le_mul h2 hP1 hP (by norm_num : (0:ℝ)≤6)).trans_eq (by ring)
    exact (add_le_add H1 H2).trans_eq (by field_simp [hR.ne'] <;> ring)
  have hI:Integrable (F-G) (volume.restrict (shellInterval ω)):=hFI.sub hGI
  letI:IsFiniteMeasure (volume.restrict (shellInterval ω):Measure ℝ):=⟨by rw [Measure.restrict_apply_univ];exact isCompact_Icc.measure_lt_top⟩
  have H:=norm_integral_le_of_norm_le (μ:=volume.restrict (shellInterval ω))
      (integrable_const (72000*ω^2/R+12*ω+7200*ω^3/R))
      (f:=fun r=>F r-G r)
      (by
        filter_upwards [ae_restrict_mem (show MeasurableSet (shellInterval ω) from measurableSet_Icc)] with r hr
        rw [Real.norm_eq_abs]
        exact hBound r hr)
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,shellInterval_volume hω,integral_sub hFI hGI,Real.norm_eq_abs] at H
  unfold F G at H
  rw [integral_const_mul,integral_const_mul] at H
  have hGrew:C*R*ω/s*P*Real.sin (ω*z)*(∫ r in shellInterval ω,sphereAngularB ω (s/r) i j)=
      P*shellCoeff ω s i j*Real.sin (ω*z):=by unfold shellCoeff C R;ring
  rw [hGrew] at H
  refine H.trans ?_
  change (1/1000:ℝ)/ω^2*(72000*ω^2/R+12*ω+7200*ω^3/R)≤_
  calc
    _=72/R+(3/250:ℝ)/ω+(36/5:ℝ)*ω/R:=by field_simp [hω0.ne',hR.ne'] <;> ring
    _≤100/R+1/ω+10*ω/R:=by gcongr <;> norm_num


theorem actual_shell_uniform_response {n:ℕ} (hd:256≤ n+1) (b:GeometricBasis) (K:ℕ) {r₀ s L:ℝ}
    (hr:0< r₀) (hs:s∈shellWindow (n+1)) (hL:0< L) (hLd:L≤ Real.sqrt ((n+1:ℕ):ℝ))
    (hfreq:∀ k∈range K,shellFrequency b k≤ L)
    (hMargin:8/Real.sqrt ((n+1:ℕ):ℝ)≤1/(4000*L^2))
    (hDim:1/((n+1:ℕ):ℝ)≤1/(2000*L^2))
    (v:UnitSphere (n+1)) (j:Fin (n+1)) (hij:(0:Fin (n+1))≠j)
    (hv:|Real.sqrt ((n+1:ℕ):ℝ)*v.1 0|≤4):
    ‖convolution (classicalKernel (0:Fin (n+1))) (shellTest b r₀ K) ((r₀*s) • v.1)-
       ((1-(Real.sqrt ((n+1:ℕ):ℝ)*v.1 0)^2/((n+1:ℕ):ℝ))*
        (∑ k∈range K,shellCoeff (shellFrequency b k) s 0 j *
          Real.sin (shellFrequency b k*(Real.sqrt ((n+1:ℕ):ℝ)*v.1 0))):ℝ)‖≤300:=by
  let d:=n+1
  let R:=Real.sqrt (d:ℝ)
  let z:=R*v.1 0
  let C:=sphereRieszConstant d
  let P:=1-(v.1 0)^2
  let ω:=shellFrequency b
  have hdR:(256:ℝ)≤ d:=by unfold d;exact_mod_cast hd
  have hR:0< R:=by unfold R;positivity
  have hR2:R^2=(d:ℝ):=Real.sq_sqrt (by linarith)
  have hP:1-z^2/(d:ℝ)=P:=by unfold z P;rw [mul_pow,hR2];field_simp [show (d:ℝ)≠0 by positivity] <;> ring
  have hPos:0≤ s:=by linarith [(shellWindow_radius_bounds hd hs).1]
  have hsep:s<1+(1/1000:ℝ)/L^2:=by
    change 1-8/R≤ s ∧ s≤1+8/R at hs
    have H:8/R≤1/(4000*L^2):=hMargin
    have H':1/(4000*L^2)<(1/1000:ℝ)/L^2:=by
      rw [show 1/(4000*L^2)=(1/4000:ℝ)/L^2 by ring]
      exact div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos hL)
    linarith [hs.2]
  have hM:∀ k∈range K,8/R≤1/(4000*(ω k)^2):=by
    intro k hk
    have H:4000*(ω k)^2≤4000*L^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shellFrequency_pos b k).le (hfreq k hk) 2) (by norm_num)
    exact hMargin.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos (shellFrequency_pos b k))) H)
  have hD:∀ k∈range K,1/(d:ℝ)≤1/(2000*(ω k)^2):=by
    intro k hk
    exact hDim.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos (shellFrequency_pos b k))) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shellFrequency_pos b k).le (hfreq k hk) 2) (by norm_num)))
  have hN:∀ k∈range K,|(-C)*(∫ r in shellInterval (ω k),(1/r)*angularShellResponse (ω k) (s/r) v 0 0)-
      P*shellCoeff (ω k) s 0 j*Real.sin (ω k*z)|≤100/R+1/(ω k)+10*(ω k)/R:=by
    intro k hk
    exact one_shell_expansion_error hd (shellFrequency_ge_one b k) (hM k hk) (hD k hk) hs v hij hv
  have H:=actual_shell_convolution_derivative (n:=n) (by omega) b K hr hPos hL hfreq hsep v (0:Fin d)
  rw [H]
  change ‖((↑(((-C)*∑ k∈range K,∫ r in shellInterval (ω k),(1/r)*angularShellResponse (ω k) (s/r) v 0 0):ℝ):ℂ))-
    (↑((1-z^2/(d:ℝ))*(∑ k∈range K,shellCoeff (ω k) s 0 j*Real.sin (ω k*z)):ℝ):ℂ)‖≤_
  rw [hP,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hBound:∑ k∈range K,|(-C)*(∫ r in shellInterval (ω k),(1/r)*angularShellResponse (ω k) (s/r) v 0 0)-
      P*(shellCoeff (ω k) s 0 j*Real.sin (ω k*z))|≤∑ k∈range K,(100/R+1/(ω k)+10*(ω k)/R):=by
    apply Finset.sum_le_sum
    intro k hk
    rw [←mul_assoc]
    exact hN k hk
  refine hBound.trans ?_
  have hSum:∑ k∈range K,ω k≤2*R:=by
    have H:=shellFrequency_sum_bound b K hL.le hfreq
    change (∑ k∈range K,ω k)≤(8/7:ℝ)*L at H
    have HH:L≤ R:=hLd
    linarith
  have hK:(K:ℝ)≤2*R:=by
    have H:(K:ℝ)≤∑ k∈range K,ω k:=by
      calc
        _=∑ _k∈range K,(1:ℝ):=by simp
        _≤_:=Finset.sum_le_sum fun k _=>shellFrequency_ge_one b k
    exact H.trans hSum
  have hRec:∑ k∈range K,1/(ω k)≤1:=by
    simp only [one_div]
    exact shellFrequency_recip_sum_bound b K
  simp_rw [show ∀ k:ℕ,10*ω k/R=(10/R)*ω k from fun k=>by ring]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  calc
    _≤(K:ℝ)*(100/R)+1+(10/R)*(∑ k∈range K,ω k):=add_le_add_left (add_le_add_right hRec _) _
    _≤(2*R)*(100/R)+1+(10/R)*(2*R):=add_le_add (add_le_add_left (mul_le_mul_of_nonneg_right hK (by positivity)) _) (mul_le_mul_of_nonneg_left hSum (by positivity))
    _≤_:=by
      rw [show (2*R)*(100/R)+1+(10/R)*(2*R)=221 by field_simp [hR.ne'] <;> ring]
      norm_num

end
end R248.Actual

end
