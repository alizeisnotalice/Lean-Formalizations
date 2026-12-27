module

public import R248.ActualSphereHilbertBasis
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! ## R248.ActualSpherePoissonMoments -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma spherePoisson_mass {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=1 := by
  simpa using (spherePoisson_reproduces_pos hd hρ hρ1 v
    (H:=fun _=>1) contDiff_const (sphereLaplacian_const 1))

lemma sphereHom_inner {d:ℕ} (v:Space d):SphereHom 1 (fun x=>⟪x,v⟫_ℝ) := by
  refine ⟨?_,?_⟩
  · have he: (fun x:Space d=>⟪x,v⟫_ℝ)=(fun x=>⟪v,x⟫_ℝ):=funext (fun x=>real_inner_comm v x)
    rw [he]
    exact (innerSL ℝ v).contDiff
  · intro r hr x
    rw [real_inner_smul_left,pow_one]

lemma spherePoisson_first_moment {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,⟪u.1,v.1⟫_ℝ *spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=ρ := by
  have hH:=sphereHom_degree_one_harmonic (sphereHom_inner v.1)
  have h:=spherePoisson_reproduces_pos hd hρ hρ1 v (hH.1.smooth.of_le (by simp)) hH.2
  change (∫ u:UnitSphere d,⟪u.1,v.1⟫_ℝ * spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=
    ⟪spherePole ρ v,v.1⟫_ℝ at h
  rw [spherePole,real_inner_smul_left,real_inner_self_eq_norm_sq,sphere_unit_norm,one_pow,mul_one] at h
  exact h

lemma sphereInner_partial {d:ℕ} (v x:Space d) (i:Fin d):
    spherePartial (fun y=>⟪y,v⟫_ℝ) i x=v i := by
  have he:(fun x:Space d=>⟪x,v⟫_ℝ)=(innerSL ℝ v:Space d→ℝ):=by
    funext x
    exact real_inner_comm v x
  unfold spherePartial
  rw [he,ContinuousLinearMap.fderiv,innerSL_apply_apply,sphereAxis_inner]
lemma sphereInner_gradient {d:ℕ} (v x:Space d):sphereGradient (fun y=>⟪y,v⟫_ℝ) x=v := by
  apply PiLp.ext
  intro i
  exact sphereInner_partial v x i

lemma sphereZonalQuadratic_harmonic {d:ℕ} (hd:0<d) (v:UnitSphere d):
    SphereHarmonic 2 (fun x=>⟪x,v.1⟫_ℝ^2-‖x‖^2/(d:ℝ)) := by
  have hL:=sphereHom_inner v.1
  have hLh:=sphereHom_degree_one_harmonic hL
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hD: (fun x:Space d=>⟪x,v.1⟫_ℝ^2-‖x‖^2/(d:ℝ)) =
      (fun x=>⟪x,v.1⟫_ℝ * ⟪x,v.1⟫_ℝ-(d:ℝ)⁻¹*‖x‖^2) :=by funext x;ring
  rw [hD]
  refine ⟨sphereHom_sub (sphereHom_mul hL hL) (sphereHom_const_mul sphereNormSq_hom _),?_⟩
  intro x
  rw [sphereLaplacian_sub ((hL.smooth.mul hL.smooth).of_le (by simp))
    ((contDiff_const.mul sphereNormSq_smooth).of_le (by simp)),
    sphereLaplacian_product (hL.smooth.of_le (by simp)) (hL.smooth.of_le (by simp)),
    sphereLaplacian_const_mul (sphereNormSq_smooth.of_le (by simp)),
    hLh.2 x,sphereInner_gradient,sphereNormSq_laplacian,
    real_inner_self_eq_norm_sq,sphere_unit_norm]
  field_simp [hdR.ne'] <;> ring

lemma spherePoissonKernel_cont {d:ℕ} {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (v:UnitSphere d):
    Continuous (fun u:UnitSphere d=>spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ) := by
  unfold spherePoissonScalar R248.SphereBetaAlgebra.D_rho
  let f:UnitSphere d→ℝ:=fun u=>1-2*ρ*⟪u.1,v.1⟫_ℝ+ρ^2
  have hF:Continuous f:=by unfold f;fun_prop
  have h0:∀ u,0<f u:=by
    intro u
    exact R248.SphereBetaAlgebra.D_rho_pos hρ hρ1 (sphereInner_abs_le u v)
  exact continuous_const.div (hF.rpow_const (fun u=>Or.inl (h0 u).ne')) (fun u=>(Real.rpow_pos_of_pos (h0 u) _).ne')

lemma sphereProb_integrable_cont {d:ℕ} (hd:0<d) {f:UnitSphere d→ℝ} (hf:Continuous f):
    Integrable f (sphereProb d) := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI:=sphereProb_probability hd
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma spherePoisson_second_moment {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,⟪u.1,v.1⟫_ℝ^2*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d) =
      ρ^2+(1-ρ^2)/(d:ℝ) := by
  have hH:=sphereZonalQuadratic_harmonic (by omega) v
  have h:=spherePoisson_reproduces_pos hd hρ hρ1 v (hH.1.smooth.of_le (by simp)) hH.2
  have hC:=spherePoissonKernel_cont hρ.le hρ1 v
  have ht:Continuous (fun u:UnitSphere d=>⟪u.1,v.1⟫_ℝ):=continuous_subtype_val.inner continuous_const
  have hi : Integrable (fun u : UnitSphere d=>⟪u.1,v.1⟫_ℝ^2*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ) (sphereProb d) := sphereProb_integrable_cont (by omega) ((ht.pow 2).mul hC)
  have hP:=sphereProb_integrable_cont (by omega) hC
  simp only [sphere_unit_norm,one_pow,one_div,sub_mul] at h
  have hj : Integrable (fun u : UnitSphere d=>(d:ℝ)⁻¹*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ) (sphereProb d) := hP.const_mul _
  rw [integral_sub hi hj,integral_const_mul,spherePoisson_mass hd hρ hρ1 v,mul_one] at h
  rw [spherePole,real_inner_smul_left,real_inner_self_eq_norm_sq,sphere_unit_norm,one_pow,mul_one,
    norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphere_unit_norm,mul_one] at h
  ring_nf at h ⊢
  linarith

lemma spherePoisson_variance {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,(⟪u.1,v.1⟫_ℝ-ρ)^2*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=
      (1-ρ^2)/(d:ℝ) := by
  let P (u:UnitSphere d):=spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ
  let t (u:UnitSphere d):=⟪u.1,v.1⟫_ℝ
  have hc:Continuous P:=spherePoissonKernel_cont hρ.le hρ1 v
  have ht:Continuous t:=continuous_subtype_val.inner continuous_const
  have h1:=sphereProb_integrable_cont (by omega) ((ht.pow 2).mul hc)
  have h2:Integrable (fun u=>2*ρ*t u*P u) (sphereProb d):=sphereProb_integrable_cont (by omega) ((continuous_const.mul ht).mul hc)
  have h3:Integrable (fun u=>ρ^2*P u) (sphereProb d):=sphereProb_integrable_cont (by omega) (continuous_const.mul hc)
  change (∫ u:UnitSphere d,(t u-ρ)^2*P u ∂sphereProb d)=_
  calc
    _=∫ u:UnitSphere d,t u^2*P u-2*ρ*t u*P u+ρ^2*P u ∂sphereProb d:=by
      apply integral_congr_ae
      exact Eventually.of_forall (fun _=>by ring)
    _=_:=by
      have ha:=integral_add (h1.sub h2) h3
      have hb:=integral_sub h1 h2
      change (∫ u:UnitSphere d,t u^2*P u-2*ρ*t u*P u+ρ^2*P u ∂sphereProb d)=_ 
      rw [show (∫ u:UnitSphere d,t u^2*P u-2*ρ*t u*P u+ρ^2*P u ∂sphereProb d) = 
        (∫ u:UnitSphere d,t u^2*P u-2*ρ*t u*P u ∂sphereProb d)+
        (∫ u:UnitSphere d,ρ^2*P u ∂sphereProb d) from ha,
        show (∫ u:UnitSphere d,t u^2*P u-2*ρ*t u*P u ∂sphereProb d)=
        (∫ u:UnitSphere d,t u^2*P u ∂sphereProb d)-(∫ u:UnitSphere d,2*ρ*t u*P u ∂sphereProb d) from hb]
      simp_rw [mul_assoc (2*ρ),integral_const_mul]
      unfold t P
      rw [spherePoisson_first_moment hd hρ hρ1,spherePoisson_second_moment hd hρ hρ1,spherePoisson_mass hd hρ hρ1]
      ring

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereParamDeriv -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Metric
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

/-- Compact-parameter derivative receiver on the true probability sphere.
Both pointwise derivative and joint continuity are proved by callers. -/
lemma sphereParam_hasDeriv {d:ℕ} (hd:0<d) {x a b:ℝ} (ha:a<x) (hb:x<b)
    {F G:ℝ→UnitSphere d→ℝ}
    (hF:ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hG:ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ))
    (hD:∀ r∈Icc a b,∀ u,HasDerivAt (fun y=>F y u) (G r u) r):
    HasDerivAt (fun r=>∫ u,F r u ∂sphereProb d) (∫ u,G x u ∂sphereProb d) x := by
  letI:=sphereProb_probability hd
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let ε:=min (x-a) (b-x)
  have hε:0<ε:=lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hsub:ball x ε⊆Icc a b:=by
    intro r hr
    rw [mem_ball,Real.dist_eq,abs_lt] at hr
    exact ⟨by linarith [min_le_left (x-a) (b-x)],by linarith [min_le_right (x-a) (b-x)]⟩
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hG
  have hFc (r:ℝ) (hr:r∈Icc a b):Continuous (F r):=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun u _=>⟨hr,mem_univ _⟩)).congr
      (fun u _=>rfl) |> continuousOn_univ.mp
  have hGc : Continuous (G x):=
    (hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun u _=>⟨⟨ha.le,hb.le⟩,mem_univ _⟩)).congr
      (fun u _=>rfl) |> continuousOn_univ.mp
  have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=sphereProb d) (F:=F) (F':=G)
    (x₀:=x) (s:=ball x ε) (bound:=fun _=>M) (ball_mem_nhds x hε)
    (by filter_upwards [ball_mem_nhds x hε] with r hr;exact (hFc r (hsub hr)).aestronglyMeasurable)
    (sphereProb_integrable_cont hd (hFc x ⟨ha.le,hb.le⟩)) hGc.aestronglyMeasurable
    (Eventually.of_forall (fun u r hr=>hM (r,u) ⟨hsub hr,mem_univ _⟩))
    (integrable_const _) (Eventually.of_forall (fun u r hr=>hD r (hsub hr) u))
  exact h.2

def spherePotentialDr (d:ℕ) (ρ t:ℝ):ℝ:=
  ((d:ℝ)-1)*(t-ρ)*(D_rho ρ t)^(-((d:ℝ)+1)/2)
def sphereInverseMass (d:ℕ) (ρ t:ℝ):ℝ:=
  (D_rho ρ t)^(-((d:ℝ)/2))
def sphereInverseMassDr (d:ℕ) (ρ t:ℝ):ℝ:=
  (d:ℝ)*(t-ρ)*(D_rho ρ t)^(-((d:ℝ)/2)-1)

lemma sphereD_hasDeriv (ρ t:ℝ):
    HasDerivAt (fun r=>D_rho r t) (2*(ρ-t)) ρ := by
  unfold D_rho
  convert ((hasDerivAt_const ρ (1:ℝ)).sub (((hasDerivAt_id ρ).const_mul 2).mul_const t)).add
    (hasDerivAt_pow 2 ρ) using 1 <;> first | (funext r; simp [Pi.add_apply,Pi.sub_apply,id] <;> ring) | (simp <;> ring)

lemma spherePotential_hasDeriv (d:ℕ) {ρ t:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (ht:|t|≤1):
    HasDerivAt (fun r=>spherePotentialScalar d r t) (spherePotentialDr d ρ t) ρ := by
  unfold spherePotentialScalar spherePotentialDr
  have h:= (sphereD_hasDeriv ρ t).rpow_const (p:=-((d:ℝ)-1)/2)
    (Or.inl (D_rho_pos hρ hρ1 ht).ne')
  rw [show -((d:ℝ)-1)/2-1= -((d:ℝ)+1)/2 by ring] at h
  convert h using 1 <;> ring

lemma sphereInverseMass_hasDeriv (d:ℕ) {ρ t:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (ht:|t|≤1):
    HasDerivAt (fun r=>sphereInverseMass d r t) (sphereInverseMassDr d ρ t) ρ := by
  unfold sphereInverseMass sphereInverseMassDr
  have h:= (sphereD_hasDeriv ρ t).rpow_const (p:=-((d:ℝ)/2))
    (Or.inl (D_rho_pos hρ hρ1 ht).ne')
  convert h using 1 <;> ring

lemma sphereZonalPower_contOn {d:ℕ} {a b:ℝ} (ha:0≤a) (hb:b<1) (p:ℝ) (v:UnitSphere d):
    ContinuousOn (fun z:ℝ×UnitSphere d=>(D_rho z.1 ⟪z.2.1,v.1⟫_ℝ)^p) (Icc a b ×ˢ univ) := by
  have hD:Continuous (fun z:ℝ×UnitSphere d=>D_rho z.1 ⟪z.2.1,v.1⟫_ℝ):=by unfold D_rho;fun_prop
  exact hD.continuousOn.rpow_const (fun z hz=>Or.inl (D_rho_pos (ha.trans hz.1.1)
    (hz.1.2.trans_lt hb) (sphereInner_abs_le _ _)).ne')

lemma spherePotentialIntegral_hasDeriv {d:ℕ} (hd:0<d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    {f:UnitSphere d→ℝ} (hf:Continuous f) (v:UnitSphere d):
    HasDerivAt (fun r=>∫ u:UnitSphere d,f u*spherePotentialScalar d r ⟪u.1,v.1⟫_ℝ ∂sphereProb d)
    (∫ u:UnitSphere d,f u*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d) ρ := by
  have ha:ρ/2<ρ:=by linarith
  have hb:ρ<(1+ρ)/2:=by linarith
  apply sphereParam_hasDeriv hd ha hb
  · exact (hf.comp continuous_snd).continuousOn.mul (sphereZonalPower_contOn (by linarith) (by linarith) _ v)
  · unfold spherePotentialDr
    exact (hf.comp continuous_snd).continuousOn.mul
      ((continuous_const.mul (((continuous_subtype_val.comp continuous_snd).inner continuous_const).sub continuous_fst)).continuousOn.mul
        (sphereZonalPower_contOn (by linarith) (by linarith) _ v))
  · intro r hr u
    exact (spherePotential_hasDeriv d (by linarith [hr.1]) (by linarith [hr.2])
      (sphereInner_abs_le u v)).const_mul (f u)

lemma sphereInverseMassIntegral_hasDeriv {d:ℕ} (hd:0<d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    HasDerivAt (fun r=>∫ u:UnitSphere d,sphereInverseMass d r ⟪u.1,v.1⟫_ℝ ∂sphereProb d)
    (∫ u:UnitSphere d,sphereInverseMassDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d) ρ := by
  have ha:ρ/2<ρ:=by linarith
  have hb:ρ<(1+ρ)/2:=by linarith
  apply sphereParam_hasDeriv hd ha hb
  · exact sphereZonalPower_contOn (by linarith) (by linarith) _ v
  · unfold sphereInverseMassDr
    exact (continuous_const.mul (((continuous_subtype_val.comp continuous_snd).inner continuous_const).sub continuous_fst)).continuousOn.mul
      (sphereZonalPower_contOn (by linarith) (by linarith) _ v)
  · intro r hr u
    exact sphereInverseMass_hasDeriv d (by linarith [hr.1]) (by linarith [hr.2]) (sphereInner_abs_le u v)

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end
