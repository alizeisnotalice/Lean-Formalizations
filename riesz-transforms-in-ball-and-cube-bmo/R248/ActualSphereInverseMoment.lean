module

public import R248.ActualSphereGreenRegular
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import R248.ActualCubeLowerLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! ## R248.ActualSphereParamIntegral -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric Filter
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereParamIntegral_cont {d:ℕ} {G:ℝ×UnitSphere d→ℝ} (hG:Continuous G):
    Continuous (fun r:ℝ=>∫ u:UnitSphere d,G (r,u) ∂sphereSurface d) := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  apply continuous_iff_continuousAt.mpr
  intro r
  let K:Set (ℝ×UnitSphere d):=Icc (r-1) (r+1) ×ˢ univ
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_univ
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hG.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
  · exact Eventually.of_forall (fun r=> (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · filter_upwards [Icc_mem_nhds (by linarith: r-1< r) (by linarith : r< r+1)] with s hs
    exact Eventually.of_forall (fun u=>hM (s,u) ⟨hs,mem_univ _⟩)
  · exact integrable_const _
  · exact Eventually.of_forall (fun u=> (hG.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)

lemma sphere_integrable_cont {d:ℕ} {f:UnitSphere d→ℝ} (hf:Continuous f):
    Integrable f (sphereSurface d) := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma sphereAngular_scalar_cont {d:ℕ} {F:Space d→ℝ} (hF:Continuous F) (a:Space d):
    Continuous (fun r:ℝ=>∫ u:UnitSphere d,F (a+r • u.1) ∂sphereSurface d) :=
  sphereParamIntegral_cont (G:=fun p=>F (a+p.1 • p.2.1))
    (hF.comp (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))))

lemma sphereAngular_vector_cont {d:ℕ} {F:Space d→Space d} (hF:Continuous F) (a:Space d):
    Continuous (fun r:ℝ=>∫ u:UnitSphere d,⟪u.1,F (a+r • u.1)⟫_ℝ ∂sphereSurface d) :=
  sphereParamIntegral_cont (G:=fun p=>⟪p.2.1,F (a+p.1 • p.2.1)⟫_ℝ)
    ((continuous_subtype_val.comp continuous_snd).inner
      (hF.comp (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))))

end
end R248.Actual

end

/-! ## R248.ActualSphereGreenInner -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereInner_radial_scaling {d:ℕ} (hd:1≤ d) {δ:ℝ} (hδ:0<δ):
    δ^(d-1)*(δ^2)^((2-(d:ℝ))/2)=δ := by
  rw [←Real.rpow_natCast δ (d-1),←Real.rpow_natCast δ 2,←Real.rpow_mul hδ.le,
    ←Real.rpow_add hδ]
  rw [Nat.cast_sub hd]
  norm_num
  rw [show (d:ℝ)-1+2*((2-(d:ℝ))/2)=1 by ring,Real.rpow_one]

lemma sphereInner_deriv_scaling {d:ℕ} (hd:1≤ d) {δ:ℝ} (hδ:0<δ):
    δ^(d-1)*((δ^2)^((2-(d:ℝ))/2-1)*δ)=1 := by
  calc
    _ = δ^((d-1:ℕ):ℝ)*(δ^(2*((2-(d:ℝ))/2-1))*δ^(1:ℝ)) := by
      rw [Real.rpow_one,Real.rpow_mul hδ.le,Real.rpow_natCast δ (d-1)]
      norm_num
    _ = _ := by
      rw [←Real.rpow_add hδ,←Real.rpow_add hδ,Nat.cast_sub hd]
      norm_num
      rw [show (d:ℝ)+2*((2-(d:ℝ))/2-1)=0 by ring,Real.rpow_zero]

lemma sphereGreenReg_inner_point {d:ℕ} (hd:1≤ d) {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (hδ:0<δ) (u v:UnitSphere d) {H:Space d→ℝ} (hH:ContDiff ℝ 2 H):
    let a:=spherePole ρ v
    let K:=sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1)
    let x:=a+δ • u.1
    δ^(d-1)*⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) x⟫_ℝ =
      (2-(d:ℝ))*H x-δ*fderiv ℝ H x u.1-
      ρ^(2-(d:ℝ))*δ^(d-1)*⟪u.1,sphereGreenField H K x⟫_ℝ := by
  dsimp only
  let a:=spherePole ρ v
  let K:=sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1)
  let x:=a+δ • u.1
  let p:ℝ:=2-(d:ℝ)
  have hx:x-a=δ • u.1:=by simp [x]
  have hn:‖x-a‖=δ := by rw [hx,norm_smul,Real.norm_eq_abs,abs_of_pos hδ,sphere_unit_norm,mul_one]
  have hne:x≠a := by
    intro h
    rw [h,sub_self,norm_zero] at hn
    linarith
  have hK:=sphereRegPower_contDiff (sphereKelvinPole ρ v) p
    (sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)) 2
  have he:sphereGreenReg ρ δ v =ᶠ[𝓝 x] fun y=>sphereRadialPower a p y-ρ^p*K y := by
    filter_upwards [sphereRegPower_eq_nhds p hδ (a:=a) (x:=x) (by rw [hn];linarith)] with y hy
    simp [sphereGreenReg,a,p,K,hy]
  change δ^(d-1)*⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) x⟫_ℝ =
    p*H x-δ*fderiv ℝ H x u.1-ρ^p*δ^(d-1)*⟪u.1,sphereGreenField H K x⟫_ℝ
  rw [sphereGreenField_flux,sphereGreenField_flux,he.eq_of_nhds,he.fderiv_eq]
  have hF: HasFDerivAt (fun y=>sphereRadialPower a p y-ρ^p*K y)
      (fderiv ℝ (sphereRadialPower a p) x-ρ^p • fderiv ℝ K x) x :=
    ((sphereRadialPower_contDiffAt hne p 1).differentiableAt (by norm_num)).hasFDerivAt.sub
      ((hK.differentiable (by norm_num) x).hasFDerivAt.const_mul _)
  rw [hF.fderiv]
  simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  rw [sphereRadialPower_partial_inner hne,hn,hx,real_inner_smul_left,real_inner_self_eq_norm_sq,
    sphere_unit_norm u,one_pow,mul_one]
  unfold sphereRadialPower
  rw [hn]
  have h1:=sphereInner_radial_scaling hd hδ
  have h2:=sphereInner_deriv_scaling hd hδ
  change δ^(d-1)*(H x*(p*(δ^2)^(p/2-1)*δ-ρ^p*fderiv ℝ K x u.1)-
    ((δ^2)^(p/2)-ρ^p*K x)*fderiv ℝ H x u.1) =
    p*H x-δ*fderiv ℝ H x u.1-ρ^p*δ^(d-1)*(H x*fderiv ℝ K x u.1-K x*fderiv ℝ H x u.1)
  calc
    _ = p*H x*(δ^(d-1)*((δ^2)^(p/2-1)*δ))-
      (δ^(d-1)*(δ^2)^(p/2))*fderiv ℝ H x u.1-
      ρ^p*δ^(d-1)*(H x*fderiv ℝ K x u.1-K x*fderiv ℝ H x u.1) := by ring
    _ = _ := by rw [h1,h2,mul_one]

lemma sphereGreenReg_inner_integral {d:ℕ} (hd:1≤ d) {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (hδ:0<δ) (v:UnitSphere d) {H:Space d→ℝ} (hH:ContDiff ℝ 2 H):
    let a:=spherePole ρ v
    let K:=sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1)
    δ^(d-1)*(∫ u:UnitSphere d,⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) (a+δ • u.1)⟫_ℝ ∂sphereSurface d) =
      (2-(d:ℝ))*(∫ u:UnitSphere d,H (a+δ • u.1) ∂sphereSurface d)-
      δ*(∫ u:UnitSphere d,⟪u.1,sphereGradient H (a+δ • u.1)⟫_ℝ ∂sphereSurface d)-
      ρ^(2-(d:ℝ))*δ^(d-1)*(∫ u:UnitSphere d,⟪u.1,sphereGreenField H K (a+δ • u.1)⟫_ℝ ∂sphereSurface d) := by
  dsimp only
  let a:=spherePole ρ v
  let K:=sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1)
  have hK:=sphereRegPower_contDiff (sphereKelvinPole ρ v) (2-(d:ℝ))
    (sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)) 2
  have hG:Continuous (sphereGradient H) :=
    continuous_iff_continuousAt.mpr (fun _=>(sphereGradient_contDiffAt hH.contDiffAt (show 1+1≤(2:WithTop ℕ∞) by norm_num)).continuousAt)
  have hF:Continuous (sphereGreenField H K) :=
    continuous_iff_continuousAt.mpr (fun _=>(sphereGreenField_contDiffAt hH.contDiffAt hK.contDiffAt).continuousAt)
  let z : UnitSphere d→Space d:=fun u=>a+δ • u.1
  have hz:Continuous z := by
    change Continuous ((fun _ : UnitSphere d=>a) + δ • (Subtype.val : UnitSphere d→Space d))
    exact continuous_const.add (continuous_subtypeVal.const_smul δ)
  have h1:Continuous (fun u:UnitSphere d=>H (z u)):=hH.continuous.comp hz
  have h2:Continuous (fun u:UnitSphere d=>⟪u.1,sphereGradient H (z u)⟫_ℝ):=
    continuous_subtype_val.inner (hG.comp hz)
  have h3:Continuous (fun u:UnitSphere d=>⟪u.1,sphereGreenField H K (z u)⟫_ℝ):=
    continuous_subtype_val.inner (hF.comp hz)
  simp_rw [←integral_const_mul]
  have I1 : Integrable (fun u : UnitSphere d => (2-(d:ℝ))*H (z u)) (sphereSurface d) := by
    change Integrable ((fun _ : UnitSphere d => 2-(d:ℝ)) * fun u => H (z u)) _
    exact sphere_integrable_cont (continuous_const.mul h1)
  have I2 : Integrable (fun u : UnitSphere d => δ*⟪u.1,sphereGradient H (z u)⟫_ℝ) (sphereSurface d) := by
    change Integrable ((fun _ : UnitSphere d=>δ) * fun u=>⟪u.1,sphereGradient H (z u)⟫_ℝ) _
    exact sphere_integrable_cont (continuous_const.mul h2)
  have I3 : Integrable (fun u : UnitSphere d => ρ^(2-(d:ℝ))*δ^(d-1)*⟪u.1,sphereGreenField H K (z u)⟫_ℝ) (sphereSurface d) := by
    change Integrable ((fun _ : UnitSphere d=>ρ^(2-(d:ℝ))*δ^(d-1)) * fun u=>⟪u.1,sphereGreenField H K (z u)⟫_ℝ) _
    exact sphere_integrable_cont (continuous_const.mul h3)
  change (∫ u : UnitSphere d, δ^(d-1)*⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) (z u)⟫_ℝ ∂sphereSurface d) =
    (∫ u : UnitSphere d, (2-(d:ℝ))*H (z u) ∂sphereSurface d) -
    (∫ u : UnitSphere d, δ*⟪u.1,sphereGradient H (z u)⟫_ℝ ∂sphereSurface d) -
    (∫ u : UnitSphere d, ρ^(2-(d:ℝ))*δ^(d-1)*⟪u.1,sphereGreenField H K (z u)⟫_ℝ ∂sphereSurface d)
  rw [←integral_sub I1 I2]
  have I12 : Integrable (fun u : UnitSphere d => (2-(d:ℝ))*H (z u) - δ*⟪u.1,sphereGradient H (z u)⟫_ℝ) (sphereSurface d) := I1.sub I2
  rw [←integral_sub I12 I3]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have hp:=sphereGreenReg_inner_point hd hρ hρ1 hδ u v hH
  dsimp only at hp
  rw [sphere_fderiv_inner,real_inner_comm u.1 (sphereGradient H _)] at hp
  exact hp

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSpherePoisson -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

/-- The classical Poisson integral on the actual Euclidean sphere reproduces
genuine everywhere C² harmonic functions. The proof derives Green's identity
by actual volume integration and a smooth inner-pole cutoff; no reproduction
or spectral hypothesis is passed as an assumption. -/
theorem spherePoisson_reproduces_pos {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d) {H:Space d→ℝ} (hH:ContDiff ℝ 2 H)
    (hHL:∀ x,sphereLaplacian H x=0):
    (∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=
      H (spherePole ρ v) := by
  let a:=spherePole ρ v
  let p:ℝ:=2-(d:ℝ)
  let K:=sphereRegPower (sphereKelvinPole ρ v) p (ρ⁻¹-1)
  let δ (n:ℕ):ℝ:=((1-ρ)/2)*fluxEps n
  have hδ0:∀ n,0<δ n:=fun n=>mul_pos (by linarith) (fluxEps_pos n)
  have hδ1:∀ n,δ n<1-ρ:=by
    intro n
    have h:=mul_le_mul_of_nonneg_left (fluxEps_le_one n) (by linarith:0≤(1-ρ)/2)
    simp only [mul_one] at h
    dsimp [δ]
    linarith
  have hδt:Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_const_nhds.mul fluxEps_tendsto : 
      Tendsto (fun n=>((1-ρ)/2)*fluxEps n) atTop (𝓝 (((1-ρ)/2)*0)))
  have hK:=sphereRegPower_contDiff (sphereKelvinPole ρ v) p
    (sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)) 2
  have hG:Continuous (sphereGradient H) :=
    continuous_iff_continuousAt.mpr (fun _=>(sphereGradient_contDiffAt hH.contDiffAt
      (show 1+1≤(2:WithTop ℕ∞) by norm_num)).continuousAt)
  have hF:Continuous (sphereGreenField H K) :=
    continuous_iff_continuousAt.mpr (fun _=>(sphereGreenField_contDiffAt hH.contDiffAt hK.contDiffAt).continuousAt)
  let A (r:ℝ):ℝ:=∫ u:UnitSphere d,H (a+r • u.1) ∂sphereSurface d
  let B (r:ℝ):ℝ:=∫ u:UnitSphere d,⟪u.1,sphereGradient H (a+r • u.1)⟫_ℝ ∂sphereSurface d
  let C (r:ℝ):ℝ:=∫ u:UnitSphere d,⟪u.1,sphereGreenField H K (a+r • u.1)⟫_ℝ ∂sphereSurface d
  have hA:Continuous A:=sphereAngular_scalar_cont hH.continuous a
  have hB:Continuous B:=sphereAngular_vector_cont hG a
  have hC:Continuous C:=sphereAngular_vector_cont hF a
  have hT:Tendsto (fun n=>p*A (δ n)-δ n*B (δ n)-ρ^p*(δ n)^(d-1)*C (δ n))
      atTop (𝓝 (p*(H a*sphereArea d))) := by
    have hA0 : A 0=H a*sphereArea d:=by
      unfold A sphereArea
      simp only [zero_smul,add_zero,integral_const,smul_eq_mul]
      ring
    have hpow:Tendsto (fun n=>(δ n)^(d-1)) atTop (𝓝 0):=by
      have h:=hδt.pow (d-1)
      rw [zero_pow (by omega:d-1≠0)] at h
      exact h
    have ht:=(((tendsto_const_nhds : Tendsto (fun _:ℕ=>p) atTop (𝓝 p)).mul (hA.continuousAt.tendsto.comp hδt)).sub
      (hδt.mul (hB.continuousAt.tendsto.comp hδt))).sub
      (((tendsto_const_nhds : Tendsto (fun _:ℕ=>ρ^p) atTop (𝓝 (ρ^p))).mul hpow).mul (hC.continuousAt.tendsto.comp hδt))
    have he : p * A 0 - 0 * B 0 - ρ ^ p * 0 * C 0 = p * (H a*sphereArea d):=by rw [hA0];ring
    rw [he] at ht
    exact ht
  have heq:∀ n,p*(∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereSurface d) =
      p*A (δ n)-δ n*B (δ n)-ρ^p*(δ n)^(d-1)*C (δ n) := by
    intro n
    rw [sphereGreenReg_nested_flux (by omega) hρ hρ1 (hδ0 n) (hδ1 n) v hH hHL]
    exact sphereGreenReg_inner_integral (by omega) hρ hρ1 (hδ0 n) v hH
  have hm : p*(∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereSurface d) =
      p*(H a*sphereArea d) :=
    tendsto_nhds_unique tendsto_const_nhds (hT.congr (fun n=>(heq n).symm))
  have hp:p≠0:=by
    have h:(3:ℝ)≤ d:=by exact_mod_cast hd
    dsimp [p];linarith
  rw [sphereSurface_integral_eq (by omega)] at hm
  have ha0:0< sphereArea d:=sphereArea_pos (by omega)
  apply mul_left_cancel₀ (mul_ne_zero hp ha0.ne')
  calc
    _ = p*(sphereArea d*(∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)):=by ring
    _ = p*(H a*sphereArea d):=hm
    _ = _ := by ring

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereHomogeneous -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

/-- Genuine homogeneous smooth functions on the Euclidean vector space.
Only differentiability and actual scaling law are required; no spectral data
are fields of this predicate. In particular homogeneous polynomials qualify. -/
structure SphereHom {d:ℕ} (n:ℕ) (f:Space d→ℝ):Prop where
  smooth : ContDiff ℝ ⊤ f
  scale : ∀ r:ℝ,0< r→∀ x:Space d,f (r • x)=r^n*f x

def SphereHarmonic {d:ℕ} (n:ℕ) (f:Space d→ℝ):Prop :=
  SphereHom n f ∧ ∀ x,sphereLaplacian f x=0

lemma sphereHom_zero {d:ℕ} (n:ℕ):SphereHom n (fun _:Space d=>0) :=
  ⟨contDiff_const,by simp⟩
lemma sphereHom_add {d n:ℕ} {f g:Space d→ℝ} (hf:SphereHom n f) (hg:SphereHom n g):
    SphereHom n (fun x=>f x+g x) :=
  ⟨hf.smooth.add hg.smooth,by intro r hr x;simp only [hf.scale r hr,hg.scale r hr];ring⟩
lemma sphereHom_sub {d n:ℕ} {f g:Space d→ℝ} (hf:SphereHom n f) (hg:SphereHom n g):
    SphereHom n (fun x=>f x-g x) :=
  ⟨hf.smooth.sub hg.smooth,by intro r hr x;simp only [hf.scale r hr,hg.scale r hr];ring⟩
lemma sphereHom_mul {d m n:ℕ} {f g:Space d→ℝ} (hf:SphereHom m f) (hg:SphereHom n g):
    SphereHom (m+n) (fun x=>f x*g x) :=
  ⟨hf.smooth.mul hg.smooth,by intro r hr x;simp only [hf.scale r hr,hg.scale r hr,pow_add];ring⟩
lemma sphereHom_const_mul {d n:ℕ} {f:Space d→ℝ} (hf:SphereHom n f) (c:ℝ):
    SphereHom n (fun x=>c*f x) :=
  ⟨contDiff_const.mul hf.smooth,by intro r hr x;simp only [hf.scale r hr];ring⟩
lemma sphereHom_const {d:ℕ} (c:ℝ):SphereHom 0 (fun _:Space d=>c) :=
  ⟨contDiff_const,by simp⟩
lemma sphereHom_coord {d:ℕ} (i:Fin d):SphereHom 1 (fun x:Space d=>x i) :=
  ⟨sphere_coord_proj_contDiff i,by simp⟩

lemma sphereHom_partial {d n:ℕ} {f:Space d→ℝ} (hf:SphereHom (n+1) f) (i:Fin d):
    SphereHom n (spherePartial f i) := by
  refine ⟨spherePartial_contDiff hf.smooth i,?_⟩
  intro r hr x
  have hDiff (y:Space d):DifferentiableAt ℝ f y:=hf.smooth.differentiable (by simp) y
  have he:(fun y:Space d=>f (r • y))=(fun y:Space d=>r^(n+1)*f y):=funext (hf.scale r hr)
  have hL:=((hDiff (r • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)).fderiv
  have hR:=((hDiff x).hasFDerivAt.const_mul (r^(n+1))).fderiv
  change fderiv ℝ (fun y:Space d=>f (r • y)) x = _ at hL
  rw [he,hR] at hL
  have h:=congrArg (fun L:Space d→L[ℝ]ℝ=>L (sphereAxis i)) hL
  simp only [_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul] at h
  unfold spherePartial
  have heq : r*(fderiv ℝ f (r • x)) (sphereAxis i)=
      r*(r^n*(fderiv ℝ f x) (sphereAxis i)) := by
    rw [←h,pow_succ]
    ring
  exact mul_left_cancel₀ hr.ne' heq

lemma sphereHom_degree_zero_const {d:ℕ} {f:Space d→ℝ} (hf:SphereHom 0 f) (x:Space d):
    f x=f 0 := by
  have h:Tendsto (fun n:ℕ=>fluxEps n • x) atTop (𝓝 (0:Space d)):=by
    simpa using fluxEps_tendsto.smul (tendsto_const_nhds : Tendsto (fun _:ℕ=>x) atTop (𝓝 x))
  have ht:=hf.smooth.continuous.continuousAt.tendsto.comp h
  have he:∀ n,f (fluxEps n • x)=f x:=by intro n;rw [hf.scale _ (fluxEps_pos n),pow_zero,one_mul]
  exact tendsto_nhds_unique tendsto_const_nhds (ht.congr (fun n=>he n))

lemma sphereHom_Laplacian {d n:ℕ} {f:Space d→ℝ} (hf:SphereHom (n+2) f):
    SphereHom n (sphereLaplacian f) := by
  refine ⟨sphereLaplacian_contDiff hf.smooth,?_⟩
  intro r hr x
  unfold sphereLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (sphereHom_partial (sphereHom_partial (n:=n+1) hf i) i).scale r hr x

lemma sphereLaplacian_const {d:ℕ} (c:ℝ) (x:Space d):sphereLaplacian (fun _=>c) x=0 := by
  unfold sphereLaplacian spherePartial
  simp

lemma sphereHom_degree_zero_harmonic {d:ℕ} {f:Space d→ℝ} (hf:SphereHom 0 f):
    SphereHarmonic 0 f := by
  refine ⟨hf,?_⟩
  have he:f=(fun _=>f 0):=funext (sphereHom_degree_zero_const hf)
  intro x
  rw [he,sphereLaplacian_const]

lemma sphereHom_degree_one_harmonic {d:ℕ} {f:Space d→ℝ} (hf:SphereHom 1 f):
    SphereHarmonic 1 f := by
  refine ⟨hf,?_⟩
  intro x
  unfold sphereLaplacian
  apply Finset.sum_eq_zero
  intro i hi
  have hpi:=sphereHom_degree_zero_const (sphereHom_partial (n:=0) hf i)
  have he:spherePartial f i=(fun _=>spherePartial f i 0):=funext hpi
  rw [he]
  unfold spherePartial
  simp

lemma sphereHom_Euler {d n:ℕ} {f:Space d→ℝ} (hf:SphereHom n f) (x:Space d):
    ⟪sphereGradient f x,x⟫_ℝ=(n:ℝ)*f x := by
  have hDiff:DifferentiableAt ℝ f x:=hf.smooth.differentiable (by simp) x
  have hx:((1:ℝ) • x)=x:=one_smul ℝ x
  have he:(fun t:ℝ=>f (t • x))=ᶠ[𝓝 1] (fun t:ℝ=>t^n*f x):=by
    filter_upwards [Ioi_mem_nhds (a:=0) (b:=1) zero_lt_one] with t ht
    exact hf.scale t ht x
  have hL:HasDerivAt (fun t:ℝ=>f (t • x)) ((fderiv ℝ f x) x) 1 := by
    have h:=((hasDerivAt_id (1:ℝ)).smul_const x)
    simp at h
    have hh : HasFDerivAt f (fderiv ℝ f x) ((1:ℝ) • x) := by rw [hx];exact hDiff.hasFDerivAt
    exact hh.comp_hasDerivAt (1:ℝ) (by simpa only [one_mul] using h)
  have hR : HasDerivAt (fun t:ℝ=>t^n*f x) ((n:ℝ)*f x) 1 := by
    simpa using ((hasDerivAt_pow n (1:ℝ)).mul_const (f x))
  rw [←sphere_fderiv_inner]
  exact hL.unique (hR.congr_of_eventuallyEq he)

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSpherePolynomial -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereNormSq_smooth {d:ℕ}:ContDiff ℝ ⊤ (fun x:Space d=>‖x‖^2):=
  contDiff_norm_sq ℝ
lemma sphereNormSq_hom {d:ℕ}:SphereHom 2 (fun x:Space d=>‖x‖^2) := by
  refine ⟨sphereNormSq_smooth,?_⟩
  intro r hr x
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow]
lemma sphereNormSq_partial {d:ℕ} (i:Fin d) (x:Space d):
    spherePartial (fun x:Space d=>‖x‖^2) i x=2*x i := by
  simpa using spherePartial_normSq_shift (0:Space d) x i
lemma sphereNormSq_laplacian {d:ℕ} (x:Space d):
    sphereLaplacian (fun x:Space d=>‖x‖^2) x=2*(d:ℝ) := by
  unfold sphereLaplacian
  have he:(∀ i:Fin d,spherePartial (fun x:Space d=>‖x‖^2) i=(fun x:Space d=>2*x i)):=by
    intro i;funext x;exact sphereNormSq_partial i x
  have he2 (i:Fin d):spherePartial (fun y:Space d=>2*y i) i x=2:=by
    rw [spherePartial_const_mul (sphere_coord_proj_differentiable i x),spherePartial_coord,if_pos rfl,mul_one]
  simp_rw [he,he2]
  simp [mul_comm]

lemma sphereRadialNat_smooth {d:ℕ} (k:ℕ):ContDiff ℝ ⊤ (fun x:Space d=>(‖x‖^2)^k):=
  sphereNormSq_smooth.pow k
lemma sphereRadialNat_hom {d:ℕ} (k:ℕ):SphereHom (2*k) (fun x:Space d=>(‖x‖^2)^k) := by
  refine ⟨sphereRadialNat_smooth k,?_⟩
  intro r hr x
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,mul_pow,pow_mul]

lemma sphereRadialNat_partial_succ {d:ℕ} (k:ℕ) (i:Fin d) (x:Space d):
    spherePartial (fun x:Space d=>(‖x‖^2)^(k+1)) i x =
      2*((k+1:ℕ):ℝ)*(‖x‖^2)^k*x i := by
  unfold spherePartial
  have H:=((hasDerivAt_pow (k+1) (‖x‖^2)).hasFDerivAt.comp x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt)
  change HasFDerivAt (fun y:Space d=>(‖y‖^2)^(k+1)) _ x at H
  rw [H.fderiv]
  simp only [Nat.add_sub_cancel,_root_.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,_root_.smul_apply,smul_eq_mul,innerSL_apply_apply,_root_.one_apply_eq_self]
  rw [sphereAxis_inner]
  simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  ring

lemma sphereLaplacian_product {d:ℕ} {f g:Space d→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g)
    (x:Space d):sphereLaplacian (fun y=>f y*g y) x =
    sphereLaplacian f x*g x + 2*⟪sphereGradient f x,sphereGradient g x⟫_ℝ +
      f x*sphereLaplacian g x := by
  unfold sphereLaplacian
  rw [Finset.sum_mul,PiLp.inner_apply,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he:spherePartial (fun y=>f y*g y) i=(fun y=>spherePartial f i y*g y+f y*spherePartial g i y) :=
    funext (fun y=>spherePartial_mul (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y) i)
  have hfp:= (spherePartial_contDiff_of_two hf i).differentiable (by norm_num) x
  have hgp:= (spherePartial_contDiff_of_two hg i).differentiable (by norm_num) x
  have hfd:=hf.differentiable (by norm_num) x
  have hgd:=hg.differentiable (by norm_num) x
  rw [he]
  have hadd:=spherePartial_add (f:=fun y=>spherePartial f i y*g y)
    (g:=fun y=>f y*spherePartial g i y) (hfp.mul hgd) (hfd.mul hgp) i
  rw [hadd,spherePartial_mul hfp hgd,spherePartial_mul hfd hgp]
  rw [sphereGradient_apply,sphereGradient_apply,RCLike.inner_apply]
  simp only [RCLike.conj_to_real,mul_comm]
  ring

lemma sphereRadialNat_laplacian_succ {d:ℕ} (k:ℕ) (x:Space d):
    sphereLaplacian (fun x:Space d=>(‖x‖^2)^(k+1)) x =
      2*((k+1:ℕ):ℝ)*(2*(k:ℝ)+(d:ℝ))*(‖x‖^2)^k := by
  induction k with
  | zero=>simpa using sphereNormSq_laplacian x
  | succ k ih=>
    have he:(fun x:Space d=>(‖x‖^2)^(k+1+1))=(fun x:Space d=>(‖x‖^2)^(k+1)*‖x‖^2):=by funext x;rw [pow_succ]
    rw [he,sphereLaplacian_product (sphereRadialNat_smooth (k+1) |>.of_le (by simp))
      (sphereNormSq_smooth.of_le (by simp)),ih,sphereNormSq_laplacian]
    have hgrad: sphereGradient (fun x:Space d=>(‖x‖^2)^(k+1)) x =
        (2*((k+1:ℕ):ℝ)*(‖x‖^2)^k) • x := by
      apply PiLp.ext
      intro i
      rw [sphereGradient_apply,sphereRadialNat_partial_succ]
      rfl
    have hgrad2: sphereGradient (fun x:Space d=>‖x‖^2) x=(2:ℝ) • x := by
      apply PiLp.ext
      intro i
      rw [sphereGradient_apply,sphereNormSq_partial]
      rfl
    rw [hgrad,hgrad2,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    simp only [Nat.cast_succ,pow_succ (‖x‖^2) k]
    ring

lemma sphereHarmonic_radial_laplacian {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f)
    (k:ℕ) (x:Space d):
    sphereLaplacian (fun y=>(‖y‖^2)^(k+1)*f y) x=
      (2*((k+1:ℕ):ℝ)*(2*(k:ℝ)+2*(l:ℝ)+(d:ℝ)))*((‖x‖^2)^k*f x) := by
  rw [sphereLaplacian_product (sphereRadialNat_smooth (k+1) |>.of_le (by simp))
    (hf.1.smooth.of_le (by simp)),hf.2 x,sphereRadialNat_laplacian_succ]
  have hgrad: sphereGradient (fun x:Space d=>(‖x‖^2)^(k+1)) x =
      (2*((k+1:ℕ):ℝ)*(‖x‖^2)^k) • x := by
    apply PiLp.ext
    intro i
    rw [sphereGradient_apply,sphereRadialNat_partial_succ]
    rfl
  rw [hgrad,real_inner_smul_left,real_inner_comm (sphereGradient f x) x,sphereHom_Euler hf.1]
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereHarmonicDecomp -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

/-- Finite actual sums of radial powers times homogeneous harmonic functions. -/
inductive SphereRadialSum (d n:ℕ): (Space d→ℝ)→Prop
  | zero : SphereRadialSum d n (fun _=>0)
  | add {f g} : SphereRadialSum d n f → SphereRadialSum d n g →
      SphereRadialSum d n (fun x=>f x+g x)
  | term {l k:ℕ} {f:Space d→ℝ} : l+2*k=n → SphereHarmonic l f →
      SphereRadialSum d n (fun x=>(‖x‖^2)^k*f x)

lemma SphereRadialSum.hom {d n:ℕ} {f:Space d→ℝ} (hf:SphereRadialSum d n f):SphereHom n f := by
  induction hf with
  | zero=>exact sphereHom_zero n
  | add _ _ h1 h2=>exact sphereHom_add h1 h2
  | @term l k f he hh=>
    have H:=sphereHom_mul (sphereRadialNat_hom (d:=d) k) hh.1
    rw [Nat.add_comm,he] at H
    exact H

lemma sphereHarmonic_const_mul {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f) (c:ℝ):
    SphereHarmonic l (fun x=>c*f x) := by
  refine ⟨sphereHom_const_mul hf.1 c,?_⟩
  intro x
  rw [sphereLaplacian_const_mul (hf.1.smooth.of_le (by simp)),hf.2 x,mul_zero]

lemma sphereRadialSum_harmonic {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f):
    SphereRadialSum d l f := by
  have h:=SphereRadialSum.term (d:=d) (n:=l) (k:=0) (by simp) hf
  simpa using h

lemma sphereRadialSum_lift {d n:ℕ} (hd:0< d) {f:Space d→ℝ} (hf:SphereRadialSum d n f):
    ∃ g:Space d→ℝ,SphereRadialSum d (n+2) g ∧ ∀ x,sphereLaplacian g x=f x := by
  induction hf with
  | zero=>exact ⟨fun _=>0,SphereRadialSum.zero,sphereLaplacian_const 0⟩
  | add _ _ h1 h2=>
    obtain ⟨u,hu,hue⟩:=h1
    obtain ⟨v,hv,hve⟩:=h2
    refine ⟨fun x=>u x+v x,SphereRadialSum.add hu hv,?_⟩
    intro x
    rw [sphereLaplacian_add (hu.hom.smooth.of_le (by simp)) (hv.hom.smooth.of_le (by simp)),hue x,hve x]
  | @term l k f he hh=>
    let c:ℝ:=2*((k+1:ℕ):ℝ)*(2*(k:ℝ)+2*(l:ℝ)+(d:ℝ))
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    have hc:0< c:=by unfold c;positivity
    let F:Space d→ℝ:=fun x=>c⁻¹*f x
    have hF:SphereHarmonic l F:=sphereHarmonic_const_mul hh _
    refine ⟨fun x=>(‖x‖^2)^(k+1)*F x,SphereRadialSum.term (by omega) hF,?_⟩
    intro x
    rw [sphereHarmonic_radial_laplacian hF]
    change c*((‖x‖^2)^k*(c⁻¹*f x))=(‖x‖^2)^k*f x
    field_simp [hc.ne']

/-- Genuine harmonic decomposition for every actual analytic homogeneous
function. This is proved by Laplacian induction, rather than postulating a
spherical harmonic basis or its existence. -/
theorem sphereHom_radial_decomp {d:ℕ} (hd:0< d) (n:ℕ) {f:Space d→ℝ} (hf:SphereHom n f):
    SphereRadialSum d n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n IH=>
    rcases n with _|n
    · exact sphereRadialSum_harmonic (sphereHom_degree_zero_harmonic hf)
    rcases n with _|n
    · exact sphereRadialSum_harmonic (sphereHom_degree_one_harmonic hf)
    · have hL:SphereHom n (sphereLaplacian f):=sphereHom_Laplacian hf
      have hs:SphereRadialSum d n (sphereLaplacian f):=IH n (by omega) hL
      obtain ⟨g,hg,hge⟩:=sphereRadialSum_lift hd hs
      have hdiff:SphereHarmonic (n+2) (fun x=>f x-g x) := by
        refine ⟨sphereHom_sub hf hg.hom,?_⟩
        intro x
        rw [sphereLaplacian_sub (hf.smooth.of_le (by simp)) (hg.hom.smooth.of_le (by simp)),hge x,sub_self]
      have h:=SphereRadialSum.add (sphereRadialSum_harmonic hdiff) hg
      have he:(fun x=>f x-g x+g x)=f:=by funext x;ring
      rwa [he] at h

/-- The restriction of a finite radial-harmonic sum is a finite sum of genuine
harmonic restrictions of various degrees. This inductive representation
retains the whole polynomial, without picking an orthonormal basis. -/
inductive SphereHarmSum (d:ℕ): (UnitSphere d→ℝ)→Prop
  | zero : SphereHarmSum d (fun _=>0)
  | add {f g} : SphereHarmSum d f → SphereHarmSum d g → SphereHarmSum d (fun u=>f u+g u)
  | term (l:ℕ) {f:Space d→ℝ}:SphereHarmonic l f → SphereHarmSum d (fun u=>f u.1)

lemma SphereRadialSum.restrict {d n:ℕ} {f:Space d→ℝ} (hf:SphereRadialSum d n f):
    SphereHarmSum d (fun u=>f u.1) := by
  induction hf with
  | zero=>exact SphereHarmSum.zero
  | add _ _ h1 h2=>exact SphereHarmSum.add h1 h2
  | @term l k f he hh=>
    simpa only [sphere_unit_norm,one_pow,one_mul] using (SphereHarmSum.term l hh)

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereHarmonicEnergy -/

@[expose] public section
namespace R248.Actual
open Set Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereHom_ball_polar {d n:ℕ} (hd:0< d) {f:Space d→ℝ} (hf:SphereHom n f):
    (∫ x in ball (0:Space d) 1,f x)=
      (∫ u:UnitSphere d,f u.1 ∂sphereSurface d)/((d:ℝ)+n) := by
  have hi:IntegrableOn f (ball (0:Space d) 1) :=
    (hf.smooth.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0:Space d) 1)).mono_set ball_subset_closedBall
  rw [←integral_indicator measurableSet_ball,
    sphere_polar_integral_radial_first hd ((integrable_indicator_iff measurableSet_ball).mpr hi)]
  let A:=∫ u:UnitSphere d,f u.1 ∂sphereSurface d
  have he:∀ r∈Ioi (0:ℝ),r^(d-1)*(∫ u:UnitSphere d,(ball (0:Space d) 1).indicator f (r • u.1) ∂sphereSurface d)=
      (Ioo (0:ℝ) 1).indicator (fun r=>r^(d-1+n)*A) r := by
    intro r hr
    have hr0:0< r:=hr
    have hu:∀ u:UnitSphere d, r • u.1 ∈ ball (0:Space d) 1 ↔ r<1:=by
      intro u
      simp [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,sphere_unit_norm]
    by_cases hr1:r<1
    · simp_rw [indicator_of_mem ((hu _).mpr hr1),hf.scale r hr0,integral_const_mul]
      rw [indicator_of_mem (show r∈Set.Ioo (0:ℝ) 1 from ⟨hr0,hr1⟩),pow_add]
      unfold A
      ring
    · have hg:(fun u:UnitSphere d=>(ball (0:Space d) 1).indicator f (r • u.1))=0:=by
        funext u
        exact indicator_of_notMem (fun h=>hr1 ((hu u).mp h)) _
      rw [hg]
      simp [show r∉Set.Ioo (0:ℝ) 1 from fun h=>hr1 h.2]
  rw [setIntegral_congr_fun measurableSet_Ioi he]
  rw [setIntegral_indicator measurableSet_Ioo,show Ioi (0:ℝ) ∩ Ioo 0 1 = Ioo 0 1 from
    inter_eq_right.mpr (fun x hx=>hx.1)]
  rw [integral_mul_const]
  have hI : (∫ r in Ioo (0:ℝ) 1,r^(d-1+n))=1/((d:ℝ)+n) := by
    rw [←MeasureTheory.integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    -- Ioo and Ioc differ by the single endpoint.
    rw [integral_pow]
    have hcast:((d-1+n:ℕ):ℝ)+1=(d:ℝ)+n:=by rw [Nat.cast_add,Nat.cast_sub (by omega)];push_cast;ring
    rw [hcast]
    simp
  rw [hI]
  unfold A
  ring

lemma sphereHarmonic_gradient_cont {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f):
    Continuous (sphereGradient f) :=
  continuous_iff_continuousAt.mpr (fun _=>(sphereGradient_contDiffAt hf.1.smooth.contDiffAt
    (show 1+1≤(⊤:WithTop ℕ∞) by simp)).continuousAt)

lemma sphereHarmonic_gradient_scale {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic (l+1) f)
    {r:ℝ} (hr:0< r) (x:Space d):
    sphereGradient f (r • x)=r^l • sphereGradient f x := by
  apply PiLp.ext
  intro i
  exact (sphereHom_partial hf.1 i).scale r hr x

lemma sphereHarmonic_gradient_zero {d:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic 0 f) (x:Space d):
    sphereGradient f x=0 := by
  have he:f=(fun _=>f 0):=funext (sphereHom_degree_zero_const hf.1)
  rw [he]
  apply PiLp.ext
  intro i
  simp [sphereGradient_apply,spherePartial]

lemma sphereGradient_product_field_div {d:ℕ} {f g:Space d→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g)
    (x:Space d):
    sphereDivergence (fun y=>f y • sphereGradient g y) x =
      ⟪sphereGradient f x,sphereGradient g x⟫_ℝ+f x*sphereLaplacian g x := by
  unfold sphereDivergence sphereLaplacian
  rw [Finset.mul_sum,PiLp.inner_apply,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change spherePartial (fun y=>f y*spherePartial g i y) i x = _
  rw [spherePartial_mul (hf.differentiable (by norm_num) x)
    ((spherePartial_contDiff_of_two hg i).differentiable (by norm_num) x),
    sphereGradient_apply,sphereGradient_apply,RCLike.inner_apply]
  simp [mul_comm]

lemma sphereHarmonic_gradient_contDiff {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f):
    ContDiff ℝ 1 (sphereGradient f) :=
  contDiff_iff_contDiffAt.mpr (fun _=>sphereGradient_contDiffAt hf.1.smooth.contDiffAt (by simp))

/-- Actual Green identity on the genuine unit ball for two harmonic functions. -/
lemma sphereHarmonic_ball_energy {d l m:ℕ} (hd:0< d) {f g:Space d→ℝ}
    (hf:SphereHarmonic l f) (hg:SphereHarmonic m g):
    (∫ x in ball (0:Space d) 1,⟪sphereGradient f x,sphereGradient g x⟫_ℝ)=
      (m:ℝ)*(∫ u:UnitSphere d,f u.1*g u.1 ∂sphereSurface d) := by
  have hF:ContDiff ℝ 1 (fun y=>f y • sphereGradient g y):=
    (hf.1.smooth.of_le (by simp)).smul (sphereHarmonic_gradient_contDiff hg)
  have h:=sphere_ball_flux hd (R:=1) zero_lt_one hF
  have hdiv:∀ x,sphereDivergence (fun y=>f y • sphereGradient g y) x =
      ⟪sphereGradient f x,sphereGradient g x⟫_ℝ := by
    intro x
    rw [sphereGradient_product_field_div (hf.1.smooth.of_le (by simp))
      (hg.1.smooth.of_le (by simp)),hg.2 x,mul_zero,add_zero]
  simp_rw [hdiv,one_pow,one_mul,sphereFluxAngular,one_smul] at h
  rw [h,←integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [real_inner_smul_right,real_inner_comm (sphereGradient g u.1) u.1,sphereHom_Euler hg.1]
  ring

lemma sphereHarmonic_orthogonal {d l m:ℕ} (hd:0< d) (hlm:l≠m) {f g:Space d→ℝ}
    (hf:SphereHarmonic l f) (hg:SphereHarmonic m g):
    (∫ u:UnitSphere d,f u.1*g u.1 ∂sphereSurface d)=0 := by
  have h1:=sphereHarmonic_ball_energy hd hf hg
  have h2:=sphereHarmonic_ball_energy hd hg hf
  simp_rw [real_inner_comm (sphereGradient f _) (sphereGradient g _),mul_comm (g _) (f _)] at h2
  rw [h1] at h2
  have hne : (m:ℝ)-(l:ℝ)≠0:=by exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hlm)
  have H:( (m:ℝ)-(l:ℝ))*(∫ u:UnitSphere d,f u.1*g u.1 ∂sphereSurface d)=0 := by linarith
  exact (mul_eq_zero.mp H).resolve_left hne

def sphereTangentGradient {d:ℕ} (f:Space d→ℝ) (u:UnitSphere d):Space d :=
  sphereGradient f u.1-⟪sphereGradient f u.1,u.1⟫_ℝ • u.1

lemma sphereTangentGradient_pair {d l m:ℕ} {f g:Space d→ℝ}
    (hf:SphereHarmonic l f) (hg:SphereHarmonic m g) (u:UnitSphere d):
    ⟪sphereTangentGradient f u,sphereTangentGradient g u⟫_ℝ =
      ⟪sphereGradient f u.1,sphereGradient g u.1⟫_ℝ-(l:ℝ)*m*(f u.1*g u.1) := by
  unfold sphereTangentGradient
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (sphereGradient g u.1) u.1,real_inner_self_eq_norm_sq,sphere_unit_norm,one_pow]
  simp_rw [sphereHom_Euler hf.1,sphereHom_Euler hg.1]
  ring

lemma sphereHarmonic_gradient_product_hom {d l m:ℕ} {f g:Space d→ℝ}
    (hf:SphereHarmonic (l+1) f) (hg:SphereHarmonic (m+1) g):
    SphereHom (l+m) (fun x=>⟪sphereGradient f x,sphereGradient g x⟫_ℝ) := by
  refine ⟨?_,?_⟩
  · rw [show (fun x=>⟪sphereGradient f x,sphereGradient g x⟫_ℝ)=
      fun x=>∑ i:Fin d,spherePartial f i x*spherePartial g i x by
        funext x
        rw [PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro i hi
        rw [sphereGradient_apply,sphereGradient_apply,RCLike.inner_apply]
        simp [mul_comm]]
    exact ContDiff.sum (fun i hi=>(spherePartial_contDiff hf.1.smooth i).mul (spherePartial_contDiff hg.1.smooth i))
  · intro r hr x
    rw [sphereHarmonic_gradient_scale hf hr,sphereHarmonic_gradient_scale hg hr,
      real_inner_smul_left,real_inner_smul_right,pow_add]
    ring

/-- The true tangent gradients are orthogonal in differing harmonic degrees;
the squared-energy eigenvalue is m(m+d−2). -/
theorem sphereHarmonic_tangent_energy {d l m:ℕ} (hd:2≤ d) {f g:Space d→ℝ}
    (hf:SphereHarmonic l f) (hg:SphereHarmonic m g):
    (∫ u:UnitSphere d,⟪sphereTangentGradient f u,sphereTangentGradient g u⟫_ℝ ∂sphereSurface d)=
      (m:ℝ)*((m:ℝ)+(d:ℝ)-2)*(∫ u:UnitSphere d,f u.1*g u.1 ∂sphereSurface d) := by
  by_cases hl:l=0
  · subst l
    have hgrad:=sphereHarmonic_gradient_zero hf
    simp_rw [sphereTangentGradient,hgrad,inner_zero_left,zero_smul,sub_zero,inner_zero_left,integral_zero]
    by_cases hm:m=0
    · simp [hm]
    · rw [sphereHarmonic_orthogonal (by omega) (Ne.symm hm) hf hg,mul_zero]
  by_cases hm:m=0
  · subst m
    have hgrad:=sphereHarmonic_gradient_zero hg
    simp_rw [sphereTangentGradient,hgrad,inner_zero_left,zero_smul,sub_zero,inner_zero_right,integral_zero,Nat.cast_zero,zero_mul]
  obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hl
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm
  have h1:=sphereHarmonic_ball_energy (by omega) hf hg
  rw [sphereHom_ball_polar (by omega) (sphereHarmonic_gradient_product_hom hf hg)] at h1
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0< d by omega)
  have hpos:0<(d:ℝ)+(l+m:ℕ):=by positivity
  have hh:= (div_eq_iff hpos.ne').mp h1
  simp_rw [sphereTangentGradient_pair hf hg]
  have hA:Integrable (fun u:UnitSphere d=>⟪sphereGradient f u.1,sphereGradient g u.1⟫_ℝ) (sphereSurface d):=
    sphere_integrable_cont ((sphereHarmonic_gradient_cont hf).comp continuous_subtype_val |>.inner
      ((sphereHarmonic_gradient_cont hg).comp continuous_subtype_val))
  have hB:Integrable (fun u:UnitSphere d=>f u.1*g u.1) (sphereSurface d):=
    sphere_integrable_cont ((hf.1.smooth.continuous.comp continuous_subtype_val).mul
      (hg.1.smooth.continuous.comp continuous_subtype_val))
  rw [integral_sub hA (hB.const_mul _),integral_const_mul,hh]
  push_cast
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSpherePoissonMoments -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma spherePoisson_mass {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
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

lemma spherePoisson_first_moment {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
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

lemma sphereZonalQuadratic_harmonic {d:ℕ} (hd:0< d) (v:UnitSphere d):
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
  have h0:∀ u,0< f u:=by
    intro u
    exact R248.SphereBetaAlgebra.D_rho_pos hρ hρ1 (sphereInner_abs_le u v)
  exact continuous_const.div (hF.rpow_const (fun u=>Or.inl (h0 u).ne')) (fun u=>(Real.rpow_pos_of_pos (h0 u) _).ne')

lemma sphereProb_integrable_cont {d:ℕ} (hd:0< d) {f:UnitSphere d→ℝ} (hf:Continuous f):
    Integrable f (sphereProb d) := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI:=sphereProb_probability hd
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma spherePoisson_second_moment {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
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

lemma spherePoisson_variance {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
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

/-! ## R248.ActualSphereHarmonicDensity -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology
noncomputable section

/-- Actual finite sum of globally smooth homogeneous functions. -/
inductive SphereHomSum (d:ℕ):(Space d→ℝ)→Prop
  | zero : SphereHomSum d (fun _=>0)
  | add {f g}:SphereHomSum d f→SphereHomSum d g→SphereHomSum d (fun x=>f x+g x)
  | term (n:ℕ) {f}:SphereHom n f → SphereHomSum d f

lemma SphereHomSum.smooth {d:ℕ} {f:Space d→ℝ} (hf:SphereHomSum d f):
    ContDiff ℝ ⊤ f := by
  induction hf with
  | zero=>exact contDiff_const
  | add _ _ h1 h2=>exact h1.add h2
  | term _ h=>exact h.smooth
lemma SphereHomSum.term_mul {d n:ℕ} {f g:Space d→ℝ} (hf:SphereHom n f)
    (hg:SphereHomSum d g):SphereHomSum d (fun x=>f x*g x) := by
  induction hg with
  | zero=>simpa using (SphereHomSum.zero (d:=d))
  | @add g h hg hh h1 h2=>
    simpa only [mul_add] using SphereHomSum.add h1 h2
  | term m hg=>exact SphereHomSum.term (n+m) (sphereHom_mul hf hg)
lemma SphereHomSum.mul {d:ℕ} {f g:Space d→ℝ} (hf:SphereHomSum d f)
    (hg:SphereHomSum d g):SphereHomSum d (fun x=>f x*g x) := by
  induction hf with
  | zero=>simpa using (SphereHomSum.zero (d:=d))
  | @add f h hf hh h1 h2=>simpa only [add_mul] using SphereHomSum.add h1 h2
  | term n hf=>exact SphereHomSum.term_mul hf hg
lemma SphereHomSum.restrict {d:ℕ} (hd:0< d) {f:Space d→ℝ} (hf:SphereHomSum d f):
    SphereHarmSum d (fun u=>f u.1) := by
  induction hf with
  | zero=>exact SphereHarmSum.zero
  | add _ _ h1 h2=>exact SphereHarmSum.add h1 h2
  | term n h=>exact (sphereHom_radial_decomp hd n h).restrict

def sphereHomAlgebra (d:ℕ):Subalgebra ℝ C(UnitSphere d,ℝ) where
  carrier:={g | ∃ f:Space d→ℝ,SphereHomSum d f ∧ ∀ u:UnitSphere d,g u=f u.1}
  mul_mem':=by
    rintro _ _ ⟨f,hf,he⟩ ⟨g,hg,hgE⟩
    exact ⟨fun x=>f x*g x,hf.mul hg,by intro u;simp [he,hgE]⟩
  add_mem':=by
    rintro _ _ ⟨f,hf,he⟩ ⟨g,hg,hgE⟩
    exact ⟨fun x=>f x+g x,SphereHomSum.add hf hg,by intro u;simp [he,hgE]⟩
  algebraMap_mem':=by
    intro c
    exact ⟨fun _=>c,SphereHomSum.term 0 (sphereHom_const c),by simp⟩

lemma sphereHomAlgebra_separates (d:ℕ):(sphereHomAlgebra d).SeparatesPoints := by
  intro u v huv
  have h : ∃ i:Fin d,u.1 i≠v.1 i:=by
    by_contra! h
    apply huv
    apply Subtype.ext
    exact PiLp.ext h
  obtain ⟨i,hi⟩:=h
  let F:C(UnitSphere d,ℝ):=⟨fun x=>x.1 i,(sphere_coord_proj_contDiff (n:=1) i).continuous.comp continuous_subtype_val⟩
  have hF:F∈sphereHomAlgebra d:=by
    change ∃ f:Space d→ℝ,SphereHomSum d f ∧ ∀ u:UnitSphere d,F u=f u.1
    exact ⟨fun x=>x i,SphereHomSum.term 1 (sphereHom_coord i),by simp [F]⟩
  exact ⟨F,⟨F,hF,rfl⟩,hi⟩

/-- On the genuine compact sphere every continuous scalar function can be
uniformly approximated by finite sums of actual harmonic restrictions. -/
theorem sphereHarmSum_uniform_dense {d:ℕ} (hd:0< d) {f:UnitSphere d→ℝ}
    (hf:Continuous f) {ε:ℝ} (hε:0<ε):
    ∃ g:UnitSphere d→ℝ,SphereHarmSum d g ∧ ∀ u,|g u-f u|<ε := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨g,hnear⟩:=ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (sphereHomAlgebra d) (sphereHomAlgebra_separates d) f hf ε hε
  have hg:=g.property
  change ∃ F:Space d→ℝ,SphereHomSum d F ∧ ∀ u:UnitSphere d,(g: C(UnitSphere d,ℝ)) u=F u.1 at hg
  obtain ⟨F,hF,he⟩:=hg
  refine ⟨fun u=>F u.1,hF.restrict hd,?_⟩
  intro u
  change |F u.1-f u|<ε
  rw [←he u]
  have h:=hnear u
  simpa [Real.norm_eq_abs,abs_sub_comm] using h

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSpherePotential -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

def spherePoissonOp {d:ℕ} (ρ:ℝ) (f:UnitSphere d→ℝ) (v:UnitSphere d):ℝ :=
  ∫ u:UnitSphere d,f u*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d
def spherePotentialOp {d:ℕ} (ρ:ℝ) (f:UnitSphere d→ℝ) (v:UnitSphere d):ℝ :=
  ∫ u:UnitSphere d,f u*spherePotentialScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d
def sphereBetaWeight (ρ v:ℝ):ℝ:=(1-ρ^2*v)^(-(1/2:ℝ))
def sphereTau (d l:ℕ) (ρ:ℝ):ℝ :=
  (∫ v in Ioo (0:ℝ) 1,betaSphereDensity d v*sphereBetaWeight ρ v*(ρ*v)^l)/betaSphereMass d

lemma spherePoisson_harmonic_multiplier {d l:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    {f:Space d→ℝ} (hf:SphereHarmonic l f) (v:UnitSphere d):
    spherePoissonOp ρ (fun u=>f u.1) v=ρ^l*f v.1 := by
  unfold spherePoissonOp
  rw [spherePoisson_reproduces_pos hd hρ hρ1 v (hf.1.smooth.of_le (by simp)) hf.2]
  exact hf.1.scale ρ hρ v.1

lemma sphereBetaPoisson_contOn {d:ℕ} {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    {f:UnitSphere d→ℝ} (hf:Continuous f) (v:UnitSphere d):
    ContinuousOn (fun p:ℝ×UnitSphere d=>sphereBetaWeight ρ p.1*
      spherePoissonScalar d (ρ*p.1) ⟪p.2.1,v.1⟫_ℝ * f p.2)
      (Icc 0 1 ×ˢ univ) := by
  let K:Set (ℝ×UnitSphere d):=Icc 0 1 ×ˢ univ
  let r:ℝ×UnitSphere d→ℝ:=fun p=>ρ*p.1
  let t:ℝ×UnitSphere d→ℝ:=fun p=>⟪p.2.1,v.1⟫_ℝ
  have hr:Continuous r:=continuous_const.mul continuous_fst
  have ht:Continuous t:=(continuous_subtype_val.comp continuous_snd).inner continuous_const
  have hD:Continuous (fun p=>D_rho (r p) (t p)):=by unfold D_rho;fun_prop
  have hDpos:∀ p∈K,0< D_rho (r p) (t p):=by
    intro p hp
    exact D_rho_pos (mul_nonneg hρ hp.1.1)
      ((mul_le_mul_of_nonneg_left hp.1.2 hρ).trans_lt (by simpa using hρ1)) (sphereInner_abs_le _ _)
  have hw0:∀ p∈K,0<1-ρ^2*p.1:=by
    intro p hp
    have hρsq:ρ^2<1:=by nlinarith
    have h:=mul_le_mul_of_nonneg_left hp.1.2 (sq_nonneg ρ)
    nlinarith
  have hw:ContinuousOn (fun p:ℝ×UnitSphere d=>sphereBetaWeight ρ p.1) K := by
    unfold sphereBetaWeight
    have hh:Continuous (fun p:ℝ×UnitSphere d=>1-ρ^2*p.1):=by fun_prop
    exact hh.continuousOn.rpow_const (fun x hx=>Or.inl (hw0 x hx).ne')
  have hP:ContinuousOn (fun p:ℝ×UnitSphere d=>spherePoissonScalar d (r p) (t p)) K:=by
    unfold spherePoissonScalar
    exact (continuous_const.sub (hr.pow 2)).continuousOn.div
      (hD.continuousOn.rpow_const (fun x hx=>Or.inl (hDpos x hx).ne'))
      (fun x hx=>(Real.rpow_pos_of_pos (hDpos x hx) _).ne')
  exact (hw.mul hP).mul (hf.comp continuous_snd).continuousOn

lemma sphereBetaPoisson_integrable_prod {d:ℕ} (hd:2≤ d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    {f:UnitSphere d→ℝ} (hf:Continuous f) (v:UnitSphere d):
    Integrable (fun p:ℝ×UnitSphere d=>betaSphereDensity d p.1*
      (sphereBetaWeight ρ p.1*spherePoissonScalar d (ρ*p.1) ⟪p.2.1,v.1⟫_ℝ * f p.2))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (sphereProb d)) := by
  letI : IsProbabilityMeasure (sphereProb d):=sphereProb_probability (show 0< d by omega)
  letI : IsFiniteMeasure (sphereProb d):=⟨by rw [sphereProb_univ (by omega)]; exact ENNReal.one_lt_top⟩
  letI : SFinite (sphereProb d):=inferInstance
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let K:Set (ℝ×UnitSphere d):=Icc 0 1 ×ˢ univ
  let G:ℝ×UnitSphere d→ℝ:=fun p=>sphereBetaWeight ρ p.1*
    spherePoissonScalar d (ρ*p.1) ⟪p.2.1,v.1⟫_ℝ * f p.2
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (sphereBetaPoisson_contOn hρ hρ1 hf v)
  have hB:Integrable (fun p:ℝ×UnitSphere d=>betaSphereDensity d p.1*max M 0)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (sphereProb d)) :=
    (betaSphereDensity_integrable hd).mul_prod (integrable_const _)
  apply hB.mono'
  · apply Measurable.aestronglyMeasurable
    unfold betaSphereDensity sphereBetaWeight spherePoissonScalar D_rho
    fun_prop
  · have hae:∀ᵐ p:ℝ×UnitSphere d ∂((volume.restrict (Ioo (0:ℝ) 1)).prod (sphereProb d)),
        p.1∈Ioo (0:ℝ) 1 :=
      by
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).mpr
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with w hw
        exact Eventually.of_forall (fun _=>hw)
    filter_upwards [hae] with p hp
    have hGp:‖G p‖≤ M:=hM p ⟨⟨hp.1.le,hp.2.le⟩,mem_univ _⟩
    rw [norm_mul,Real.norm_of_nonneg (betaSphereDensity_pos hp).le]
    exact mul_le_mul_of_nonneg_left (hGp.trans (le_max_left _ _)) (betaSphereDensity_pos hp).le

/-- The manuscript beta-mixture identity as an actual integral operator, with
Fubini justified by the integrable beta density and compact uniform kernel
bounds. -/
theorem spherePotential_beta_mixture {d:ℕ} (hd:2≤ d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    {f:UnitSphere d→ℝ} (hf:Continuous f) (v:UnitSphere d):
    spherePotentialOp ρ f v =
      (∫ w in Ioo (0:ℝ) 1,betaSphereDensity d w*sphereBetaWeight ρ w*spherePoissonOp (ρ*w) f v)/betaSphereMass d := by
  letI : IsProbabilityMeasure (sphereProb d):=sphereProb_probability (show 0< d by omega)
  letI : IsFiniteMeasure (sphereProb d):=⟨by rw [sphereProb_univ (by omega)]; exact ENNReal.one_lt_top⟩
  letI : SFinite (sphereProb d):=inferInstance
  unfold spherePotentialOp
  simp_rw [actual_beta_mixture_scalar hd hρ hρ1 (sphereInner_abs_le _ _)]
  change (∫ u:UnitSphere d,f u*((∫ w in Ioo (0:ℝ) 1,betaSphereDensity d w*
    sphereBetaWeight ρ w*spherePoissonScalar d (ρ*w) ⟪u.1,v.1⟫_ℝ)/betaSphereMass d) ∂sphereProb d)=_
  simp_rw [←mul_div_assoc,←integral_const_mul,integral_div]
  congr 1
  have hp:=sphereBetaPoisson_integrable_prod hd hρ hρ1 hf v
  calc
    _ = ∫ u:UnitSphere d,(∫ w in Ioo (0:ℝ) 1,betaSphereDensity d w*
        (sphereBetaWeight ρ w*spherePoissonScalar d (ρ*w) ⟪u.1,v.1⟫_ℝ * f u)) ∂sphereProb d := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro u
      apply integral_congr_ae
      exact Eventually.of_forall (fun _=>by ring)
    _ = ∫ w in Ioo (0:ℝ) 1,∫ u:UnitSphere d,betaSphereDensity d w*
        (sphereBetaWeight ρ w*spherePoissonScalar d (ρ*w) ⟪u.1,v.1⟫_ℝ * f u) ∂sphereProb d :=
      (integral_integral_swap hp).symm
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro w hw
      unfold spherePoissonOp
      simp_rw [←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun _=>by ring)

theorem spherePotential_harmonic_multiplier {d l:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    {f:Space d→ℝ} (hf:SphereHarmonic l f) (v:UnitSphere d):
    spherePotentialOp ρ (fun u=>f u.1) v=sphereTau d l ρ*f v.1 := by
  rw [spherePotential_beta_mixture (by omega) hρ.le hρ1
    (f:=fun u=>f u.1) (hf.1.smooth.continuous.comp continuous_subtype_val)]
  unfold sphereTau
  rw [div_mul_eq_mul_div,←integral_mul_const]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro w hw
  have hw0:0<ρ*w:=mul_pos hρ hw.1
  have hw1:ρ*w<1:=(mul_le_mul_of_nonneg_left hw.2.le hρ.le).trans_lt (by simpa using hρ1)
  dsimp only
  rw [spherePoisson_harmonic_multiplier hd hw0 hw1 hf]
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
lemma sphereParam_hasDeriv {d:ℕ} (hd:0< d) {x a b:ℝ} (ha:a< x) (hb:x< b)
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

lemma sphereZonalPower_contOn {d:ℕ} {a b:ℝ} (ha:0≤ a) (hb:b<1) (p:ℝ) (v:UnitSphere d):
    ContinuousOn (fun z:ℝ×UnitSphere d=>(D_rho z.1 ⟪z.2.1,v.1⟫_ℝ)^p) (Icc a b ×ˢ univ) := by
  have hD:Continuous (fun z:ℝ×UnitSphere d=>D_rho z.1 ⟪z.2.1,v.1⟫_ℝ):=by unfold D_rho;fun_prop
  exact hD.continuousOn.rpow_const (fun z hz=>Or.inl (D_rho_pos (ha.trans hz.1.1)
    (hz.1.2.trans_lt hb) (sphereInner_abs_le _ _)).ne')

lemma spherePotentialIntegral_hasDeriv {d:ℕ} (hd:0< d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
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

lemma sphereInverseMassIntegral_hasDeriv {d:ℕ} (hd:0< d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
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

/-! ## R248.ActualSpherePotentialLine -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Metric
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000

def sphereBallPotential {d:ℕ} (f:UnitSphere d→ℝ) (x:Space d):ℝ:=
  ∫ u:UnitSphere d,f u*(‖u.1-x‖^2)^(-((d:ℝ)-1)/2) ∂sphereProb d
def sphereDerivativeKernel {d:ℕ} (ρ:ℝ) (u v:UnitSphere d):Space d :=
  (((d:ℝ)-1)*(D_rho ρ ⟪u.1,v.1⟫_ℝ)^(-((d:ℝ)+1)/2)) • (u.1-ρ • v.1)

lemma sphere_D_eq_norm {d:ℕ} (ρ:ℝ) (u v:UnitSphere d):
    D_rho ρ ⟪u.1,v.1⟫_ℝ=‖u.1-ρ • v.1‖^2 :=by
  unfold D_rho
  rw [norm_sub_sq_real,sphere_unit_norm,norm_smul,Real.norm_eq_abs,sphere_unit_norm,mul_one,sq_abs,real_inner_smul_right]
  ring
lemma sphereBallPotential_pole {d:ℕ} (ρ:ℝ) (f:UnitSphere d→ℝ) (v:UnitSphere d):
    sphereBallPotential f (ρ • v.1)=spherePotentialOp ρ f v :=by
  unfold sphereBallPotential spherePotentialOp spherePotentialScalar
  simp_rw [sphere_D_eq_norm]

lemma sphereBallPotential_point_line {d:ℕ} (u:UnitSphere d) {x q:Space d} {r:ℝ}
    (hr:‖x+r • q‖<1):
    HasDerivAt (fun t:ℝ=>(‖u.1-(x+t • q)‖^2)^(-((d:ℝ)-1)/2))
      (((d:ℝ)-1)*(‖u.1-(x+r • q)‖^2)^(-((d:ℝ)+1)/2)*
        ⟪q,u.1-(x+r • q)⟫_ℝ) r :=by
  have hn:0<‖u.1-(x+r • q)‖:=by
    have h:=norm_sub_norm_le u.1 (x+r • q)
    rw [sphere_unit_norm u] at h
    linarith
  have h1 : HasDerivAt (fun t:ℝ=>u.1-(x+t • q)) (-q) r:=by
    convert! (hasDerivAt_const r u.1).sub
      ((hasDerivAt_const r x).add ((hasDerivAt_id r).smul_const q)) using 1 <;> simp
  have H:=h1.norm_sq.rpow_const (p:=-((d:ℝ)-1)/2) (Or.inl (pow_ne_zero 2 hn.ne'))
  convert! H using 1
  have he:-((d:ℝ)-1)/2-1= -((d:ℝ)+1)/2:=by ring
  rw [he,inner_neg_right,real_inner_comm q]
  ring

lemma sphereBallPotential_line_hasDeriv {d:ℕ} (hd:0< d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    {f:UnitSphere d→ℝ} (hf:Continuous f) (v:UnitSphere d) (q:Space d):
    HasDerivAt (fun t:ℝ=>sphereBallPotential f (ρ • v.1+t • q))
      (∫ u:UnitSphere d,f u*⟪q,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d) 0 :=by
  let δ:ℝ:=(1-ρ)/(2*(‖q‖+1))
  have hδ:0<δ:=div_pos (sub_pos.mpr hρ1) (by positivity)
  let x:=ρ • v.1
  have hnorm:∀ t∈Icc (-δ) δ,‖x+t • q‖<1:=by
    intro t ht
    have h1:|t|≤δ:=abs_le.mpr ⟨ht.1,ht.2⟩
    have hn:=norm_add_le x (t • q)
    have hx:‖x‖=ρ:=by unfold x;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hρ,sphere_unit_norm,mul_one]
    rw [hx,norm_smul,Real.norm_eq_abs] at hn
    have hle:=mul_le_mul_of_nonneg_right h1 (norm_nonneg q)
    have he:δ*‖q‖≤(1-ρ)/2:=by
      unfold δ
      have hd:0<2*(‖q‖+1):=by positivity
      rw [div_mul_eq_mul_div,div_le_iff₀ hd]
      nlinarith [norm_nonneg q]
    linarith
  let F (t:ℝ) (u:UnitSphere d):ℝ:=f u*(‖u.1-(x+t • q)‖^2)^(-((d:ℝ)-1)/2)
  let G (t:ℝ) (u:UnitSphere d):ℝ:=f u*(((d:ℝ)-1)*(‖u.1-(x+t • q)‖^2)^(-((d:ℝ)+1)/2)*
    ⟪q,u.1-(x+t • q)⟫_ℝ)
  let K:Set (ℝ×UnitSphere d):=Icc (-δ) δ ×ˢ univ
  have hN:Continuous (fun p:ℝ×UnitSphere d=>‖p.2.1-(x+p.1 • q)‖^2):=by fun_prop
  have hn:∀ p∈K,0<‖p.2.1-(x+p.1 • q)‖^2:=by
    intro p hp
    have ht:=norm_sub_norm_le p.2.1 (x+p.1 • q)
    rw [sphere_unit_norm p.2] at ht
    have h:=hnorm p.1 hp.1
    apply sq_pos_of_pos
    linarith
  have hF:ContinuousOn (Function.uncurry F) K:=
    (hf.comp continuous_snd).continuousOn.mul (hN.continuousOn.rpow_const (fun p hp=>Or.inl (hn p hp).ne'))
  have hInner:Continuous (fun p:ℝ×UnitSphere d=>⟪q,p.2.1-(x+p.1 • q)⟫_ℝ):=by fun_prop
  have hG:ContinuousOn (Function.uncurry G) K:=
    (hf.comp continuous_snd).continuousOn.mul ((continuous_const.continuousOn.mul
      (hN.continuousOn.rpow_const (fun p hp=>Or.inl (hn p hp).ne'))).mul hInner.continuousOn)
  have hD:∀ r∈Icc (-δ) δ,∀ u,HasDerivAt (fun t=>F t u) (G r u) r:=by
    intro r hr u
    exact (sphereBallPotential_point_line u (hnorm r hr)).const_mul (f u)
  have H:=sphereParam_hasDeriv hd (show -δ<0 by linarith) hδ hF hG hD
  have he:(∫ u,G 0 u ∂sphereProb d)=∫ u:UnitSphere d,f u*⟪q,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d :=by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    dsimp only
    unfold G sphereDerivativeKernel x
    rw [zero_smul,add_zero,real_inner_smul_right,sphere_D_eq_norm]
  rw [he] at H
  exact H

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualShellDerivativeBridge -/

@[expose] public section

/-! Direct equality of the shell's Cartesian Riesz kernel with the
actual potential derivative on the genuine Haar probability sphere. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open R248.SphereBetaAlgebra
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000

def angularShellResponse {d:ℕ} (wfreq ρ:ℝ) (v:UnitSphere d) (i j:Fin d):ℝ:=
    ∫ u:UnitSphere d,Real.cos (wfreq*Real.sqrt d*u.1 i)*
         ⟪sphereAxis j,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d

theorem normalizedShellAngular_derivative {n:ℕ} (hn:0< n) (wfreq s r:ℝ)
    (v:UnitSphere (n+1)) (i:Fin (n+1)):
    normalizedShellAngular wfreq s v i r=
      -((((n+1:ℕ):ℝ)-1)⁻¹)*(1/r)*angularShellResponse wfreq (s/r) v 0 i:=by
  let d:=n+1
  have hd:((d:ℕ):ℝ)-1≠0:=by
    have H:0<(n:ℝ):=by exact_mod_cast hn
    unfold d
    push_cast
    linarith
  unfold normalizedShellAngular angularShellResponse
  have he:∀ u:UnitSphere d,(((s/r)*v.1 i-u.1 i)*
          (D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-(((d:ℝ)+1)/2))*
          Real.cos (wfreq*Real.sqrt d*u.1 0)) =
       -(((d:ℝ)-1)⁻¹)*(Real.cos (wfreq*Real.sqrt d*u.1 0)*⟪sphereAxis i,sphereDerivativeKernel (s/r) u v⟫_ℝ):=by
    intro u
    have H:⟪sphereAxis i,sphereDerivativeKernel (s/r) u v⟫_ℝ=
        (((d:ℝ)-1)*(D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-((d:ℝ)+1)/2))*(u.1 i-(s/r)*v.1 i):=by
      rw [real_inner_comm (sphereDerivativeKernel (s/r) u v) (sphereAxis i),sphereAxis_inner]
      unfold sphereDerivativeKernel
      rw [PiLp.smul_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul]
    rw [H]
    have hExp: -(((d:ℝ)+1)/2)= -((d:ℝ)+1)/2:=by ring
    rw [hExp]
    field_simp [hd] <;> ring
  have hI:(∫ u:UnitSphere d,((s/r)*v.1 i-u.1 i)*
          (D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-(((d:ℝ)+1)/2))*
          Real.cos (wfreq*Real.sqrt d*u.1 0) ∂sphereProb d)=
       -(((d:ℝ)-1)⁻¹)*(∫ u:UnitSphere d,Real.cos (wfreq*Real.sqrt d*u.1 0)*⟪sphereAxis i,sphereDerivativeKernel (s/r) u v⟫_ℝ ∂sphereProb d):=by
    rw [←integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall he)
  change (1/r)*(∫ u:UnitSphere d,((s/r)*v.1 i-u.1 i)*
          (D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-(((d:ℝ)+1)/2))*
          Real.cos (wfreq*Real.sqrt d*u.1 0) ∂sphereProb d)=
     -(((d:ℝ)-1)⁻¹)*(1/r)*(∫ u:UnitSphere d,Real.cos (wfreq*Real.sqrt d*u.1 0)*⟪sphereAxis i,sphereDerivativeKernel (s/r) u v⟫_ℝ ∂sphereProb d)
  rw [hI]
  ring

theorem actual_shell_convolution_derivative {n:ℕ} (hn:0< n) (b:GeometricBasis) (K:ℕ) {r₀ s L:ℝ}
    (hr:0< r₀) (hs:0≤ s) (hL:0< L) (hfreq:∀ k∈range K,shellFrequency b k≤ L)
    (hsep:s<1+(1/1000:ℝ)/L^2) (v:UnitSphere (n+1)) (i:Fin (n+1)):
    convolution (classicalKernel i) (shellTest b r₀ K) ((r₀*s) • v.1)=
      ((-sphereRieszConstant (n+1))*∑ k∈range K,
        ∫ r in shellInterval (shellFrequency b k),(1/r)*angularShellResponse (shellFrequency b k) (s/r) v 0 i:ℝ):=by
  let d:=n+1
  rw [actual_shell_convolution_polar b K hr hs hL hfreq hsep v i]
  congr 1
  simp_rw [normalizedShellAngular_derivative hn,mul_assoc,integral_const_mul]
  rw [←Finset.mul_sum]
  unfold sphereRieszConstant
  ring

end
end R248.Actual

end

/-! ## R248.ActualCubeShellAverage -/

@[expose] public section

/-! Complete physical cube lower receiver conditional only on the
actual angular response and derivative estimates from §5, which are
proved independently by the spherical branch. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Metric
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

theorem cubeShell_frozen_approx {n:ℕ} (hd:256≤ n+1) (K:ℕ) {L:ℝ}
    (hL:0< L) (hLd:L≤ Real.sqrt ((n+1:ℕ):ℝ))
    (hfreq:∀ k∈range K,shellFrequency .cube k≤ L)
    (hsep:1+8/Real.sqrt ((n+1:ℕ):ℝ)<1+(1/1000:ℝ)/L^2)
    (a:ℕ→ℝ→ℝ) {c₀ C₀ C₁ E₀:ℝ} (hc₀:0< c₀) (hC₀:0< C₀) (hC₁:0≤ C₁) (hE:0≤ E₀)
    (hCoeff:∀ s:ℝ,|s-1|≤8/Real.sqrt ((n+1:ℕ):ℝ)→ ∀ k∈range K,c₀≤ a k s ∧ a k s≤ C₀)
    (hLip:∀ s t:ℝ,|s-1|≤8/Real.sqrt ((n+1:ℕ):ℝ)→|t-1|≤8/Real.sqrt ((n+1:ℕ):ℝ)→
      ∀ k∈range K,|a k s-a k t|≤ C₁*(1+Real.sqrt ((n+1:ℕ):ℝ)*shellFrequency .cube k)*|s-t|)
    (hResponse:∀ (s:ℝ) (u:UnitSphere (n+1)),0≤ s→|s-1|≤8/Real.sqrt ((n+1:ℕ):ℝ)→
      |Real.sqrt ((n+1:ℕ):ℝ)*u.1 0|≤4→
        ‖convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube (Real.sqrt (((n+1:ℕ):ℝ)/3)) K)
              ((Real.sqrt (((n+1:ℕ):ℝ)/3)*s) • u.1)-
          ((1-(Real.sqrt ((n+1:ℕ):ℝ)*u.1 0)^2/((n+1:ℕ):ℝ))*
             ∑ k∈range K,a k s*Real.sin (shellFrequency .cube k*(Real.sqrt ((n+1:ℕ):ℝ)*u.1 0)):ℝ)‖≤ E₀):
    let hr:0< Real.sqrt (((n+1:ℕ):ℝ)/3):=by positivity
    let f:=shellInput (n:=n) .cube K hr
    ∀ᵐ v∂cubeProb n,v∈transverseGood n→ ∀ᵐ t∂intervalProb,|t|≤ transverseHalfWidth v→
      ‖riesz (0:Fin (n+1)) f (cubePoint n (t,v))-
          (frozenLacunary K (fun k=>a k (Real.sqrt (transverseSquare v))) (Real.pi/transverseHalfWidth v*t):ℂ)‖≤
      E₀+30*C₀+20*C₁:=by
  let d:ℝ:=((n+1:ℕ):ℝ)
  let r₀:=Real.sqrt (d/3)
  have hr:0< r₀:=by positivity
  let f:=shellInput (n:=n) .cube K hr
  let g:=riesz (0:Fin (n+1)) f
  let ω:=shellFrequency .cube
  have hdR:256≤ d:=by unfold d;exact_mod_cast hd
  have hd0:0< d:=by positivity
  have hsd:0< Real.sqrt d:=Real.sqrt_pos.2 hd0
  have hD2:Real.sqrt d≤ d:=(Real.sqrt_le_iff.mpr ⟨hd0.le,by nlinarith⟩)
  have hSum:∑ k∈range K,ω k≤2*Real.sqrt d:=by
    have H:=shellFrequency_sum_bound .cube K hL.le hfreq
    change (∑ k∈range K,ω k)≤_ at H
    exact H.trans (by linarith [hLd])
  have hK:(K:ℝ)≤2*Real.sqrt d:=by
    have H:(K:ℝ)≤∑ k∈range K,ω k:=by
      calc
        _=∑ _k∈range K,(1:ℝ):=by simp
        _≤_:=Finset.sum_le_sum fun k _=>shellFrequency_ge_one .cube k
    exact H.trans hSum
  have hKdiv:(K:ℝ)/d≤2:=(div_le_iff₀ hd0).mpr (hK.trans (mul_le_mul_of_nonneg_left hD2 (by norm_num)))
  have hSumdiv:(∑ k∈range K,ω k)/d≤2:=(div_le_iff₀ hd0).mpr (hSum.trans (mul_le_mul_of_nonneg_left hD2 (by norm_num)))
  have hRootSum:Real.sqrt d*(∑ k∈range K,ω k)/d≤2:=by
    apply (div_le_iff₀ hd0).mpr
    have H:=mul_le_mul_of_nonneg_left hSum hsd.le
    rw [←mul_assoc,mul_comm (Real.sqrt d) (2:ℝ),mul_assoc,←pow_two,Real.sq_sqrt hd0.le] at H
    exact H
  have hAE:=shellInput_off_support (n:=n) .cube K hr hL hfreq hsep
  have hAEprob:=euclideanCubeProb_ae hAE
  have hP:∀ᵐ q∂(intervalProb.prod (cubeProb n)),‖cubePoint n q‖/r₀≤1+8/Real.sqrt d→
    g (cubePoint n q)=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) (cubePoint n q):=
    (cubePoint_preserving n).quasiMeasurePreserving.tendsto_ae.eventually hAEprob
  have hMP:MeasurableSet {q:ℝ×R245.HeatSpace n|‖cubePoint n q‖/r₀≤1+8/Real.sqrt d→
    g (cubePoint n q)=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) (cubePoint n q)}:=by
    have hA:MeasurableSet {q:ℝ×R245.HeatSpace n|‖cubePoint n q‖/r₀≤1+8/Real.sqrt d}:=
      measurableSet_le ((continuous_norm.measurable.comp (cubePoint n).measurable).div_const _) measurable_const
    have hC:MeasurableSet {q:ℝ×R245.HeatSpace n|g (cubePoint n q)=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) (cubePoint n q)}:=
      measurableSet_eq_fun ((Lp.stronglyMeasurable g).measurable.comp (cubePoint n).measurable)
        ((convolution_measurable_actual (classicalKernel_measurable _) (shellTest_measurable .cube r₀ K)).comp (cubePoint n).measurable)
    have hEq:{q:ℝ×R245.HeatSpace n|‖cubePoint n q‖/r₀≤1+8/Real.sqrt d→ g (cubePoint n q)=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) (cubePoint n q)}=
      {q|‖cubePoint n q‖/r₀≤1+8/Real.sqrt d}ᶜ∪{q|g (cubePoint n q)=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) (cubePoint n q)}:=by ext q;simp [imp_iff_not_or]
    rw [hEq]
    exact hA.compl.union hC
  have hSect:∀ᵐ v∂cubeProb n,∀ᵐ t∂intervalProb,‖cubePoint n (t,v)‖/r₀≤1+8/Real.sqrt d→
      g (cubePoint n (t,v))=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) (cubePoint n (t,v)):=
    (Measure.ae_ae_comm hMP).mp ((Measure.ae_prod_iff_ae_ae hMP).mp hP)
  filter_upwards [hSect,cubeProb_ae_mem n] with v hvSect hvCube
  intro hvGood
  let s₀:=Real.sqrt (transverseSquare v)
  let α:=transverseHalfWidth v
  have hα:=transverseHalfWidth_bounds hd hvGood
  have h₀:|s₀-1|≤4/Real.sqrt d:=(transverseGood_sqrt_deviation hvGood).le
  filter_upwards [hvSect] with t htEq
  intro htα
  have ht:|t|≤1:=htα.trans hα.2
  let s:=Real.sqrt (s₀^2+(3/d)*t^2)
  let z:=Real.sqrt 3*t/s
  let z₀:=Real.sqrt 3*t/s₀
  have Hgeo:=cube_transverse_freeze_geometry hdR h₀ ht
  change 0< s₀ ∧ 0< s ∧ s₀≤ s ∧ |s-s₀|≤3/d ∧ |z-z₀|≤12/d ∧ |s-1|≤8/Real.sqrt d ∧ |z|≤|z₀| ∧ 1≤ Real.sqrt 3/s₀ at Hgeo
  obtain ⟨hs₀,hs,hs_ge,hDiff,hZDiff,hNear,hz0,_⟩:=Hgeo
  have hN:‖cubePoint n (t,v)‖/r₀=s:=by
    have H:=cubePoint_norm_transverse t v hvCube
    have hN2:(‖cubePoint n (t,v)‖/r₀)^2=s^2:=by
      rw [H]
      unfold s s₀
      rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (show 0≤ transverseSquare v from mul_nonneg (by positivity) (cubeSquareSum_nonneg v))]
    exact (sq_eq_sq₀ (div_nonneg (norm_nonneg _) hr.le) hs.le).mp hN2
  have hNpos:0<‖cubePoint n (t,v)‖:=by
    have H:‖cubePoint n (t,v)‖=r₀*s:=by linarith [ (div_eq_iff hr.ne').mp hN]
    rw [H]
    positivity
  let u:UnitSphere (n+1):=⟨(‖cubePoint n (t,v)‖)⁻¹ • cubePoint n (t,v),by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hNpos),inv_mul_cancel₀ hNpos.ne']⟩
  have hY:(r₀*s) • u.1=cubePoint n (t,v):=by
    change (r₀*s) • ((‖cubePoint n (t,v)‖)⁻¹ • cubePoint n (t,v))=_
    rw [smul_smul,show r₀*s*(‖cubePoint n (t,v)‖)⁻¹=1 by
      have H:‖cubePoint n (t,v)‖=r₀*s:=by linarith [(div_eq_iff hr.ne').mp hN]
      rw [←H,mul_inv_cancel₀ hNpos.ne'],one_smul]
  have hzEq:Real.sqrt d*u.1 0=z:=by
    have H:‖cubePoint n (t,v)‖=r₀*s:=by linarith [(div_eq_iff hr.ne').mp hN]
    have HH:=cubePoint_scaled_coordinate t v hs H
    change Real.sqrt d*((‖cubePoint n (t,v)‖)⁻¹ • cubePoint n (t,v)) 0=_
    rw [PiLp.smul_apply,smul_eq_mul]
    unfold z
    rw [←HH]
    ring
  have hz₀:|z₀|≤1:=by
    unfold z₀
    rw [abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos hs₀]
    apply (div_le_iff₀ hs₀).mpr
    change |t|≤ s₀/Real.sqrt 3 at htα
    have H:Real.sqrt 3*|t|≤ s₀:=by
      have H:|t| *Real.sqrt 3≤ s₀:=(le_div_iff₀ (by positivity : 0< Real.sqrt 3)).mp htα
      linarith
    linarith
  have hz:|z|≤1:=hz0.trans hz₀
  have hTrue:g (cubePoint n (t,v))=convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) ((r₀*s) • u.1):=by
    rw [hY]
    exact htEq (by rw [hN];linarith [(abs_le.mp hNear).2])
  let P:=∑ k∈range K,a k s*Real.sin (ω k*z)
  let P₀:=∑ k∈range K,a k s₀*Real.sin (ω k*z₀)
  have hNear₀:|s₀-1|≤8/Real.sqrt d:=by
    refine h₀.trans ?_
    exact div_le_div_of_nonneg_right (by norm_num) hsd.le
  have hAP:∀ k∈range K,|a k s|≤ C₀:=fun k hk=>by
    have H:=hCoeff s hNear k hk
    rw [abs_of_nonneg (hc₀.le.trans H.1)]
    exact H.2
  have hP:|P|≤ C₀*K:=by
    unfold P
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ _k∈range K,C₀:=Finset.sum_le_sum fun k hk=>by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hAP k hk)
      _=_:=by simp [mul_comm]
  have hA₀:∀ k∈range K,|a k s₀|≤ C₀:=fun k hk=>by
    have H:=hCoeff s₀ hNear₀ k hk
    rw [abs_of_nonneg (hc₀.le.trans H.1)]
    exact H.2
  let e:=fun k=>C₁*(1+Real.sqrt d*ω k)*(3/d)
  have he:∀ k∈range K,|a k s-a k s₀|≤ e k:=by
    intro k hk
    apply le_trans (hLip s s₀ hNear hNear₀ k hk)
    exact mul_le_mul_of_nonneg_left hDiff (by have :=shellFrequency_pos .cube k;positivity)
  have hES:∑ k∈range K,e k≤12*C₁:=by
    unfold e
    simp_rw [show ∀ k:ℕ,C₁*(1+Real.sqrt d*ω k)*(3/d)=C₁*3*((1+Real.sqrt d*ω k)/d) from fun k=>by ring]
    rw [←Finset.mul_sum,←Finset.sum_div,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul, mul_one,add_div]
    have H:=add_le_add hKdiv hRootSum
    exact (mul_le_mul_of_nonneg_left H (by positivity : 0≤ C₁*3)).trans_eq (by ring)
  have hPP:|P-P₀|≤12*C₁+24*C₀:=by
    have H:=freeze_sine_coefficients_weighted ω (fun k=>a k s) (fun k=>a k s₀) e hC₀.le hZDiff
        (fun k _=>(shellFrequency_pos .cube k).le) he hA₀
    change |P-P₀|≤(∑ k∈range K,e k)+C₀*(12/d)*∑ k∈range K,ω k at H
    exact H.trans (add_le_add hES (by
      rw [show C₀*(12/d)*(∑ k∈range K,ω k)=12*C₀*((∑ k∈range K,ω k)/d) by ring]
      exact (mul_le_mul_of_nonneg_left hSumdiv (by positivity :0≤12*C₀)).trans_eq (by ring)))
  have hRP:‖g (cubePoint n (t,v))-((1-z^2/d)*P:ℝ)‖≤ E₀:=by
    rw [hTrue]
    have H:=hResponse s u hs.le hNear (hzEq.symm ▸ (hz.trans (by norm_num : (1:ℝ)≤4)))
    change ‖convolution (classicalKernel (0:Fin (n+1))) (shellTest .cube r₀ K) ((r₀*s) • u.1)-
      ((1-(Real.sqrt d*u.1 0)^2/d)*∑ k∈range K,a k s*Real.sin (ω k*(Real.sqrt d*u.1 0)):ℝ)‖≤ E₀ at H
    rw [hzEq] at H
    exact H
  have hFactor:|(1-z^2/d)*P-P|≤2*C₀:=by
    rw [show (1-z^2/d)*P-P= -(z^2/d)*P by ring,abs_mul,abs_neg,abs_of_nonneg (div_nonneg (sq_nonneg _) hd0.le)]
    have hz2:z^2≤1:=by rw [←sq_abs];exact (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans_eq (by norm_num)
    have HH:z^2/d≤1/d:=div_le_div_of_nonneg_right hz2 hd0.le
    have H:=mul_le_mul HH hP (abs_nonneg _) (by positivity :0≤1/d)
    exact H.trans (by rw [show (1/d)*(C₀*(K:ℝ))=C₀*((K:ℝ)/d) by ring];exact (mul_le_mul_of_nonneg_left hKdiv hC₀.le).trans_eq (by ring))
  have hFinal:‖g (cubePoint n (t,v))-(P₀:ℂ)‖≤ E₀+30*C₀+20*C₁:=by
    have H:=norm_sub_le (g (cubePoint n (t,v))-((1-z^2/d)*P:ℝ)) ((P₀:ℂ)-((1-z^2/d)*P:ℝ))
    have hEq:(g (cubePoint n (t,v))-((1-z^2/d)*P:ℝ))-((P₀:ℂ)-((1-z^2/d)*P:ℝ))=g (cubePoint n (t,v))-(P₀:ℂ):=by ring
    rw [hEq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at H
    have HT:=abs_sub_le ((1-z^2/d)*P) P P₀
    linarith [H,hRP,HT,hPP,hFactor]
  have hLac:P₀=frozenLacunary K (fun k=>a k s₀) (Real.pi/α*t):=by
    unfold P₀ frozenLacunary R248.Lacunary.lacunarySinSum
    apply Finset.sum_congr rfl
    intro k hk
    congr 2
    unfold ω shellFrequency z₀ α transverseHalfWidth
    push_cast
    field_simp [hs₀.ne',(Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)).ne'] <;> ring
    rw [show √(transverseSquare v)=s₀ from rfl]; field_simp [hs₀.ne']
  change ‖g (cubePoint n (t,v))-(frozenLacunary K (fun k=>a k s₀) (Real.pi/α*t):ℂ)‖≤_
  rw [←hLac]
  exact hFinal

end
end R248.Actual

end

/-! ## R248.ActualSphereBetaMoment -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Real intervalIntegral
noncomputable section

lemma actualBeta_integral_gamma {a b:ℝ} (ha:0< a) (hb:0< b):
    (∫ v in Ioo (0:ℝ) 1,v^(a-1)*(1-v)^(b-1)) =
      Real.Gamma a*Real.Gamma b/Real.Gamma (a+b) := by
  have h:=Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=(a:ℂ)) (t:=(b:ℂ))
    (by simpa using ha) (by simpa using hb)
  rw [←Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal] at h
  have he:Complex.betaIntegral (a:ℂ) (b:ℂ) =
      Complex.ofReal (∫ v in Ioo (0:ℝ) 1,v^(a-1)*(1-v)^(b-1)) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ v in Ioo (0:ℝ) 1,Complex.ofReal (v^(a-1)*(1-v)^(b-1)) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro v hv
        dsimp only
        rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_sub,←Complex.ofReal_sub,
          ←Complex.ofReal_cpow hv.1.le,←Complex.ofReal_cpow (sub_nonneg.mpr hv.2.le),←Complex.ofReal_mul]
      _ = _ := by
        exact (_root_.integral_ofReal (𝕜:=ℂ) (f:=fun v:ℝ=>v^(a-1)*(1-v)^(b-1))
          (μ:=volume.restrict (Ioo (0:ℝ) 1)))
  rw [he,←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_inj] at h
  exact (eq_div_iff (Real.Gamma_pos_of_pos (add_pos ha hb)).ne').mpr (by linarith [h])

lemma betaSphereMass_gamma {d:ℕ} (hd:2≤ d):
    betaSphereMass d=Real.Gamma (((d:ℝ)-1)/2)*Real.Gamma (1/2)/Real.Gamma ((d:ℝ)/2) := by
  have hd':(2:ℝ)≤ d:=by exact_mod_cast hd
  have h:=actualBeta_integral_gamma (a:=((d:ℝ)-1)/2) (b:=1/2) (by linarith) (by norm_num)
  rw [show ((d:ℝ)-1)/2-1=((d:ℝ)-3)/2 by ring,show (1/2:ℝ)-1=-(1/2) by ring,
    show ((d:ℝ)-1)/2+1/2=(d:ℝ)/2 by ring] at h
  exact h

lemma betaSphere_first_mass {d:ℕ} (hd:2≤ d):
    (∫ v in Ioo (0:ℝ) 1,v*betaSphereDensity d v)=
      (1-1/(d:ℝ))*betaSphereMass d := by
  have hd':(2:ℝ)≤ d:=by exact_mod_cast hd
  have h:=actualBeta_integral_gamma (a:=((d:ℝ)-1)/2+1) (b:=1/2) (by linarith) (by norm_num)
  rw [add_sub_cancel_right,show (1/2:ℝ)-1=-(1/2) by ring,
    show ((d:ℝ)-1)/2+1+1/2=(d:ℝ)/2+1 by ring,Real.Gamma_add_one (by linarith: ((d:ℝ)-1)/2≠0),
    Real.Gamma_add_one (by linarith: (d:ℝ)/2≠0)] at h
  have he:(∫ v in Ioo (0:ℝ) 1,v*betaSphereDensity d v)=
      ∫ v in Ioo (0:ℝ) 1,v^(((d:ℝ)-1)/2)*(1-v)^(-(1/2:ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    dsimp only
    unfold betaSphereDensity
    rw [←mul_assoc,show v*v^(((d:ℝ)-3)/2)=v^(1+((d:ℝ)-3)/2) from by
      rw [Real.rpow_add hv.1,Real.rpow_one]]
    rw [show (1:ℝ)+((d:ℝ)-3)/2=((d:ℝ)-1)/2 by ring]
  rw [he,h,betaSphereMass_gamma hd]
  have hp:=Real.Gamma_pos_of_pos (show 0<(d:ℝ)/2 by linarith)
  field_simp [hp.ne',show (d:ℝ)≠0 by linarith] <;> ring

lemma betaSphere_first_moment {d:ℕ} (hd:2≤ d):
    (∫ v in Ioo (0:ℝ) 1,v*betaSphereDensity d v)/betaSphereMass d=1-1/(d:ℝ) := by
  rw [betaSphere_first_mass hd,mul_div_cancel_right₀ _ (betaSphereMass_pos hd).ne']

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereBetaProbability -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

def sphereBetaProb (d:ℕ):Measure ℝ :=
  (ENNReal.ofReal (betaSphereMass d))⁻¹ •
    (volume.restrict (Ioo (0:ℝ) 1)).withDensity (fun v=>ENNReal.ofReal (betaSphereDensity d v))

lemma sphereBetaDensity_measurable (d:ℕ):Measurable (betaSphereDensity d):=by unfold betaSphereDensity;fun_prop
lemma sphereBetaProb_probability {d:ℕ} (hd:2≤ d):IsProbabilityMeasure (sphereBetaProb d) := by
  refine ⟨?_⟩
  unfold sphereBetaProb
  rw [Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hnon:0≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] betaSphereDensity d:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun _ hw=>(betaSphereDensity_pos hw).le)
  rw [←ofReal_integral_eq_lintegral_ofReal (betaSphereDensity_integrable hd) hnon]
  change (ENNReal.ofReal (betaSphereMass d))⁻¹ * ENNReal.ofReal (betaSphereMass d)=1
  exact ENNReal.inv_mul_cancel (by exact (ENNReal.ofReal_pos.mpr (betaSphereMass_pos hd)).ne') ENNReal.ofReal_ne_top
lemma sphereBetaProb_ae_mem (d:ℕ):∀ᵐ v ∂sphereBetaProb d,v∈Ioo (0:ℝ) 1 := by
  have h:=ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo
  unfold sphereBetaProb
  exact h.filter_mono ((Measure.smul_absolutelyContinuous).trans
    (withDensity_absolutelyContinuous _ _)).ae_le

lemma sphereBetaProb_integral {d:ℕ} (hd:2≤ d) (f:ℝ→ℝ):
    (∫ v,f v ∂sphereBetaProb d)=
      (∫ v in Ioo (0:ℝ) 1,betaSphereDensity d v*f v)/betaSphereMass d := by
  unfold sphereBetaProb
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (betaSphereMass_pos hd).le,
    integral_withDensity_eq_integral_toReal_smul ((sphereBetaDensity_measurable d).ennreal_ofReal)
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  have he : (fun v:ℝ=>(ENNReal.ofReal (betaSphereDensity d v)).toReal • f v) =ᵐ[volume.restrict (Ioo 0 1)]
      (fun v=>betaSphereDensity d v*f v):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [ENNReal.toReal_ofReal (betaSphereDensity_pos hv).le,smul_eq_mul]
  rw [integral_congr_ae he,smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma sphereBetaProb_first_moment {d:ℕ} (hd:2≤ d):
    (∫ v,v ∂sphereBetaProb d)=1-1/(d:ℝ) := by
  rw [sphereBetaProb_integral hd]
  simp_rw [mul_comm (betaSphereDensity d _)]
  exact betaSphere_first_moment hd

lemma sphereBetaProb_integrable_contOn {d:ℕ} (hd:2≤ d) {f:ℝ→ℝ}
    (hf:ContinuousOn f (Icc 0 1)) (hm:Measurable f):
    Integrable f (sphereBetaProb d) := by
  letI:=sphereBetaProb_probability hd
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hf
  exact (integrable_const M).mono' hm.aestronglyMeasurable
    ((sphereBetaProb_ae_mem d).mono (fun v hv=>hM v ⟨hv.1.le,hv.2.le⟩))

lemma sphereTau_beta_prob {d:ℕ} (hd:2≤ d) (l:ℕ) (ρ:ℝ):
    sphereTau d l ρ=∫ v,sphereBetaWeight ρ v*(ρ*v)^l ∂sphereBetaProb d := by
  rw [sphereBetaProb_integral hd]
  unfold sphereTau
  simp_rw [mul_assoc]

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereScalarBounds -/

@[expose] public section
namespace R248.ActualSphereScalar
open MeasureTheory intervalIntegral
noncomputable section
/-! ### Section 2.1: Tangential coefficient bound and logarithmic integral -/

/-- Eigenvalue `Λ_l = l (l + d - 2)` of the spherical Laplacian on harmonics of degree `l`. -/
def tangentialLambda (d l : ℕ) : ℝ := (l : ℝ) * ((l : ℝ) + (d : ℝ) - 2)

/-- Exact evaluation of `∫_{1/2}^{d/(d+1)} ρ^(2l) dρ`. -/
lemma integral_rho_pow (d l : ℕ) :
    ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l) =
      (((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) - (1 / 2 : ℝ) ^ (2 * l + 1)) /
        (2 * (l : ℝ) + 1) := by
  rw [integral_pow]
  push_cast
  rfl

/-- Sharp upper bound on the integral `∫_{1/2}^{d/(d+1)} ρ^(2l) dρ`. -/
lemma integral_rho_pow_le (d l : ℕ) :
    ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l) ≤
      ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) / (2 * (l : ℝ) + 1) := by
  rw [integral_rho_pow]
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * l + 1) := by positivity
  have hden : (0 : ℝ) < 2 * (l : ℝ) + 1 := by positivity
  gcongr
  linarith

/-- Bernoulli-type bound: `(1 + l/d) * (d / (d + 1))^(2l + 1) ≤ 1` for `d ≥ 1`. -/
lemma one_add_div_mul_pow_le_one {d l : ℕ} (hd : 1 ≤ d) :
    (1 + (l : ℝ) / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hbern : 1 + (2 * (l : ℝ) + 1) * (1 / (d : ℝ)) ≤ (1 + 1 / (d : ℝ)) ^ (2 * l + 1) := by
    have h := one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity] : (-2 : ℝ) ≤ 1 / (d : ℝ)) (2 * l + 1)
    push_cast at h
    exact h
  have hinv : 1 + 1 / (d : ℝ) = ((d : ℝ) + 1) / (d : ℝ) := by field_simp
  have hpow_pos : (0 : ℝ) < (((d : ℝ) + 1) / (d : ℝ)) ^ (2 * l + 1) := by positivity
  have hle : 1 + (l : ℝ) / (d : ℝ) ≤ (((d : ℝ) + 1) / (d : ℝ)) ^ (2 * l + 1) := by
    rw [← hinv]
    have : (l : ℝ) / (d : ℝ) ≤ (2 * (l : ℝ) + 1) * (1 / (d : ℝ)) := by
      rw [mul_one_div]
      gcongr
      linarith
    linarith
  have hprod : ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) =
      ((((d : ℝ) + 1) / (d : ℝ)) ^ (2 * l + 1))⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hprod]
  exact (mul_inv_le_iff₀ hpow_pos).mpr (by simpa using hle)

/-- Sharp tangential coefficient bound: for `d ≥ 2` and `l ≥ 1`,
`(Λ_l / d) * ∫_{1/2}^{d/(d+1)} ρ^(2l) dρ ≤ (1/2) * (1 + l/d) * (d/(d+1))^(2l+1)`. -/
theorem tangential_coeff_bound_sharp {d l : ℕ} (hd : 2 ≤ d) (hl : 1 ≤ l) :
    (tangentialLambda d l / (d : ℝ)) *
        ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l) ≤
      (1 / 2 : ℝ) * (1 + (l : ℝ) / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlam_nonneg : 0 ≤ tangentialLambda d l := by
    unfold tangentialLambda
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : (0 : ℝ) ≤ (l : ℝ) + (d : ℝ) - 2 := by linarith
    positivity
  have h1 : (tangentialLambda d l / (d : ℝ)) *
        ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l) ≤
      (tangentialLambda d l / (d : ℝ)) *
        (((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) / (2 * (l : ℝ) + 1)) := by
    gcongr
    exact integral_rho_pow_le d l
  have hfrac : (l : ℝ) / (2 * (l : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hnonneg : 0 ≤ ((l : ℝ) + (d : ℝ) - 2) / (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_nonneg (by linarith) (le_of_lt hd_pos)
  have hld : ((l : ℝ) + (d : ℝ) - 2) / (d : ℝ) ≤ 1 + (l : ℝ) / (d : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    have : (1 + (l : ℝ) / (d : ℝ)) * (d : ℝ) = (d : ℝ) + (l : ℝ) := by field_simp
    rw [this]
    linarith
  have hlam_bound : tangentialLambda d l / ((d : ℝ) * (2 * (l : ℝ) + 1)) ≤
      (1 / 2 : ℝ) * (1 + (l : ℝ) / (d : ℝ)) := by
    unfold tangentialLambda
    calc (l : ℝ) * ((l : ℝ) + (d : ℝ) - 2) / ((d : ℝ) * (2 * (l : ℝ) + 1))
        = ((l : ℝ) / (2 * (l : ℝ) + 1)) * (((l : ℝ) + (d : ℝ) - 2) / (d : ℝ)) := by
            field_simp [ne_of_gt hd_pos, ne_of_gt (by positivity : (0 : ℝ) < 2 * (l : ℝ) + 1)]
      _ ≤ (1 / 2 : ℝ) * (((l : ℝ) + (d : ℝ) - 2) / (d : ℝ)) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (1 + (l : ℝ) / (d : ℝ)) := by gcongr
  calc (tangentialLambda d l / (d : ℝ)) *
          ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l)
      ≤ (tangentialLambda d l / (d : ℝ)) *
          (((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) / (2 * (l : ℝ) + 1)) := h1
    _ = (tangentialLambda d l / ((d : ℝ) * (2 * (l : ℝ) + 1))) *
          ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) := by
          field_simp [ne_of_gt hd_pos, ne_of_gt (by positivity : (0 : ℝ) < 2 * (l : ℝ) + 1)]
    _ ≤ (1 / 2 : ℝ) * (1 + (l : ℝ) / (d : ℝ)) *
          ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) := by gcongr

/-- Uniform tangential coefficient bound: for `d ≥ 2` and `l ≥ 1`,
`(Λ_l / d) * ∫_{1/2}^{d/(d+1)} ρ^(2l) dρ ≤ 1`. -/
theorem tangential_coeff_bound {d l : ℕ} (hd : 2 ≤ d) (hl : 1 ≤ l) :
    (tangentialLambda d l / (d : ℝ)) *
        ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l) ≤ 1 := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  calc (tangentialLambda d l / (d : ℝ)) *
          ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l)
      ≤ (1 / 2 : ℝ) * (1 + (l : ℝ) / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) :=
        tangential_coeff_bound_sharp hd hl
    _ = (1 / 2 : ℝ) * ((1 + (l : ℝ) / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1)) := by
        ring
    _ ≤ (1 / 2 : ℝ) * 1 := by
        gcongr
        exact one_add_div_mul_pow_le_one hd1
    _ ≤ 1 := by norm_num

/-- Exact evaluation of the radial log integral `∫_{1/2}^{d/(d+1)} (1 - ρ)⁻¹ dρ = log((d+1)/2)`. -/
theorem integral_one_sub_rho_inv {d : ℕ} (hd : 2 ≤ d) :
    ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), (1 - ρ)⁻¹ =
      Real.log (((d : ℝ) + 1) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsub : ∀ ρ ∈ Set.uIcc (1 / 2 : ℝ) ((d : ℝ) / ((d : ℝ) + 1)), 1 - ρ ≠ 0 := by
    intro ρ hρ
    have hle_end : (1 / 2 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) hd1_pos]
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    rw [Set.uIcc_of_le hle_end] at hρ
    have : (d : ℝ) / ((d : ℝ) + 1) < 1 := (div_lt_one hd1_pos).mpr (by linarith)
    linarith [hρ.2]
  have hderiv : ∀ ρ ∈ Set.uIcc (1 / 2 : ℝ) ((d : ℝ) / ((d : ℝ) + 1)),
      HasDerivAt (fun x => -Real.log (1 - x)) (1 - ρ)⁻¹ ρ := by
    intro ρ hρ
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) ρ := by
      simpa using (hasDerivAt_const ρ (1 : ℝ)).fun_sub (hasDerivAt_id ρ)
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - ρ)) ρ :=
      h1.log (hsub ρ hρ)
    simpa [neg_div] using h2.fun_neg
  have hcont : ContinuousOn (fun ρ : ℝ => (1 - ρ)⁻¹)
      (Set.uIcc (1 / 2 : ℝ) ((d : ℝ) / ((d : ℝ) + 1))) := by
    intro ρ hρ
    exact (continuousAt_const.sub continuousAt_id).inv₀ (hsub ρ hρ) |>.continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1 : 1 - (d : ℝ) / ((d : ℝ) + 1) = ((d : ℝ) + 1)⁻¹ := by field_simp <;> ring
  have h2 : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
  rw [h1, h2, Real.log_inv, Real.log_inv, neg_neg, neg_neg,
      Real.log_div (ne_of_gt hd1_pos) (by norm_num)]

/-- Upper bound `log((d+1)/2) ≤ log(d+2)` for all `d : ℕ`. -/
theorem log_half_succ_le_log_add_two (d : ℕ) :
    Real.log (((d : ℝ) + 1) / 2) ≤ Real.log ((d : ℝ) + 2) := by
  apply Real.log_le_log
  · positivity
  · linarith

end
end R248.ActualSphereScalar

end

/-! ## R248.ActualSphereTauBounds -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

lemma sphereBetaWeight_pos {ρ v:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (hv:v∈Icc 0 1):
    0< sphereBetaWeight ρ v:=by
  unfold sphereBetaWeight
  apply Real.rpow_pos_of_pos
  have hρsq:ρ^2<1:=by nlinarith
  have h:=mul_le_mul_of_nonneg_left hv.2 (sq_nonneg ρ)
  linarith
lemma sphereBetaWeight_contOn {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1):
    ContinuousOn (sphereBetaWeight ρ) (Icc 0 1) :=by
  unfold sphereBetaWeight
  have hf:Continuous (fun v:ℝ=>1-ρ^2*v):=by fun_prop
  exact hf.continuousOn.rpow_const (fun v hv=>Or.inl (by
    have h:=mul_le_mul_of_nonneg_left hv.2 (sq_nonneg ρ)
    have hρsq:ρ^2<1:=by nlinarith
    linarith))
lemma sphereBetaWeight_measurable (ρ:ℝ):Measurable (sphereBetaWeight ρ):=by unfold sphereBetaWeight;fun_prop
lemma sphereBetaWeight_le {ρ v:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (hv:v∈Icc 0 1):
    sphereBetaWeight ρ v≤(1-ρ)^(-(1/2:ℝ)) :=by
  unfold sphereBetaWeight
  apply Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hρ1)
  · have h:=mul_le_mul_of_nonneg_left hv.2 (sq_nonneg ρ)
    nlinarith [sq_nonneg ρ]
  · norm_num
lemma sphereBetaWeight_ge_one {ρ v:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (hv:v∈Icc 0 1):
    1≤ sphereBetaWeight ρ v:=by
  unfold sphereBetaWeight
  calc
    1 = (1:ℝ)^(-(1/2:ℝ)) := (Real.one_rpow _).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_nonpos
      · have h:=mul_le_mul_of_nonneg_left hv.2 (sq_nonneg ρ)
        have hρsq:ρ^2<1:=by nlinarith
        linarith
      · nlinarith [mul_nonneg (sq_nonneg ρ) hv.1]
      · norm_num

def sphereBetaWeightDr (ρ v:ℝ):ℝ :=ρ*v*(1-ρ^2*v)^(-(3/2:ℝ))
def sphereTauDr (d l:ℕ) (ρ:ℝ):ℝ :=
  ∫ v, ((l:ℝ)*(ρ*v)^(l-1)*v*sphereBetaWeight ρ v+
      (ρ*v)^l*sphereBetaWeightDr ρ v) ∂sphereBetaProb d

lemma sphereBetaWeight_hasDeriv {ρ v:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (hv:v∈Icc 0 1):
    HasDerivAt (fun r=>sphereBetaWeight r v) (sphereBetaWeightDr ρ v) ρ := by
  unfold sphereBetaWeight sphereBetaWeightDr
  have hD:0<1-ρ^2*v:=by
    have hh:=mul_le_mul_of_nonneg_left hv.2 (sq_nonneg ρ)
    have hρsq:ρ^2<1:=by nlinarith
    linarith
  have h:=((hasDerivAt_const ρ (1:ℝ)).sub ((hasDerivAt_pow 2 ρ).mul_const v)).rpow_const
    (p:=-(1/2:ℝ)) (Or.inl hD.ne')
  norm_num at h
  convert! h using 1 <;> ring

lemma sphereTau_integrand_hasDeriv (l:ℕ) {ρ v:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (hv:v∈Icc 0 1):
    HasDerivAt (fun r=>sphereBetaWeight r v*(r*v)^l)
      ((l:ℝ)*(ρ*v)^(l-1)*v*sphereBetaWeight ρ v+(ρ*v)^l*sphereBetaWeightDr ρ v) ρ :=by
  have h:= (sphereBetaWeight_hasDeriv hρ hρ1 hv).fun_mul (((hasDerivAt_id ρ).mul_const v).fun_pow l)
  convert! h using 1 <;> simp <;> ring

lemma sphereTau_integrand_contOn (l:ℕ) {a b:ℝ} (ha:0≤ a) (hb:b<1):
    ContinuousOn (fun p:ℝ×ℝ=>sphereBetaWeight p.1 p.2*(p.1*p.2)^l) (Icc a b ×ˢ Icc 0 1) := by
  unfold sphereBetaWeight
  have hD:Continuous (fun p:ℝ×ℝ=>1-p.1^2*p.2):=by fun_prop
  have hpos:∀ p∈Icc a b ×ˢ Icc (0:ℝ) 1,0<1-p.1^2*p.2:=by
    intro p hp
    have hp0:=ha.trans hp.1.1
    have hp1:=hp.1.2.trans_lt hb
    have h:=mul_le_mul_of_nonneg_left hp.2.2 (sq_nonneg p.1)
    have hsq:p.1^2<1:=by nlinarith
    linarith
  exact (hD.continuousOn.rpow_const (fun p hp=>Or.inl (hpos p hp).ne')).mul
    (((continuous_fst.mul continuous_snd).pow l).continuousOn)
lemma sphereTau_integrandDr_contOn (l:ℕ) {a b:ℝ} (ha:0≤ a) (hb:b<1):
    ContinuousOn (fun p:ℝ×ℝ=>(l:ℝ)*(p.1*p.2)^(l-1)*p.2*sphereBetaWeight p.1 p.2+
      (p.1*p.2)^l*sphereBetaWeightDr p.1 p.2) (Icc a b ×ˢ Icc 0 1) := by
  unfold sphereBetaWeight sphereBetaWeightDr
  have hD:Continuous (fun p:ℝ×ℝ=>1-p.1^2*p.2):=by fun_prop
  have hpos:∀ p∈Icc a b ×ˢ Icc (0:ℝ) 1,0<1-p.1^2*p.2:=by
    intro p hp
    have hp0:=ha.trans hp.1.1
    have hp1:=hp.1.2.trans_lt hb
    have h:=mul_le_mul_of_nonneg_left hp.2.2 (sq_nonneg p.1)
    have hsq:p.1^2<1:=by nlinarith
    linarith
  have hP:Continuous (fun p:ℝ×ℝ=>(l:ℝ)*(p.1*p.2)^(l-1)*p.2):=by fun_prop
  have hQ:Continuous (fun p:ℝ×ℝ=>(p.1*p.2)^l):=by fun_prop
  exact (hP.continuousOn.mul (hD.continuousOn.rpow_const (fun p hp=>Or.inl (hpos p hp).ne'))).add
    (hQ.continuousOn.mul ((continuous_fst.mul continuous_snd).continuousOn.mul
      (hD.continuousOn.rpow_const (fun p hp=>Or.inl (hpos p hp).ne'))))

lemma sphereTau_nonneg_le {d:ℕ} (hd:2≤ d) (l:ℕ) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1):
    0≤ sphereTau d l ρ ∧ sphereTau d l ρ≤(1-ρ)^(-(1/2:ℝ))*ρ^l := by
  letI:=sphereBetaProb_probability hd
  rw [sphereTau_beta_prob hd]
  have hi:Integrable (fun v=>sphereBetaWeight ρ v*(ρ*v)^l) (sphereBetaProb d):=sphereBetaProb_integrable_contOn hd
    ((sphereBetaWeight_contOn hρ hρ1).mul ((continuous_const.mul continuous_id).pow l).continuousOn)
    ((sphereBetaWeight_measurable ρ).mul ((measurable_const.mul measurable_id).pow_const l))
  have hnon:0≤ᵐ[sphereBetaProb d] (fun v=>sphereBetaWeight ρ v*(ρ*v)^l):=
    (sphereBetaProb_ae_mem d).mono (fun v hv=>mul_nonneg (sphereBetaWeight_pos hρ hρ1 ⟨hv.1.le,hv.2.le⟩).le
      (pow_nonneg (mul_nonneg hρ hv.1.le) _))
  refine ⟨integral_nonneg_of_ae hnon,?_⟩
  calc
    _≤∫ v:ℝ,(1-ρ)^(-(1/2:ℝ))*ρ^l ∂sphereBetaProb d :=by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [sphereBetaProb_ae_mem d] with v hv
      exact mul_le_mul (sphereBetaWeight_le hρ hρ1 ⟨hv.1.le,hv.2.le⟩)
        (pow_le_pow_left₀ (mul_nonneg hρ hv.1.le) (by nlinarith [mul_le_mul_of_nonneg_left hv.2.le hρ]) _)
        (pow_nonneg (mul_nonneg hρ hv.1.le) _) (Real.rpow_nonneg (sub_nonneg.mpr hρ1.le) _)
    _=_:=by simp [integral_const]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereInverseMoment -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereInverseMass_integral {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,sphereInverseMass d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=(1-ρ^2)⁻¹ := by
  have h:=spherePoisson_mass hd hρ hρ1 v
  have hs:0<1-ρ^2:=by nlinarith
  unfold spherePoissonScalar at h
  simp_rw [div_eq_mul_inv,←Real.rpow_neg (D_rho_pos hρ.le hρ1 (sphereInner_abs_le _ _)).le] at h
  rw [integral_const_mul] at h
  unfold sphereInverseMass
  apply (mul_left_cancel₀ hs.ne')
  rw [mul_inv_cancel₀ hs.ne']
  exact h

lemma sphereInverseMass_integral_deriv {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,sphereInverseMassDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=
      2*ρ/(1-ρ^2)^2 := by
  have hL:=sphereInverseMassIntegral_hasDeriv (by omega) hρ hρ1 v
  have he:(fun r=>∫ u:UnitSphere d,sphereInverseMass d r ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=ᶠ[𝓝 ρ]
      (fun r=>(1-r^2)⁻¹) :=by
    filter_upwards [Ioo_mem_nhds hρ hρ1] with r hr
    exact sphereInverseMass_integral hd hr.1 hr.2 v
  have hs:0<1-ρ^2:=by nlinarith
  have hR:HasDerivAt (fun r=>(1-r^2)⁻¹) (2*ρ/(1-ρ^2)^2) ρ := by
    convert! ((hasDerivAt_const ρ (1:ℝ)).sub (hasDerivAt_pow 2 ρ)).inv hs.ne' using 1 <;>
      simp <;> ring
  exact hL.unique (hR.congr_of_eventuallyEq he)

def sphereInverseMoment (d:ℕ) (ρ t:ℝ):ℝ:=spherePoissonScalar d ρ t / D_rho ρ t

lemma sphereZonalPower_cont {d:ℕ} {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (p:ℝ) (v:UnitSphere d):
    Continuous (fun u:UnitSphere d=>(D_rho ρ ⟪u.1,v.1⟫_ℝ)^p) := by
  have hc:Continuous (fun u:UnitSphere d=>D_rho ρ ⟪u.1,v.1⟫_ℝ):=by unfold D_rho;fun_prop
  exact hc.rpow_const (fun u=>Or.inl (D_rho_pos hρ hρ1 (sphereInner_abs_le u v)).ne')

/-- Exact inverse-distance moment under the actual Poisson probability law,
derived by differentiating its true normalization identity. -/
theorem spherePoisson_inverse_moment {d:ℕ} (hd:3≤ d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,sphereInverseMoment d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d) =
      (1-ρ^2)⁻¹+4*ρ^2/((d:ℝ)*(1-ρ^2)^2) := by
  let s:=1-ρ^2
  let J (u:UnitSphere d):ℝ:=(D_rho ρ ⟪u.1,v.1⟫_ℝ)^(-((d:ℝ)/2)-1)
  let I (u:UnitSphere d):ℝ:=sphereInverseMass d ρ ⟪u.1,v.1⟫_ℝ
  have hs:0< s:=by unfold s;nlinarith
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0< d by omega)
  have hI:Integrable I (sphereProb d):=sphereProb_integrable_cont (by omega)
    (sphereZonalPower_cont hρ.le hρ1 _ v)
  have hJ:Integrable J (sphereProb d):=sphereProb_integrable_cont (by omega)
    (sphereZonalPower_cont hρ.le hρ1 _ v)
  have he:∀ u:UnitSphere d,2*ρ*sphereInverseMassDr d ρ ⟪u.1,v.1⟫_ℝ =
      (d:ℝ)*(s*J u-I u) := by
    intro u
    have hD:=D_rho_pos hρ.le hρ1 (sphereInner_abs_le u v)
    have hDJ : D_rho ρ ⟪u.1,v.1⟫_ℝ * J u=I u:=by
      unfold J I sphereInverseMass
      calc
        _ = (D_rho ρ ⟪u.1,v.1⟫_ℝ)^(1+(-((d:ℝ)/2)-1)) := by
          rw [Real.rpow_add hD,Real.rpow_one]
        _ = _ := by rw [show 1+(-((d:ℝ)/2)-1)= -((d:ℝ)/2) by ring]
    unfold sphereInverseMassDr
    change 2*ρ*((d:ℝ)*(⟪u.1,v.1⟫_ℝ-ρ)*J u)=_
    rw [←hDJ]
    unfold s D_rho
    ring
  have hInt: (∫ u:UnitSphere d,2*ρ*sphereInverseMassDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=
      ∫ u:UnitSphere d,(d:ℝ)*(s*J u-I u) ∂sphereProb d :=
    integral_congr_ae (Eventually.of_forall he)
  rw [integral_const_mul,integral_const_mul,integral_sub (hJ.const_mul _) hI,integral_const_mul,
    sphereInverseMass_integral_deriv hd hρ hρ1 v] at hInt
  change 2*ρ*(2*ρ/s^2)=(d:ℝ)*(s*(∫ u,J u ∂sphereProb d)-(∫ u,I u ∂sphereProb d)) at hInt
  have h0:(∫ u,I u ∂sphereProb d)=s⁻¹:=sphereInverseMass_integral hd hρ hρ1 v
  rw [h0] at hInt
  have hP : ∀ u:UnitSphere d,sphereInverseMoment d ρ ⟪u.1,v.1⟫_ℝ=s*J u := by
    intro u
    have hD:=D_rho_pos hρ.le hρ1 (sphereInner_abs_le u v)
    unfold sphereInverseMoment spherePoissonScalar J s
    rw [Real.rpow_sub hD,Real.rpow_one,Real.rpow_neg hD.le]
    ring
  simp_rw [hP,integral_const_mul]
  change s*(∫ u,J u ∂sphereProb d)=s⁻¹+4*ρ^2/((d:ℝ)*s^2)
  have heq : s*(∫ u,J u ∂sphereProb d)-s⁻¹ = (2*ρ*(2*ρ/s^2))/(d:ℝ) :=
    (eq_div_iff hdR.ne').mpr (by rw [mul_comm];exact hInt.symm)
  have heq2 : (2*ρ*(2*ρ/s^2))/(d:ℝ)=4*ρ^2/((d:ℝ)*s^2) :=by
    field_simp [hs.ne',hdR.ne'] <;> ring
  rw [heq2] at heq
  linarith

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end
