module

public import R356.ActualHarmonicPolynomial
public import R248.ActualSphereParamDeriv
public import R248.ActualSphereFluxIdentity
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! ## R356.ActualHarmonicMean -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1800000

def sphereMean {d:ℕ} (f:Space d→ℝ) (a:Space d) (r:ℝ):ℝ:=
  ∫ u:UnitSphere d,f (a+r • u.1) ∂sphereProb d

lemma sphereMean_hasDeriv {d:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:ContDiff ℝ ⊤ f)
    (a:Space d) (r:ℝ):
    HasDerivAt (sphereMean f a)
      (∫ u:UnitSphere d,⟪u.1,sphereGradient f (a+r • u.1)⟫_ℝ ∂sphereProb d) r:=by
  have hG:Continuous (sphereGradient f):=(contDiff_iff_contDiffAt.mpr (fun _=>
    sphereGradient_contDiffAt hf.contDiffAt (show 1+1≤(⊤:WithTop ℕ∞) by simp)) : ContDiff ℝ 1 (sphereGradient f)).continuous
  unfold sphereMean
  apply sphereParam_hasDeriv hd (x:=r) (a:=r-1) (b:=r+1)
    (F:=fun t u=>f (a+t • u.1))
    (G:=fun t u=>⟪u.1,sphereGradient f (a+t • u.1)⟫_ℝ) (by linarith) (by linarith)
  · exact (hf.continuous.comp (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))).continuousOn
  · exact ((continuous_subtype_val.comp continuous_snd).inner
      (hG.comp (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))))).continuousOn
  · intro s hs u
    have h:=((hasDerivAt_id s).smul_const u.1).const_add a
    have H:=((hf.differentiable (by simp) (a+s • u.1)).hasFDerivAt).comp_hasDerivAt s h
    simpa only [Function.comp_def,id_eq,one_smul,sphere_fderiv_inner,real_inner_comm (sphereGradient f _) u.1] using H

lemma gradient_divergence {d:ℕ} (f:Space d→ℝ) (x:Space d):
    sphereDivergence (sphereGradient f) x=sphereLaplacian f x:=by
  unfold sphereDivergence sphereLaplacian
  simp only [sphereGradient_apply]

/-- Actual spherical mean derivative equals the ordinary ball integral of
the Euclidean Laplacian, with its exact radial factor. -/
theorem sphereMean_deriv_flux {d:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:ContDiff ℝ ⊤ f)
    (a:Space d) {r:ℝ} (hr:0<r):
    (∫ x in ball a r,sphereLaplacian f x)=r^(d-1)*sphereArea d*deriv (sphereMean f a) r:=by
  have hG:ContDiff ℝ 1 (sphereGradient f):=contDiff_iff_contDiffAt.mpr (fun _=>
    sphereGradient_contDiffAt hf.contDiffAt (by simp))
  have h:=sphere_ball_flux_center hd hr hG a
  simp_rw [gradient_divergence] at h
  rw [sphereSurface_integral_eq hd,←(sphereMean_hasDeriv hd hf a r).deriv] at h
  linarith

theorem harmonic_mean_value {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    (a:Space d) {r:ℝ} (hr:0≤r):sphereMean f a r=f a:=by
  have hD:∀ t:ℝ,HasDerivAt (sphereMean f a)
      (∫ u:UnitSphere d,⟪u.1,sphereGradient f (a+t • u.1)⟫_ℝ ∂sphereProb d) t:=
    sphereMean_hasDeriv hd hf.1.smooth a
  have hDer:∀ t>0,deriv (sphereMean f a) t=0:=by
    intro t ht
    have h:=sphereMean_deriv_flux hd hf.1.smooth a ht
    simp only [hf.2,integral_zero] at h
    have hpos:0<t^(d-1)*sphereArea d:=mul_pos (pow_pos ht _) (sphereArea_pos hd)
    exact (mul_eq_zero.mp h.symm).resolve_left hpos.ne'
  have hEq:∀ t>0,sphereMean f a t=sphereMean f a 1:=by
    intro t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
      (fun x _=>(hD x).differentiableAt.differentiableWithinAt) (fun x hx=>hDer x hx) ht (Set.mem_Ioi.mpr (show (0:ℝ)<1 from zero_lt_one))
  have hLim:Tendsto (sphereMean f a ∘ fluxEps) atTop (𝓝 (sphereMean f a 0)):=
    (hD 0).continuousAt.tendsto.comp fluxEps_tendsto
  have h0:sphereMean f a 0=sphereMean f a 1:=
    tendsto_nhds_unique hLim (tendsto_const_nhds.congr (fun n=>(hEq _ (fluxEps_pos n)).symm))
  have hMean:sphereMean f a 0=f a:=by
    unfold sphereMean
    simp [sphereProb_univ hd,Measure.real]
  by_cases he:r=0
  · simpa [he] using hMean
  · exact (hEq r (lt_of_le_of_ne hr (Ne.symm he))).trans (h0.symm.trans hMean)

end
end R356.Actual

end

/-! ## R356.ActualRadialIntegration -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

/-- Genuine radial integrability, with the Euclidean polar Jacobian. -/
theorem radial_integrable {d:ℕ} (hd:0<d) {g:ℝ→ℝ} (hg:Measurable g)
    (hi:IntegrableOn (fun r=>r^(d-1)*g r) (Ioi (0:ℝ))):
    Integrable (fun x:Space d=>g ‖x‖):=by
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
  letI:Nontrivial (Space d):=inferInstance
  let μ:Measure (Space d):=volume
  let ν:=Measure.volumeIoiPow (d-1)
  let G:Set.Ioi (0:ℝ)→ℝ:=fun r=>g r.1
  have hG:Integrable G ν:=by
    unfold ν Measure.volumeIoiPow
    apply (integrable_withDensity_iff_integrable_smul' (E:=ℝ)
      (f:=fun r:Set.Ioi (0:ℝ)=>ENNReal.ofReal (r.1^(d-1))) (by fun_prop)
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mpr
    have hcomp:Integrable (fun r:Set.Ioi (0:ℝ)=>r.1^(d-1)*g r.1) (volume.comap Subtype.val):=
      (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hi
    apply hcomp.congr
    exact Eventually.of_forall (fun r=>by simp [G,ENNReal.toReal_ofReal (pow_nonneg r.2.out.le _)])
  have hprod:Integrable (fun z:UnitSphere d×Set.Ioi (0:ℝ)=>G z.2) (μ.toSphere.prod ν):=by
    apply (integrable_prod_iff' ((hg.comp (measurable_subtype_coe.comp measurable_snd)).aestronglyMeasurable)).mpr
    constructor
    · exact Eventually.of_forall (fun r=>by change Integrable (fun _:UnitSphere d=>G r) μ.toSphere;exact integrable_const _)
    · change Integrable (fun r=>∫ _ : UnitSphere d,‖G r‖ ∂μ.toSphere) ν
      simp_rw [integral_const,smul_eq_mul]
      exact hG.norm.const_mul _
  have hPres:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hPres
  have hcomp:Integrable (fun x:({(0:Space d)}ᶜ:Set (Space d))=>g ‖x.1‖) (μ.comap Subtype.val) := by
    have H:=(hPres.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mpr hprod
    simpa only [Function.comp_def,homeomorphUnitSphereProd_apply_snd_coe,G] using H
  have hrest:IntegrableOn (fun x:Space d=>g ‖x‖) ({0}ᶜ:Set (Space d)) μ:=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mpr hcomp
  simpa [IntegrableOn,μ,restrict_compl_singleton] using hrest

lemma gaussian_radial_integrable {d:ℕ} (hd:0<d) (m:ℕ) {t:ℝ} (ht:0<t):
    Integrable (fun x:Space d=>‖x‖^m*Real.exp (-t*‖x‖^2)):=by
  apply radial_integrable hd (g:=fun r=>r^m*Real.exp (-t*r^2)) (by fun_prop)
  have hi:=integrableOn_rpow_mul_exp_neg_mul_sq ht (s:=(d-1:ℕ)+(m:ℝ)) (by linarith [show (0:ℝ)≤((d-1:ℕ):ℝ)+(m:ℝ) by positivity])
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change r^((d-1:ℕ)+(m:ℝ))*Real.exp (-t*r^2)=r^(d-1)*(r^m*Real.exp (-t*r^2))
  rw [Real.rpow_add hr,Real.rpow_natCast,Real.rpow_natCast]
  ring

/-- A true homogeneous polynomial has a finite angular maximum, and its
homogeneity controls growth over all of Euclidean space. -/
lemma hom_global_bound {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom k f):
    ∃ C>0,∀ x,|f x|≤C*‖x‖^k:=by
  letI:CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C,hC⟩:=(isCompact_univ : IsCompact (univ:Set (UnitSphere d))).exists_bound_of_continuousOn
    (hf.smooth.continuous.comp continuous_subtype_val).continuousOn
  refine ⟨max C 1,by positivity,?_⟩
  intro x
  by_cases hx:x=0
  · subst x
    by_cases hk:k=0
    · subst k
      let u:UnitSphere d:=⟨sphereAxis ⟨0,hd⟩,mem_sphere_zero_iff_norm.mpr (sphereAxis_norm _)⟩
      have he:=sphereHom_degree_zero_const hf u.1
      rw [←he,pow_zero,mul_one]
      exact (hC u (mem_univ _)).trans (le_max_left _ _)
    · have H:=hf.scale 2 (by norm_num) 0
      rw [smul_zero] at H
      have hp:1<(2:ℝ)^k:=one_lt_pow₀ (by norm_num) hk
      have hz:f 0=0:=by nlinarith
      simp [hz,zero_pow hk]
  · let u:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    have he:‖x‖ • u.1=x:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    have hF:f x=‖x‖^k*f u.1:=by rw [←hf.scale _ (norm_pos_iff.mpr hx),he]
    rw [hF,abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC u (mem_univ _)).trans (le_max_left _ _)) (pow_nonneg (norm_nonneg _) _)

lemma shifted_gaussian_integrable {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom k f)
    (a:Space d) {t:ℝ} (ht:0<t):
    Integrable (fun x:Space d=>Real.exp (-t*‖x‖^2)*f (a+x)):=by
  obtain ⟨C,hC,hB⟩:=hom_global_bound hd hf
  let A:=C*(2*(1+‖a‖))^k
  have hI:Integrable (fun x:Space d=>A*(Real.exp (-t*‖x‖^2)+‖x‖^k*Real.exp (-t*‖x‖^2))):=by
    have h0:=gaussian_radial_integrable hd 0 ht
    simp only [pow_zero,one_mul] at h0
    exact (h0.add (gaussian_radial_integrable hd k ht)).const_mul _
  apply hI.mono' (((by fun_prop : Continuous (fun x:Space d=>Real.exp (-t*‖x‖^2))).mul (hf.smooth.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
  filter_upwards with x
  change ‖Real.exp (-t*‖x‖^2)*f (a+x)‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  have hC':0≤C:=hC.le
  have hA:0≤A:=by unfold A;positivity
  have hs:‖a+x‖≤2*(1+‖a‖)*max 1 ‖x‖:=by
    have h1:=le_max_left 1 ‖x‖
    have h2:=le_max_right 1 ‖x‖
    have h3:=norm_add_le a x
    calc
      _≤‖a‖+‖x‖:=h3
      _≤‖a‖*max 1 ‖x‖+max 1 ‖x‖:=add_le_add (by simpa using mul_le_mul_of_nonneg_left h1 (norm_nonneg a)) h2
      _≤_:=by nlinarith [mul_nonneg (norm_nonneg a) (show 0 ≤ max 1 ‖x‖ by positivity)]
  have hpow:‖a+x‖^k≤(2*(1+‖a‖))^k*(1+‖x‖^k):=by
    apply (pow_le_pow_left₀ (norm_nonneg _) hs _).trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h:1≤‖x‖
    · rw [max_eq_right h];linarith
    · rw [max_eq_left (le_of_not_ge h),one_pow];linarith [pow_nonneg (norm_nonneg x) k]
  have hb:|f (a+x)|≤A*(1+‖x‖^k):=
    (hB _).trans (by unfold A;rw [mul_assoc];exact mul_le_mul_of_nonneg_left hpow hC')
  calc
    _≤Real.exp (-t*‖x‖^2)*(A*(1+‖x‖^k)):=mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _=_:=by ring

/-- Exact real harmonic Gaussian mean about every real center. -/
theorem harmonic_gaussian_mean {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    (a:Space d) {t:ℝ} (ht:0<t):
    (∫ x:Space d,Real.exp (-t*‖x‖^2)*f (a+x))=
      f a*(Real.pi/t)^((d:ℝ)/2):=by
  rw [sphere_polar_integral_radial_first hd (shifted_gaussian_integrable hd hf.1 a ht)]
  have hAng (r:ℝ) (hr:0<r):(∫ u:UnitSphere d,Real.exp (-t*‖r • u.1‖^2)*f (a+r • u.1) ∂sphereSurface d)=
      Real.exp (-t*r^2)*sphereArea d*f a:=by
    simp_rw [norm_smul,sphere_unit_norm,mul_one,Real.norm_eq_abs,sq_abs,integral_const_mul]
    rw [sphereSurface_integral_eq hd]
    change Real.exp (-t*r^2)*(sphereArea d*sphereMean f a r)=_
    rw [harmonic_mean_value hd hf a hr.le]
    ring
  have hG:=gaussian_radial_integrable hd 0 ht
  simp only [pow_zero,one_mul] at hG
  have hGauss:=sphere_polar_integral_radial_first hd hG
  have hGauss' : (∫ x:Space d,Real.exp (-t*‖x‖^2))=
      ∫ r in Ioi (0:ℝ),r^(d-1)*(Real.exp (-t*r^2)*sphereArea d):=by
    rw [hGauss]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp [norm_smul,sphere_unit_norm,Real.norm_eq_abs,sq_abs,sphereArea,Measure.real,mul_comm]
  have h1:(∫ r in Ioi (0:ℝ),r^(d-1)*∫ u:UnitSphere d,Real.exp (-t*‖r • u.1‖^2)*f (a+r • u.1) ∂sphereSurface d)=
      ∫ r in Ioi (0:ℝ),f a*(r^(d-1)*(Real.exp (-t*r^2)*sphereArea d)):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change r^(d-1)*(∫ u:UnitSphere d,Real.exp (-t*‖r • u.1‖^2)*f (a+r • u.1) ∂sphereSurface d)=_
    rw [hAng r hr]
    ring
  rw [h1,integral_const_mul,←hGauss',GaussianFourier.integral_rexp_neg_mul_sq_norm ht,finrank_euclideanSpace_fin]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R356.Actual

end

/-! ## R356.ActualHarmonicGaussianTilt -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def tiltedIntegrand {d:ℕ} (f:Space d→ℝ) (t:ℝ) (w:Space d) (z:ℂ) (x:Space d):ℂ:=
  (f x:ℂ)*Complex.exp (-(t:ℂ)*(‖x‖:ℂ)^2+z*(⟪w,x⟫_ℝ:ℂ))

def tiltedGaussian {d:ℕ} (f:Space d→ℝ) (t:ℝ) (w:Space d) (z:ℂ):ℂ:=
  ∫ x,tiltedIntegrand f t w z x

lemma tilted_exp_bound {d:ℕ} {t R:ℝ} (ht:0<t) (hR:0≤R) (w x:Space d) {z:ℂ} (hz:‖z‖≤R):
    ‖Complex.exp (-(t:ℂ)*(‖x‖:ℂ)^2+z*(⟪w,x⟫_ℝ:ℂ))‖≤
      Real.exp ((R*‖w‖)^2/(2*t))*Real.exp (-(t/2)*‖x‖^2):=by
  rw [Complex.norm_exp,←Real.exp_add,Real.exp_le_exp]
  have hi:|⟪w,x⟫_ℝ|≤‖w‖*‖x‖:=abs_real_inner_le_norm _ _
  have hzr:|z.re|≤‖z‖:=Complex.abs_re_le_norm z
  have hp:z.re*⟪w,x⟫_ℝ≤R*‖w‖*‖x‖:=calc
    _≤|z.re*⟪w,x⟫_ℝ|:=le_abs_self _
    _=|z.re| * |⟪w,x⟫_ℝ|:=abs_mul _ _
    _≤R*(‖w‖*‖x‖):=mul_le_mul (hzr.trans hz) hi (abs_nonneg _) hR
    _=_:=by ring
  have hYoung:R*‖w‖*‖x‖≤(R*‖w‖)^2/(2*t)+(t/2)*‖x‖^2:=by
    have hE:R*‖w‖*‖x‖-(t/2)*‖x‖^2≤(R*‖w‖)^2/(2*t):=by
      apply (le_div_iff₀ (show 0<2*t by positivity)).mpr
      nlinarith [sq_nonneg (R*‖w‖-t*‖x‖)]
    linarith
  rw [show -(t:ℂ)*(‖x‖:ℂ)^2=(((-t)*‖x‖^2:ℝ):ℂ) by push_cast;ring,
    Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  linarith

lemma tilted_integrable {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom k f)
    {t:ℝ} (ht:0<t) (w:Space d) (z:ℂ):
    Integrable (tiltedIntegrand f t w z):=by
  obtain ⟨C,hC,hB⟩:=hom_global_bound hd hf
  have hI:Integrable (fun x:Space d=>
      C*Real.exp ((‖z‖*‖w‖)^2/(2*t))*(‖x‖^k*Real.exp (-(t/2)*‖x‖^2))):=
    (gaussian_radial_integrable hd k (by positivity)).const_mul _
  apply hI.mono'
  · unfold tiltedIntegrand
    have hF:=Complex.continuous_ofReal.comp hf.smooth.continuous
    exact (hF.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards with x
    unfold tiltedIntegrand
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _≤(C*‖x‖^k)*(Real.exp ((‖z‖*‖w‖)^2/(2*t))*Real.exp (-(t/2)*‖x‖^2)):=
        mul_le_mul (hB x) (tilted_exp_bound ht (norm_nonneg z) w x le_rfl) (norm_nonneg _) (by positivity)
      _=_:=by ring

theorem tilted_differentiable {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom k f)
    {t:ℝ} (ht:0<t) (w:Space d):Differentiable ℂ (tiltedGaussian f t w):=by
  intro z
  obtain ⟨C,hC,hB⟩:=hom_global_bound hd hf
  let R:=‖z‖+1
  let G:=fun z':ℂ=>fun x:Space d=>tiltedIntegrand f t w z' x*(⟪w,x⟫_ℝ:ℂ)
  let B:=fun x:Space d=>C*‖w‖*Real.exp ((R*‖w‖)^2/(2*t))*(‖x‖^(k+1)*Real.exp (-(t/2)*‖x‖^2))
  have hBInt:Integrable B:=(gaussian_radial_integrable hd (k+1) (by positivity)).const_mul _
  have hM (z':ℂ):Continuous (tiltedIntegrand f t w z'):=by
    unfold tiltedIntegrand
    exact (Complex.continuous_ofReal.comp hf.smooth.continuous).mul (by fun_prop)
  have hG (z':ℂ):Continuous (G z'):= (hM z').mul (by fun_prop)
  have hD (x:Space d) (z':ℂ):HasDerivAt (fun z''=>tiltedIntegrand f t w z'' x) (G z' x) z':=by
    unfold G tiltedIntegrand
    have h:HasDerivAt (fun q:ℂ=> -(t:ℂ)*(‖x‖:ℂ)^2+q*(⟪w,x⟫_ℝ:ℂ)) (⟪w,x⟫_ℝ:ℂ) z':=by
      simpa using ((hasDerivAt_id z').mul_const (⟪w,x⟫_ℝ:ℂ)).const_add (-(t:ℂ)*(‖x‖:ℂ)^2)
    convert (h.cexp.const_mul (f x:ℂ)) using 1
    ring
  have hBd (x:Space d) (z':ℂ) (hz':z'∈ball z 1):‖G z' x‖≤B x:=by
    have hzR:‖z'‖≤R:=by
      have h' := norm_add_le (z'-z) z
      have h'' : ‖z'-z‖<1:=by simpa [mem_ball,dist_eq_norm] using hz'
      unfold R
      simp at h'
      linarith
    unfold G tiltedIntegrand B
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _≤(C*‖x‖^k)*(Real.exp ((R*‖w‖)^2/(2*t))*Real.exp (-(t/2)*‖x‖^2))*(‖w‖*‖x‖):=
        mul_le_mul (mul_le_mul (hB x) (tilted_exp_bound ht (by unfold R;positivity) w x hzR) (norm_nonneg _) (by positivity))
          (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _=_:=by rw [pow_succ];ring
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=tiltedIntegrand f t w) (F':=G) (x₀:=z) (bound:=B) (s:=ball z 1) (ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall (fun z'=>(hM z').aestronglyMeasurable)) (tilted_integrable hd hf ht w z)
    (hG z).aestronglyMeasurable (Eventually.of_forall hBd) hBInt
    (Eventually.of_forall (fun x z' _=>hD x z'))
  exact H.2.differentiableAt

end
end R356.Actual

end

/-! ## R356.ActualHarmonicGaussianFourier -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 3000000

def tiltedFormula {d:ℕ} (k:ℕ) (f:Space d→ℝ) (t:ℝ) (w:Space d) (z:ℂ):ℂ:=
  ((Real.pi/t)^((d:ℝ)/2):ℝ) * (z/(2*(t:ℂ)))^k * (f w:ℂ) *
    Complex.exp (z^2*(‖w‖:ℂ)^2/(4*(t:ℂ)))

lemma tilted_real_positive {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    {t:ℝ} (ht:0<t) (w:Space d) {s:ℝ} (hs:0<s):
    tiltedGaussian f t w (s:ℂ)=tiltedFormula k f t w (s:ℂ):=by
  let a:Space d:=(s/(2*t)) • w
  have ha:0<s/(2*t):=by positivity
  have hSquare (x:Space d):-t*‖x‖^2+s*⟪w,x⟫_ℝ=
      s^2*‖w‖^2/(4*t)-t*‖x-a‖^2:=by
    rw [norm_sub_sq_real]
    unfold a
    rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha,real_inner_comm x w]
    field_simp [ht.ne']
    ring
  have hReal:(∫ x:Space d,f x*Real.exp (-t*‖x‖^2+s*⟪w,x⟫_ℝ))=
      (Real.pi/t)^((d:ℝ)/2)*(s/(2*t))^k*f w*Real.exp (s^2*‖w‖^2/(4*t)):=by
    simp_rw [hSquare,Real.exp_sub]
    have he:(fun x:Space d=>f x*(Real.exp (s^2*‖w‖^2/(4*t))/Real.exp (t*‖x-a‖^2)))=
      fun x=>Real.exp (s^2*‖w‖^2/(4*t))*(Real.exp (-t*‖x-a‖^2)*f x):=by
      funext x
      rw [show -t*‖x-a‖^2=-(t*‖x-a‖^2) by ring,Real.exp_neg]
      ring
    rw [he,integral_const_mul]
    have hShift:(∫ x:Space d,Real.exp (-t*‖x-a‖^2)*f x)=
        ∫ x:Space d,Real.exp (-t*‖x‖^2)*f (a+x):=by
      have H:=integral_add_left_eq_self (μ:=volume) (f:=fun x:Space d=>Real.exp (-t*‖x-a‖^2)*f x) a
      simpa using H.symm
    rw [hShift,harmonic_gaussian_mean hd hf a ht]
    unfold a
    rw [hf.1.scale _ ha]
    ring
  unfold tiltedGaussian tiltedFormula
  have hEq:(fun x=>tiltedIntegrand f t w (s:ℂ) x)=
      (fun x:Space d=>((f x*Real.exp (-t*‖x‖^2+s*⟪w,x⟫_ℝ):ℝ):ℂ)):=by
    funext x
    unfold tiltedIntegrand
    push_cast
    rfl
  rw [hEq,integral_complex_ofReal,hReal]
  push_cast
  rfl

/-- The true polynomial-weighted Gaussian Fourier transform, via a real
translation/mean-value identity and the complex analytic identity theorem. -/
theorem tilted_harmonic_formula {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    {t:ℝ} (ht:0<t) (w:Space d):
    tiltedGaussian f t w=tiltedFormula k f t w:=by
  have hD:=tilted_differentiable hd hf.1 ht w
  have hA:AnalyticOnNhd ℂ (tiltedGaussian f t w) univ:=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hD
  have hB:AnalyticOnNhd ℂ (tiltedFormula k f t w) univ:=by
    apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
    unfold tiltedFormula
    fun_prop
  have hT:Tendsto (fun n:ℕ=>(fluxEps n:ℂ)) atTop (𝓝[≠] (0:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall (fun n=>by simp [(fluxEps_pos n).ne'])⟩
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp fluxEps_tendsto
  have hF:∃ᶠ z in 𝓝[≠] (0:ℂ),tiltedGaussian f t w z=tiltedFormula k f t w z:=
    hT.frequently (Frequently.of_forall (fun n=>tilted_real_positive hd hf ht w (fluxEps_pos n)))
  exact hA.eq_of_frequently_eq hB hF

theorem harmonic_gaussian_fourier {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    {t:ℝ} (ht:0<t) (w:Space d):
    𝓕 (fun x:Space d=>(f x:ℂ)*Complex.exp (-(t:ℂ)*(‖x‖:ℂ)^2)) w=
      ((Real.pi/t)^((d:ℝ)/2):ℝ)*(-Complex.I*Real.pi/(t:ℂ))^k*(f w:ℂ)*
      Complex.exp (-(Real.pi:ℂ)^2*(‖w‖:ℂ)^2/(t:ℂ)):=by
  have h:=congrFun (tilted_harmonic_formula hd hf ht w) (-2*(Real.pi:ℂ)*Complex.I)
  have hF:𝓕 (fun x:Space d=>(f x:ℂ)*Complex.exp (-(t:ℂ)*(‖x‖:ℂ)^2)) w=
      tiltedGaussian f t w (-2*(Real.pi:ℂ)*Complex.I):=by
    rw [Real.fourier_eq']
    unfold tiltedGaussian tiltedIntegrand
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change Complex.exp (↑(-2*Real.pi*⟪x,w⟫_ℝ)*Complex.I)*((f x:ℂ)*Complex.exp (-(t:ℂ)*(‖x‖:ℂ)^2))=_
    rw [←mul_assoc,mul_comm _ (f x:ℂ),mul_assoc,←Complex.exp_add]
    congr 2
    rw [real_inner_comm x w]
    push_cast
    ring
  rw [hF,h,tiltedFormula]
  have htC:(t:ℂ)≠0:=by exact_mod_cast ht.ne'
  have he:((-2:ℂ)*(Real.pi:ℂ)*Complex.I)^2*(‖w‖:ℂ)^2/(4*(t:ℂ))=
      -(Real.pi:ℂ)^2*(‖w‖:ℂ)^2/(t:ℂ):=by
    rw [mul_pow,mul_pow,Complex.I_sq]
    field_simp [htC]
    ring
  rw [he]
  rw [show (-2*(Real.pi:ℂ)*Complex.I)/(2*(t:ℂ))=-Complex.I*Real.pi/(t:ℂ) by field_simp [htC] <;> ring]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R356.Actual

end

/-! ## R356.ActualGammaIntegral -/

@[expose] public section
namespace R356.Actual
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1800000

lemma gamma_kernel_integral {a q:ℝ} (ha:0<a) (hq:0<q):
    (∫ t in Ioi (0:ℝ),t^(a-1)*Real.exp (-q*t))=q^(-a)*Real.Gamma a:=by
  have h:=Real.integral_rpow_mul_exp_neg_mul_Ioi ha hq
  simp only [neg_mul,one_div,Real.inv_rpow hq.le,Real.rpow_neg hq.le] at h ⊢
  exact h

lemma gamma_kernel_integrable {a q:ℝ} (ha:0<a) (hq:0<q):
    IntegrableOn (fun t:ℝ=>t^(a-1)*Real.exp (-q*t)) (Ioi 0):=by
  by_contra h
  have H:=gamma_kernel_integral ha hq
  rw [integral_undef h] at H
  exact (mul_pos (Real.rpow_pos_of_pos hq _) (Real.Gamma_pos_of_pos ha)).ne' H.symm

lemma reciprocal_gamma_integral {a q:ℝ} (ha:0<a) (hq:0<q):
    (∫ t in Ioi (0:ℝ),t^(-a-1)*Real.exp (-q/t))=q^(-a)*Real.Gamma a:=by
  have H:=integral_comp_rpow_Ioi (fun s:ℝ=>s^(a-1)*Real.exp (-q*s)) (p:=-1) (by norm_num)
  calc
    _=(∫ t in Ioi (0:ℝ), (|(-1:ℝ)| * t^((-1:ℝ)-1)) •
        ((t^(-1:ℝ))^(a-1)*Real.exp (-q*t^(-1:ℝ)))):=by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change t^(-a-1)*Real.exp (-q/t)=(|(-1:ℝ)| * t^((-1:ℝ)-1)) • ((t^(-1:ℝ))^(a-1)*Real.exp (-q*t^(-1:ℝ)))
      have ht':0<t:=ht
      rw [smul_eq_mul,abs_neg,abs_one,one_mul,←Real.rpow_mul ht'.le,←mul_assoc,←Real.rpow_add ht']
      rw [show (-1:ℝ)-1+(-1)*(a-1)= -a-1 by ring,Real.rpow_neg_one,div_eq_mul_inv]
    _=_:=H.trans (gamma_kernel_integral ha hq)

lemma reciprocal_gamma_integrable {a q:ℝ} (ha:0<a) (hq:0<q):
    IntegrableOn (fun t:ℝ=>t^(-a-1)*Real.exp (-q/t)) (Ioi 0):=by
  by_contra h
  have H:=reciprocal_gamma_integral ha hq
  rw [integral_undef h] at H
  exact (mul_pos (Real.rpow_pos_of_pos hq _) (Real.Gamma_pos_of_pos ha)).ne' H.symm

def timeCut (n:ℕ):Set ℝ:=Icc (1/((n:ℝ)+1)) ((n:ℝ)+1)
lemma timeCut_measurable (n:ℕ):MeasurableSet (timeCut n):=measurableSet_Icc
lemma timeCut_subset (n:ℕ):timeCut n⊆Ioi (0:ℝ):=fun _ ht=>lt_of_lt_of_le (by positivity) ht.1

/-- Monotone exhaustion of all positive times, genuinely both ends. -/
theorem timeCut_tendsto_integral {g:ℝ→ℝ} (hg:IntegrableOn g (Ioi 0)):
    Tendsto (fun n=>∫ t in timeCut n,g t) atTop (𝓝 (∫ t in Ioi (0:ℝ),g t)):=by
  let μ:Measure ℝ:=volume.restrict (Ioi 0)
  have hG:Integrable g μ:=hg
  have hInt (n:ℕ): (∫ t,(timeCut n).indicator g t ∂μ)=∫ t in timeCut n,g t:=by
    rw [integral_indicator (timeCut_measurable n),Measure.restrict_restrict (timeCut_measurable n)]
    rw [inter_eq_left.mpr (timeCut_subset n)]
  simp_rw [←hInt]
  apply tendsto_integral_of_dominated_convergence (fun t=>|g t|)
  · intro n
    exact hG.aestronglyMeasurable.indicator (timeCut_measurable n)
  · exact hG.norm
  · intro n
    exact Eventually.of_forall (fun t=>by by_cases ht:t∈timeCut n <;> simp [ht,Real.norm_eq_abs])
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht':0<t:=ht
    have hA:∀ᶠ n:ℕ in atTop,t∈timeCut n:=by
      have hL:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0):=R248.Actual.fluxEps_tendsto
      have hR:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      filter_upwards [hL.eventually_lt_const ht',hR.eventually_ge_atTop t] with n h1 h2
      exact ⟨h1.le,h2⟩
    exact tendsto_const_nhds.congr' (hA.mono fun n hn=>(indicator_of_mem hn _).symm)

end
end R356.Actual

end
