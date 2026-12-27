module

public import R248.ActualSphereInverseMoment
public import R248.ActualShellResponse
public import R248.ActualCubeLowerLaw
public import R248.ActualSphereGreenRegular
public import R245.ActualLowerComplete
public import Mathlib.MeasureTheory.Function.Jacobian
public import R248.ActualFullNorm
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.CompactOpen

/-! ## R248.ActualCubeSharpLower -/

@[expose] public section

/-! Large-dimensional actual cube lower. The pointwise response and
the shell Fourier/convolution bridge are kernel-proved, not assumptions. -/
namespace R248.Actual
open Real MeasureTheory Set Filter Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def cubeLowerCoeff:ℝ:=(5/16:ℝ)*(sharpLowerCoeff/2)

theorem cubeLowerCoeff_pos:0< cubeLowerCoeff:=by
  unfold cubeLowerCoeff
  exact mul_pos (by norm_num) (div_pos sharpLowerCoeff_pos (by norm_num))

theorem cube_full_scalar_large_lower {n:ℕ}
    (hd:ShellDimensionGood (n+1))
    (hRoom:0≤ lacunaryUniversal*Real.sqrt (shellCount (n+1))-2309)
    (hAbsorb:(sharpLowerCoeff/2)*Real.sqrt (Real.log (((n+1:ℕ):ℝ)+2))
      ≤ lacunaryUniversal*Real.sqrt (shellCount (n+1))-2309) (p:OscExponent):
    ENNReal.ofReal (cubeLowerCoeff*Real.sqrt (Real.log (((n+1:ℕ):ℝ)+2)))≤
      fullRieszNorm (d:=n+1) (by omega) .cube p 0:=by
  let d:=n+1
  let K:=shellCount d
  let L:=shellFrequencyCap d
  let j:Fin d:=⟨1,by have H:=hd.1;omega⟩
  have hij:(0:Fin d)≠j:=by
    intro h
    have H:=congrArg Fin.val h
    change 0=1 at H
    omega
  obtain ⟨hL,hLd,hMargin,hDim,hsep⟩:=shell_dimension_parameters hd
  have hD:256≤ d:=hd.1
  have hFreq:∀ k∈range K,shellFrequency .cube k≤ L:=fun k hk=>
    shellCount_frequency (by omega :2≤ d) hd.2.2.1 .cube hk
  have hm:∀ k∈range K,8/Real.sqrt (d:ℝ)≤1/(4000*(shellFrequency .cube k)^2):=by
    intro k hk
    apply hMargin.trans
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos (shellFrequency_pos .cube k)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shellFrequency_pos .cube k).le (hFreq k hk) 2) (by norm_num))
  have hDim':∀ k∈range K,1/(d:ℝ)≤1/(2000*(shellFrequency .cube k)^2):=by
    intro k hk
    apply hDim.trans
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos (shellFrequency_pos .cube k)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shellFrequency_pos .cube k).le (hFreq k hk) 2) (by norm_num))
  let a:=fun k s=>shellCoeff (shellFrequency .cube k) s 0 j
  have hCoeff:∀ s:ℝ,|s-1| ≤ 8/Real.sqrt (d:ℝ)→ ∀ k∈range K,(1/2000:ℝ)≤ a k s ∧ a k s≤3/10:=by
    intro s hs k hk
    exact shellCoeff_bounds hD (shellFrequency_ge_one .cube k) (hm k hk) (hDim' k hk)
      ((shellWindow_mem_iff d s).mpr hs) hij
  have hLip:∀ s t:ℝ,|s-1| ≤ 8/Real.sqrt (d:ℝ)→ |t-1| ≤ 8/Real.sqrt (d:ℝ)→
    ∀ k∈range K,|a k s-a k t| ≤ 100*(1+Real.sqrt (d:ℝ)*shellFrequency .cube k)*|s-t| :=by
    intro s t hs ht k hk
    exact shellCoeff_lipschitz hD (shellFrequency_ge_one .cube k) (hm k hk) (hDim' k hk)
      ((shellWindow_mem_iff d s).mpr hs) ((shellWindow_mem_iff d t).mpr ht) hij
  let r₀:=Real.sqrt ((d:ℝ)/3)
  have hr:0< r₀:=by unfold r₀;positivity
  let f:=shellInput (n:=n) .cube K hr
  have hApprox:=cubeShell_frozen_approx hD K hL hLd hFreq hsep a
    (by norm_num :0<(1/2000:ℝ)) (by norm_num :0<(3/10:ℝ)) (by norm_num :0≤(100:ℝ)) (by norm_num :0≤(300:ℝ))
    hCoeff hLip (fun s u _ hs hv=>actual_shell_uniform_response hD .cube K hr
      ((shellWindow_mem_iff d s).mpr hs) hL hLd hFreq hMargin hDim u j hij hv)
  dsimp only at hApprox
  rw [show (300:ℝ)+30*(3/10:ℝ)+20*100=2309 by norm_num] at hApprox
  have hC:∀ v∈transverseGood n,∀ k∈range K,(1/2000:ℝ)≤ a k (Real.sqrt (transverseSquare v)) ∧
    a k (Real.sqrt (transverseSquare v))≤3/10:=by
    intro v hv k hk
    apply hCoeff _ _ k hk
    exact (transverseGood_sqrt_deviation hv).le.trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  have H:=cube_actual_lacunary_receiver hD f (shellInput_bounded .cube K hr) (shellInput_support .cube K hr)
    K (fun v k=>a k (Real.sqrt (transverseSquare v))) (by norm_num :0<(1/2000:ℝ))
    (by norm_num :0<(3/10:ℝ)) (by norm_num :0≤(2309:ℝ)) hC hRoom hApprox p
  refine (ENNReal.ofReal_le_ofReal ?_).trans H
  unfold cubeLowerCoeff
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hAbsorb (by norm_num)

end
end R248.Actual

end

/-! ## R248.ActualSphereGaussianLaw -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 800000

def sphereGaussCoord (d:ℕ) (x:R245.HeatSpace d):ℝ:=R245.heatKernel d (1/2) 0 x
def sphereGauss (d:ℕ) (x:Space d):ℝ:=sphereGaussCoord d ((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm x)
def sphereGaussRadial (d:ℕ) (r:ℝ):ℝ:=(2*Real.pi)^(-(d:ℝ)/2)*Real.exp (-r^2/2)
def sphereGaussCoordProb (d:ℕ):Measure (R245.HeatSpace d):=
  volume.withDensity (fun x=>ENNReal.ofReal (sphereGaussCoord d x))

lemma sphereGaussCoord_nonneg (d:ℕ) (x:R245.HeatSpace d):0≤ sphereGaussCoord d x:=R245.heatKernel_nonneg _ _ _
lemma sphereGaussCoord_measurable (d:ℕ):Measurable (sphereGaussCoord d):=by
  unfold sphereGaussCoord R245.heatKernel R245.heat1
  fun_prop
lemma sphereGaussCoord_integrable (d:ℕ):Integrable (sphereGaussCoord d):=
  R245.heatKernel_integrable _ _ (by norm_num)
lemma sphereGaussCoord_mass (d:ℕ):∫ x,sphereGaussCoord d x=1:=R245.heatKernel_mass _ _ (by norm_num)
lemma sphereGaussCoordProb_probability (d:ℕ):IsProbabilityMeasure (sphereGaussCoordProb d) :=by
  refine ⟨?_⟩
  unfold sphereGaussCoordProb
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (sphereGaussCoord_integrable d)
      (Eventually.of_forall (sphereGaussCoord_nonneg d)),sphereGaussCoord_mass,ENNReal.ofReal_one]

lemma sphereGaussCoordProb_integral (d:ℕ) (f:R245.HeatSpace d→ℝ):
    (∫ x,f x ∂sphereGaussCoordProb d)=∫ x,sphereGaussCoord d x*f x:=by
  unfold sphereGaussCoordProb
  rw [integral_withDensity_eq_integral_toReal_smul (sphereGaussCoord_measurable d).ennreal_ofReal
    (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>by dsimp only;rw [ENNReal.toReal_ofReal (sphereGaussCoord_nonneg d x),smul_eq_mul])

lemma sphereGauss_eq_radial (d:ℕ) (x:Space d):sphereGauss d x=sphereGaussRadial d ‖x‖ :=by
  unfold sphereGauss sphereGaussCoord sphereGaussRadial
  rw [R245.heatKernel_exp (1/2:ℝ) 0 _ (by norm_num),sub_zero]
  have hrad:R245.radiusSq ((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm x)=‖x‖^2:=by
    unfold R245.radiusSq
    exact (sphere_normSq_coords x).symm
  rw [hrad]
  congr 1 <;> ring_nf

lemma sphereGauss_integrable (d:ℕ):Integrable (sphereGauss d):=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
    ((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm).measurableEmbedding).mpr (sphereGaussCoord_integrable d)
lemma sphereGauss_mass (d:ℕ):∫ x,sphereGauss d x=1:=by
  unfold sphereGauss
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp
    ((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm).measurableEmbedding,sphereGaussCoord_mass]

lemma sphereGauss_radial_normalization {d:ℕ} (hd:0< d):
    (∫ r in Ioi (0:ℝ),r^(d-1)*sphereGaussRadial d r)*sphereArea d=1 :=by
  have h:=sphereGauss_mass d
  rw [sphere_polar_integral_radial_first hd (sphereGauss_integrable d)] at h
  simp_rw [sphereGauss_eq_radial,norm_smul,Real.norm_eq_abs,sphere_unit_norm,mul_one] at h
  have he:(∫ r in Ioi (0:ℝ),r^(d-1)*(∫ u:UnitSphere d,sphereGaussRadial d |r| ∂sphereSurface d))=
      ∫ r in Ioi (0:ℝ),(r^(d-1)*sphereGaussRadial d r)*sphereArea d :=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [abs_of_pos hr,integral_const,smul_eq_mul]
    unfold sphereArea
    ring
  rw [he,integral_mul_const] at h
  exact h

/-- A true radially normalized Gaussian has the same direction law as the
unit sphere, for every bounded continuous scalar test of a coordinate. -/
theorem sphereGauss_direction_law {d:ℕ} (hd:0< d) (i:Fin d) {f:ℝ→ℝ} (hf:Continuous f)
    {M:ℝ} (hM:∀ z,‖f z‖≤ M):
    (∫ x:Space d,sphereGauss d x*f (Real.sqrt (d:ℝ)*x i/‖x‖))=
      ∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d :=by
  have hi:Integrable (fun x:Space d=>sphereGauss d x*f (Real.sqrt (d:ℝ)*x i/‖x‖)):=by
    have hh:Measurable (fun x:Space d=>sphereGauss d x*f (Real.sqrt (d:ℝ)*x i/‖x‖)):=by
      simp_rw [sphereGauss_eq_radial]
      unfold sphereGaussRadial
      exact (measurable_const.mul ((measurable_norm.pow_const 2 |>.neg.div_const 2).exp)).mul
        (hf.measurable.comp ((measurable_const.mul (sphere_coord_proj_contDiff (n:=1) i).continuous.measurable).div measurable_norm))
    apply ((sphereGauss_integrable d).mul_const M).mono' hh.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [norm_mul,Real.norm_of_nonneg (show 0≤ sphereGauss d x from sphereGaussCoord_nonneg d _)]
    exact mul_le_mul_of_nonneg_left (hM _) (sphereGaussCoord_nonneg d _)
  rw [sphere_polar_integral_radial_first hd hi]
  let A:=∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d
  have he : ∀ r∈Ioi (0:ℝ),r^(d-1)*(∫ u:UnitSphere d,sphereGauss d (r • u.1)*
    f (Real.sqrt (d:ℝ)*(r • u.1) i/‖r • u.1‖) ∂sphereSurface d)=
      (r^(d-1)*sphereGaussRadial d r)*(sphereArea d*A) :=by
    intro r hr
    have hr0:0< r:=hr
    have hpoint (u:UnitSphere d):sphereGauss d (r • u.1)*
      f (Real.sqrt (d:ℝ)*(r • u.1) i/‖r • u.1‖)=sphereGaussRadial d r*f (Real.sqrt (d:ℝ)*u.1 i) :=by
      rw [sphereGauss_eq_radial,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,sphere_unit_norm,mul_one]
      change sphereGaussRadial d r*f (Real.sqrt (d:ℝ)*(r*u.1 i)/r)=_
      rw [show Real.sqrt (d:ℝ)*(r*u.1 i)/r=Real.sqrt (d:ℝ)*u.1 i by field_simp [hr0.ne'] <;> ring]
    simp_rw [hpoint,integral_const_mul]
    rw [sphereSurface_integral_eq hd]
    unfold A
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_mul_const]
  have h:=sphereGauss_radial_normalization hd
  change (∫ r in Ioi (0:ℝ),r^(d-1)*sphereGaussRadial d r)*(sphereArea d*A)=A
  rw [←mul_assoc,h,one_mul]

lemma sphereGaussCoord_direction_law {d:ℕ} (hd:0< d) (i:Fin d) {f:ℝ→ℝ} (hf:Continuous f)
    {M:ℝ} (hM:∀ z,‖f z‖≤ M):
    (∫ x:R245.HeatSpace d,f (Real.sqrt (d:ℝ)*x i/Real.sqrt (R245.radiusSq x)) ∂sphereGaussCoordProb d)=
      ∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d :=by
  rw [sphereGaussCoordProb_integral]
  have h:=sphereGauss_direction_law hd i hf hM
  unfold sphereGauss at h
  have he:(fun x:Space d=>sphereGaussCoord d (((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm) x)*
    f (Real.sqrt (d:ℝ)*x i/‖x‖))=
    fun x:Space d=>sphereGaussCoord d (((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm) x)*
      f (Real.sqrt (d:ℝ)*(((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm) x) i/
        Real.sqrt (R245.radiusSq (((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm) x))) :=by
    funext x
    have hrad:R245.radiusSq (((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm) x)=‖x‖^2:=(sphere_normSq_coords x).symm
    rw [hrad,Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [he] at h
  have hc:=(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp
    ((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm).measurableEmbedding
    (fun x:R245.HeatSpace d=>sphereGaussCoord d x*f (Real.sqrt (d:ℝ)*x i/Real.sqrt (R245.radiusSq x)))
  rw [hc] at h
  exact h

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereGaussianProduct -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

def sphereNormal:Measure ℝ:=gaussianReal 0 1
local instance sphereNormal_probability : IsProbabilityMeasure sphereNormal := by unfold sphereNormal;infer_instance
def sphereNormalPi (d:ℕ):Measure (R245.HeatSpace d):=Measure.pi (fun _=>sphereNormal)

lemma sphereNormal_heat1 (x:ℝ):R245.heat1 (1/2) 0 x=gaussianPDFReal 0 1 x:=by
  rw [R245.heat1_pdf (1/2:ℝ) 0 x (by norm_num)]
  congr 1
  norm_num

lemma sphereGaussCoordProb_eq_pi (d:ℕ):sphereGaussCoordProb d=sphereNormalPi d :=by
  unfold sphereNormalPi
  symm
  apply Measure.pi_eq
  intro s hs
  unfold sphereGaussCoordProb
  have hS:MeasurableSet (Set.pi Set.univ s):=MeasurableSet.pi (Set.to_countable _) (fun i _=>hs i)
  rw [withDensity_apply _ hS,←ofReal_integral_eq_lintegral_ofReal (sphereGaussCoord_integrable d).integrableOn
    (Eventually.of_forall (sphereGaussCoord_nonneg d)),←integral_indicator hS]
  have he : (Set.pi Set.univ s).indicator (sphereGaussCoord d)=
      fun x:R245.HeatSpace d=>∏ i:Fin d,(s i).indicator (R245.heat1 (1/2) 0) (x i) :=by
    funext x
    by_cases hx:x∈Set.pi Set.univ s
    · rw [indicator_of_mem hx]
      unfold sphereGaussCoord R245.heatKernel
      apply Finset.prod_congr rfl
      intro i hi
      rw [indicator_of_mem (hx i (mem_univ i))]
      rfl
    · rw [indicator_of_notMem hx]
      obtain ⟨i,hi⟩:∃ i:Fin d,x i∉s i:=by
        by_contra! h
        exact hx (fun i hi=>h i)
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  rw [he,integral_fin_nat_prod_volume_eq_prod,ENNReal.ofReal_prod_of_nonneg
    (fun i _=>integral_nonneg (fun x=>indicator_nonneg (fun y _=>R245.heat1_nonneg _ _ _) _))]
  apply Finset.prod_congr rfl
  intro i hi
  rw [integral_indicator (hs i)]
  unfold sphereNormal
  rw [gaussianReal_apply_eq_integral _ (by norm_num: (1:ℝ≥0)≠0)]
  simp_rw [sphereNormal_heat1]

lemma sphereNormal_integral_density (f:ℝ→ℝ):
    ∫ x,f x ∂sphereNormal=∫ x,R245.heat1 (1/2) 0 x*f x:=by
  unfold sphereNormal
  rw [gaussianReal_of_var_ne_zero _ (by norm_num: (1:ℝ≥0)≠0),
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (Eventually.of_forall (fun _=>gaussianPDF_lt_top))]
  simp_rw [toReal_gaussianPDF,←sphereNormal_heat1,smul_eq_mul]

lemma sphereNormal_second : ∫ x:ℝ,x^2 ∂sphereNormal=1:=by
  simpa [sphereNormal] using R245.gaussian_second 0 1
lemma sphereNormal_fourth : ∫ x:ℝ,x^4 ∂sphereNormal=3:=by
  simpa [sphereNormal] using R245.gaussian_fourth_centered 1

lemma sphereNormal_integrable_pow (k:ℕ):Integrable (fun x:ℝ=>x^k) sphereNormal :=by
  have h:MemLp id (k:ℝ≥0∞) sphereNormal:=memLp_id_gaussianReal (μ:=0) (v:=1) (k:ℝ≥0)
  refine h.integrable_norm_pow'.mono' (continuous_id.pow k).aestronglyMeasurable ?_
  exact Eventually.of_forall (fun x=>by simp [Real.norm_eq_abs,abs_pow])

lemma sphereNormal_centered_mean : ∫ x:ℝ,x^2-1 ∂sphereNormal=0:=by
  rw [integral_sub (sphereNormal_integrable_pow 2) (integrable_const _),sphereNormal_second,integral_const]
  simp [sphereNormal]
lemma sphereNormal_centered_var : ∫ x:ℝ,(x^2-1)^2 ∂sphereNormal=2:=by
  have hi2:=sphereNormal_integrable_pow 2
  have hi4:=sphereNormal_integrable_pow 4
  have h:(fun x:ℝ=>(x^2-1)^2)=(fun x=>x^4-2*x^2+1):=by funext x;ring
  rw [h]
  have ha:=integral_add (hi4.sub (hi2.const_mul 2)) (integrable_const (μ:=sphereNormal) (1:ℝ))
  have hb:=integral_sub hi4 (hi2.const_mul 2)
  rw [show (∫ x:ℝ,x^4-2*x^2+1 ∂sphereNormal)=
    (∫ x:ℝ,x^4-2*x^2 ∂sphereNormal)+(∫ _x:ℝ,1 ∂sphereNormal) from ha,
    show (∫ x:ℝ,x^4-2*x^2 ∂sphereNormal)=
    (∫ x:ℝ,x^4 ∂sphereNormal)-(∫ x:ℝ,2*x^2 ∂sphereNormal) from hb,
    integral_const_mul,sphereNormal_second,sphereNormal_fourth,integral_const]
  norm_num [sphereNormal]

-- Factorization and variance are genuine moments of the finite product law.
lemma sphereNormal_centered_integrable : Integrable (fun x:ℝ=>x^2-1) sphereNormal :=
  (sphereNormal_integrable_pow 2).sub (integrable_const _)
lemma sphereNormal_centered_sq_integrable:Integrable (fun x:ℝ=>(x^2-1)^2) sphereNormal :=by
  have h:(fun x:ℝ=>(x^2-1)^2)=(fun x=>x^4-2*x^2+1):=by funext x;ring
  rw [h]
  exact ((sphereNormal_integrable_pow 4).sub ((sphereNormal_integrable_pow 2).const_mul 2)).add (integrable_const _)

lemma sphereNormalPi_centered_sq_cross_integrable {d:ℕ} (i j:Fin d):
    Integrable (fun x:R245.HeatSpace d=>(x i^2-1)*(x j^2-1)) (sphereNormalPi d) :=by
  classical
  by_cases hij:i=j
  · subst j
    let F (k:Fin d) (x:ℝ):ℝ:=if k=i then (x^2-1)^2 else 1
    have hI (k:Fin d):Integrable (F k) sphereNormal :=by
      by_cases hk:k=i
      · subst k;simpa [F] using sphereNormal_centered_sq_integrable
      · simpa [F,hk] using (integrable_const (μ:=sphereNormal) (1:ℝ))
    have h:=Integrable.fin_nat_prod hI
    have he:(fun x:R245.HeatSpace d=>∏ k,F k (x k))=(fun x=>(x i^2-1)*(x i^2-1)):=by
      funext x
      simp [F,Finset.prod_ite_eq',pow_two]
    rw [he] at h
    exact h
  · let F (k:Fin d) (x:ℝ):ℝ:=if k=i ∨ k=j then x^2-1 else 1
    have hI (k:Fin d):Integrable (F k) sphereNormal :=by
      by_cases hk:k=i∨k=j
      · simpa [F,hk] using sphereNormal_centered_integrable
      · simpa [F,hk] using (integrable_const (μ:=sphereNormal) (1:ℝ))
    have h:=Integrable.fin_nat_prod hI
    have he:(fun x:R245.HeatSpace d=>∏ k,F k (x k))=(fun x=>(x i^2-1)*(x j^2-1)):=by
      funext x
      rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hj:j∈(Finset.univ.erase i:Finset (Fin d)):=Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩
      rw [←Finset.mul_prod_erase _ _ hj]
      have h0:∏ k∈(Finset.univ.erase i).erase j,F k (x k)=1:=by
        apply Finset.prod_eq_one
        intro k hk
        have hki:=Finset.mem_erase.mp (Finset.mem_erase.mp hk).2
        simp [F,hki.1,(Finset.mem_erase.mp hk).1]
      simp [F,h0,hij,Ne.symm hij]
    rw [he] at h
    exact h

lemma sphereNormalPi_centered_sq_cross {d:ℕ} (i j:Fin d):
    (∫ x:R245.HeatSpace d,(x i^2-1)*(x j^2-1) ∂sphereNormalPi d)=if i=j then 2 else 0 :=by
  classical
  by_cases hij:i=j
  · subst j
    rw [if_pos rfl]
    have he:(fun x:R245.HeatSpace d=>(x i^2-1)*(x i^2-1))=
        fun x=>∏ k:Fin d,if k=i then (x k^2-1)^2 else 1:=by
      funext x
      simp [Finset.prod_ite_eq',pow_two]
    unfold sphereNormalPi
    rw [he,integral_fin_nat_prod_eq_prod (fun k x=>if k=i then (x^2-1)^2 else 1)]
    have he2 (k:Fin d):(∫ x:ℝ,if k=i then (x^2-1)^2 else 1 ∂sphereNormal)=(if k=i then (2:ℝ) else 1):=by
      split_ifs with hk
      · simp [hk,sphereNormal_centered_var]
      · simp [hk]
    simp_rw [he2]
    simp [Finset.prod_ite_eq']
  · rw [if_neg hij]
    have he:(fun x:R245.HeatSpace d=>(x i^2-1)*(x j^2-1))=
        fun x=>∏ k:Fin d,(if k=i then x k^2-1 else 1)*(if k=j then x k^2-1 else 1):=by
      funext x
      rw [Finset.prod_mul_distrib]
      simp [Finset.prod_ite_eq']
    unfold sphereNormalPi
    rw [he,integral_fin_nat_prod_eq_prod (fun k x=>(if k=i then x^2-1 else 1)*(if k=j then x^2-1 else 1))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hij,sphereNormal_centered_mean]

theorem sphereNormalPi_radius_variance (d:ℕ):
    (∫ x:R245.HeatSpace d,(R245.radiusSq x-(d:ℝ))^2 ∂sphereNormalPi d)=2*(d:ℝ) :=by
  have he:(fun x:R245.HeatSpace d=>(R245.radiusSq x-(d:ℝ))^2)=
      fun x=>∑ i:Fin d,∑ j:Fin d,(x i^2-1)*(x j^2-1):=by
    funext x
    unfold R245.radiusSq
    rw [←Finset.sum_mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,pow_two]
  rw [he,integral_finsetSum _ (fun i hi=>integrable_finsetSum _ (fun j hj=>sphereNormalPi_centered_sq_cross_integrable i j))]
  simp_rw [integral_finsetSum _ (fun j hj=>sphereNormalPi_centered_sq_cross_integrable _ j),sphereNormalPi_centered_sq_cross]
  simp [Finset.sum_ite_eq',mul_comm]

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereCoordinateDensity -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000

local instance normalProb : IsProbabilityMeasure sphereNormal:=by unfold sphereNormal;infer_instance
local instance normalPiProb (d:ℕ):IsProbabilityMeasure (sphereNormalPi d):=by unfold sphereNormalPi;infer_instance

def sphereZMap (D s x:ℝ):ℝ:=Real.sqrt D*x/Real.sqrt (x^2+s^2)
def sphereZInverse (D s z:ℝ):ℝ:=s*z/Real.sqrt (D-z^2)
def sphereZInverseDr (D s z:ℝ):ℝ:=s*D/(Real.sqrt (D-z^2))^3

lemma sphereZInverse_hasDeriv {D s z:ℝ} (hz:0< D-z^2):
    HasDerivAt (sphereZInverse D s) (sphereZInverseDr D s z) z :=by
  have h:=((hasDerivAt_id z).const_mul s).div
    (sphereAngularSqrt_hasDeriv hz) (Real.sqrt_ne_zero'.mpr hz)
  unfold sphereZInverse sphereZInverseDr
  convert! h using 1
  simp only [id_eq,one_mul,mul_one]
  let r:=Real.sqrt (D-z^2)
  have hr:r≠0:=Real.sqrt_ne_zero'.mpr hz
  have hr2:r^2=D-z^2:=Real.sq_sqrt hz.le
  change s*D/r^3=(s*r-s*z*(-z/r))/r^2
  calc
    _=(s*r^2+s*z^2)/r^3:=by rw [hr2];congr 1;ring
    _=_:=by field_simp [hr] <;> ring

lemma sphereZMap_inverse {D s z:ℝ} (hD:0< D) (hs:0< s) (hz:0< D-z^2):
    sphereZMap D s (sphereZInverse D s z)=z :=by
  let r:=Real.sqrt (D-z^2)
  let R:=Real.sqrt D
  have hr:0< r:=Real.sqrt_pos.mpr hz
  have hR:0< R:=Real.sqrt_pos.mpr hD
  have hr2:r^2=D-z^2:=Real.sq_sqrt hz.le
  have hR2:R^2=D:=Real.sq_sqrt hD.le
  change R*(s*z/r)/Real.sqrt ((s*z/r)^2+s^2)=z
  have he: (s*z/r)^2+s^2=(s*R/r)^2:=by
    field_simp [hr.ne']
    nlinarith [congrArg (fun y:ℝ=>s^2*y) hr2,congrArg (fun y:ℝ=>s^2*y) hR2]
  rw [he,Real.sqrt_sq (by positivity)]
  field_simp [hr.ne',hR.ne',hs.ne'] <;> ring

def sphereDensityConst :ℝ:=(Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(16:ℝ)^2/2)/2
lemma sphereDensityConst_pos :0< sphereDensityConst:=by unfold sphereDensityConst;positivity

lemma sphereNormal_heat1_lower {x:ℝ} (hx:|x|≤16):
    2*sphereDensityConst≤ R245.heat1 (1/2) 0 x :=by
  unfold sphereDensityConst R245.heat1
  have hx2:x^2≤16^2:=by nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
  have harg:-(16:ℝ)^2/2≤-(x-0)^2/(4*(1/2:ℝ)):=by norm_num;linarith
  have he:4*Real.pi*(1/2:ℝ)=2*Real.pi:=by ring
  rw [he,show 2*((Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(16:ℝ)^2/2)/2)=
    (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(16:ℝ)^2/2) by ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity)

lemma sphereZInverse_bounds {D s z:ℝ} (hD:64≤ D) (hs:0< s)
    (hs0:Real.sqrt D/2≤ s) (hs1:s≤2*Real.sqrt D) (hz:|z|≤4):
    |sphereZInverse D s z|≤16 ∧ 1/2≤ sphereZInverseDr D s z :=by
  let R:=Real.sqrt D
  let r:=Real.sqrt (D-z^2)
  have hd:0< D:=by linarith
  have hz2:z^2≤16:=by nlinarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have hR:0< R:=Real.sqrt_pos.mpr hd
  have hr:0< r:=Real.sqrt_pos.mpr (by linarith)
  have hr2:r^2=D-z^2:=Real.sq_sqrt (by linarith)
  have hR2:R^2=D:=Real.sq_sqrt hd.le
  have hr0:R/2≤ r:=by apply (sq_le_sq₀ (by positivity) hr.le).mp;nlinarith
  have hr1:r≤ R:=Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])
  constructor
  · unfold sphereZInverse
    rw [abs_div,abs_mul,abs_of_pos hs,abs_of_pos hr]
    apply (div_le_iff₀ hr).mpr
    nlinarith [mul_le_mul_of_nonneg_left hz hs.le]
  · unfold sphereZInverseDr
    apply (le_div_iff₀ (pow_pos hr 3)).mpr
    have hpow:r^3≤ R^3:=pow_le_pow_left₀ hr.le hr1 _
    have hSD:(R/2)*D≤ s*D:=mul_le_mul_of_nonneg_right hs0 hd.le
    have he:R^3=R*D:=by rw [pow_succ,hR2];ring
    rw [he] at hpow
    linarith

/-- A true one-dimensional Gaussian provides a uniform lower density on
[-π,π] after normalizing by a fixed transverse radius in its typical range. -/
theorem sphereZMap_normal_lower {D s:ℝ} (hD:64≤ D) (hs:0< s)
    (hs0:Real.sqrt D/2≤ s) (hs1:s≤2*Real.sqrt D)
    {f:ℝ→ℝ} (hf:Measurable f) (hfn:∀ x,0≤ f x)
    {M:ℝ} (hM:∀ x,‖f x‖≤ M):
    sphereDensityConst*(∫ z in Icc (-Real.pi) Real.pi,f z) ≤
      ∫ x,f (sphereZMap D s x) ∂sphereNormal :=by
  let I:=Icc (-Real.pi) Real.pi
  have hI:MeasurableSet I:=measurableSet_Icc
  have h4:∀ z∈I,|z|≤4:=by
    intro z hz
    exact abs_le.mpr ⟨by linarith [hz.1,Real.pi_lt_four],by linarith [hz.2,Real.pi_lt_four]⟩
  have hpos:∀ z∈I,0< D-z^2:=by
    intro z hz
    have h:=abs_le.mp (h4 z hz)
    nlinarith
  have hcont:ContinuousOn (sphereZInverse D s) I:=
    (continuous_const.mul continuous_id).continuousOn.div
      ((continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn)
      (fun z hz=>Real.sqrt_ne_zero'.mpr (hpos z hz))
  have hmono:StrictMonoOn (sphereZInverse D s) I:=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro z hz
    have hdv:=sphereZInverse_hasDeriv (s:=s) (hpos z (interior_subset hz))
    rw [hdv.deriv]
    unfold sphereZInverseDr
    exact div_pos (by linarith [mul_pos hs (show 0< D by linarith)]) (pow_pos (Real.sqrt_pos.mpr (hpos z (interior_subset hz))) _)
  rw [sphereNormal_integral_density]
  let G:ℝ→ℝ:=fun x=>R245.heat1 (1/2) 0 x*f (sphereZMap D s x)
  have hGm:Measurable G:=by
    unfold G R245.heat1 sphereZMap
    exact (measurable_const.mul ((measurable_id.sub measurable_const).pow_const 2 |>.neg.div_const _ |>.exp)).mul
      (hf.comp ((measurable_const.mul measurable_id).div
        (((measurable_id.pow_const 2).add measurable_const).sqrt)))
  have hGi:Integrable G:=by
    apply ((R245.heat1_integrable (1/2) 0 (by norm_num)).mul_const M).mono' hGm.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    dsimp only [G]
    rw [norm_mul,Real.norm_of_nonneg (R245.heat1_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (hM _) (R245.heat1_nonneg _ _ _)
  have hJ:IsCompact (sphereZInverse D s '' I):=isCompact_Icc.image_of_continuousOn hcont
  have hjac:=integral_image_eq_integral_abs_deriv_smul hI
    (fun z hz=>(sphereZInverse_hasDeriv (s:=s) (hpos z hz)).hasDerivWithinAt) hmono.injOn G
  have hgInt:IntegrableOn (fun z=>|sphereZInverseDr D s z| • G (sphereZInverse D s z)) I:=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul hI
      (fun z hz=>(sphereZInverse_hasDeriv (s:=s) (hpos z hz)).hasDerivWithinAt) hmono.injOn G).mp hGi.integrableOn
  have hfInt:IntegrableOn f I:=by
    haveI : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I,Measure.restrict_apply_univ]⟩
    exact (integrable_const (μ:=volume.restrict I) M).mono' hf.aestronglyMeasurable
      (Eventually.of_forall hM)
  rw [←integral_const_mul]
  calc
    _≤∫ z in I,|sphereZInverseDr D s z| • G (sphereZInverse D s z) :=by
      apply setIntegral_mono_on (hfInt.const_mul _) hgInt hI
      intro z hz
      have hh:=sphereZInverse_bounds hD hs hs0 hs1 (h4 z hz)
      unfold G
      rw [sphereZMap_inverse (by linarith) hs (hpos z hz),smul_eq_mul]
      have hdv:0≤ sphereZInverseDr D s z:=by linarith [hh.2]
      rw [abs_of_nonneg hdv]
      have hC:=sphereDensityConst_pos
      have hp:=sphereNormal_heat1_lower hh.1
      have hProd:sphereDensityConst≤ sphereZInverseDr D s z*R245.heat1 (1/2) 0 (sphereZInverse D s z):=by
        calc
          _=(1/2:ℝ)*(2*sphereDensityConst):=by ring
          _≤_:=mul_le_mul hh.2 hp (by positivity) hdv
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hProd (hfn z)
    _=∫ x in sphereZInverse D s '' I,G x:=hjac.symm
    _≤∫ x,G x:=setIntegral_le_integral hGi (Eventually.of_forall (fun x=>mul_nonneg (R245.heat1_nonneg _ _ _) (hfn _)))

theorem sphereGauss_direction_law_measurable {d:ℕ} (hd:0< d) (i:Fin d) {f:ℝ→ℝ} (hf:Measurable f)
    {M:ℝ} (hM:∀ z,‖f z‖≤ M):
    (∫ x:Space d,sphereGauss d x*f (Real.sqrt (d:ℝ)*x i/‖x‖))=
      ∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d :=by
  have hi:Integrable (fun x:Space d=>sphereGauss d x*f (Real.sqrt (d:ℝ)*x i/‖x‖)):=by
    have hh:Measurable (fun x:Space d=>sphereGauss d x*f (Real.sqrt (d:ℝ)*x i/‖x‖)):=by
      simp_rw [sphereGauss_eq_radial]
      unfold sphereGaussRadial
      exact (measurable_const.mul ((measurable_norm.pow_const 2 |>.neg.div_const 2).exp)).mul
        (hf.comp ((measurable_const.mul (sphere_coord_proj_contDiff (n:=1) i).continuous.measurable).div measurable_norm))
    apply ((sphereGauss_integrable d).mul_const M).mono' hh.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [norm_mul,Real.norm_of_nonneg (show 0≤ sphereGauss d x from sphereGaussCoord_nonneg d _)]
    exact mul_le_mul_of_nonneg_left (hM _) (sphereGaussCoord_nonneg d _)
  rw [sphere_polar_integral_radial_first hd hi]
  let A:=∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d
  have he : ∀ r∈Ioi (0:ℝ),r^(d-1)*(∫ u:UnitSphere d,sphereGauss d (r • u.1)*
    f (Real.sqrt (d:ℝ)*(r • u.1) i/‖r • u.1‖) ∂sphereSurface d)=
      (r^(d-1)*sphereGaussRadial d r)*(sphereArea d*A) :=by
    intro r hr
    have hr0:0< r:=hr
    have hpoint (u:UnitSphere d):sphereGauss d (r • u.1)*
      f (Real.sqrt (d:ℝ)*(r • u.1) i/‖r • u.1‖)=sphereGaussRadial d r*f (Real.sqrt (d:ℝ)*u.1 i) :=by
      rw [sphereGauss_eq_radial,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,sphere_unit_norm,mul_one]
      change sphereGaussRadial d r*f (Real.sqrt (d:ℝ)*(r*u.1 i)/r)=_
      rw [show Real.sqrt (d:ℝ)*(r*u.1 i)/r=Real.sqrt (d:ℝ)*u.1 i by field_simp [hr0.ne'] <;> ring]
    simp_rw [hpoint,integral_const_mul]
    rw [sphereSurface_integral_eq hd]
    unfold A
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_mul_const]
  have h:=sphereGauss_radial_normalization hd
  change (∫ r in Ioi (0:ℝ),r^(d-1)*sphereGaussRadial d r)*(sphereArea d*A)=A
  rw [←mul_assoc,h,one_mul]

lemma sphereGaussCoord_direction_law_measurable {d:ℕ} (hd:0< d) (i:Fin d) {f:ℝ→ℝ} (hf:Measurable f)
    {M:ℝ} (hM:∀ z,‖f z‖≤ M):
    (∫ x:R245.HeatSpace d,f (Real.sqrt (d:ℝ)*x i/Real.sqrt (R245.radiusSq x)) ∂sphereGaussCoordProb d)=
      ∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d :=by
  rw [sphereGaussCoordProb_integral]
  have h:=sphereGauss_direction_law_measurable hd i hf hM
  unfold sphereGauss at h
  have he:(fun x:Space d=>sphereGaussCoord d (((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) x)*
    f (Real.sqrt (d:ℝ)*x i/‖x‖))=
    fun x:Space d=>sphereGaussCoord d (((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) x)*
      f (Real.sqrt (d:ℝ)*(((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) x) i/
        Real.sqrt (R245.radiusSq (((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) x))) :=by
    funext x
    have hrad:R245.radiusSq (((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) x)=‖x‖^2:=(sphere_normSq_coords x).symm
    rw [hrad,Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [he] at h
  have hc:=(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp
    ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm).measurableEmbedding
    (fun x:R245.HeatSpace d=>sphereGaussCoord d x*f (Real.sqrt (d:ℝ)*x i/Real.sqrt (R245.radiusSq x)))
  rw [hc] at h
  exact h


-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereWindow -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000
local instance WnormalProb:IsProbabilityMeasure sphereNormal:=by unfold sphereNormal;infer_instance
local instance WnormalPiProb (d:ℕ):IsProbabilityMeasure (sphereNormalPi d):=by unfold sphereNormalPi;infer_instance
local instance WsphereProb {d:ℕ} [Fact (0< d)] : IsProbabilityMeasure (sphereProb d):=sphereProb_probability Fact.out

def sphereGaussianGood (n:ℕ):Set (R245.HeatSpace n):={x| |R245.radiusSq x-(n:ℝ)|≤(n:ℝ)/2}

lemma sphereRadius_centered_integrable (n:ℕ):
    Integrable (fun x:R245.HeatSpace n=>(R245.radiusSq x-(n:ℝ))^2) (sphereNormalPi n):=by
  have he:(fun x:R245.HeatSpace n=>(R245.radiusSq x-(n:ℝ))^2)=
      fun x=>∑ i:Fin n,∑ j:Fin n,(x i^2-1)*(x j^2-1):=by
    funext x
    unfold R245.radiusSq
    rw [←Finset.sum_mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,pow_two]
  rw [he]
  exact integrable_finsetSum _ (fun i hi=>integrable_finsetSum _ (fun j hj=>sphereNormalPi_centered_sq_cross_integrable i j))

lemma sphereGaussianGood_measurable (n:ℕ):MeasurableSet (sphereGaussianGood n):=by
  unfold sphereGaussianGood R245.radiusSq
  exact measurableSet_le (by fun_prop) measurable_const
lemma sphereGaussianGood_mass {n:ℕ} (hn:16≤ n):
    (1/2:ℝ)≤(sphereNormalPi n).real (sphereGaussianGood n) :=by
  have hnr: (16:ℝ)≤ n:=by exact_mod_cast hn
  have hn0:0<(n:ℝ):=by linarith
  let μ:=sphereNormalPi n
  let S:=sphereGaussianGood n
  let g: R245.HeatSpace n→ℝ:=fun x=>(R245.radiusSq x-(n:ℝ))^2/((n:ℝ)/2)^2
  have hgi:Integrable g μ:=(sphereRadius_centered_integrable n).div_const _
  have hg:∀ x∈Sᶜ,1≤ g x:=by
    intro x hx
    unfold S sphereGaussianGood at hx
    have hx1: (n:ℝ)/2 < |R245.radiusSq x-(n:ℝ)|:=lt_of_not_ge hx
    apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0<(n:ℝ)/2))).mpr
    have hh:=pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)/2) hx1.le 2
    rw [sq_abs] at hh
    simpa [one_mul,g] using hh
  have hbad:=hgi.measure_le_integral (Eventually.of_forall (fun x=>by dsimp [g];positivity)) hg
  have hge:(∫ x,g x ∂μ)=8/(n:ℝ):=by
    unfold g μ
    rw [integral_div,sphereNormalPi_radius_variance]
    field_simp [hn0.ne'] <;> ring
  rw [hge] at hbad
  have hbadR:(μ (Sᶜ)).toReal≤8/(n:ℝ):=by
    simpa [ENNReal.toReal_ofReal (show 0≤8/(n:ℝ) by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  have hsum:=measure_add_measure_compl (μ:=μ) (sphereGaussianGood_measurable n)
  change μ S+μ Sᶜ=μ univ at hsum
  rw [measure_univ] at hsum
  have ha:=congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),ENNReal.toReal_one] at ha
  have hb:8/(n:ℝ)≤1/2:=(div_le_iff₀ hn0).mpr (by linarith)
  change (1/2:ℝ)≤(μ S).toReal
  linarith

lemma sphereGaussianGood_radius {n:ℕ} (hn:1≤ n) (x:R245.HeatSpace n)
    (hx:x∈sphereGaussianGood n):
    Real.sqrt ((n+1:ℕ):ℝ)/2≤ Real.sqrt (R245.radiusSq x) ∧
      Real.sqrt (R245.radiusSq x)≤2*Real.sqrt ((n+1:ℕ):ℝ) ∧ 0< Real.sqrt (R245.radiusSq x):=by
  change |R245.radiusSq x-(n:ℝ)|≤(n:ℝ)/2 at hx
  have h:=abs_le.mp hx
  have hnR:(1:ℝ)≤ n:=by exact_mod_cast hn
  have hr:0< R245.radiusSq x:=by linarith [h.1]
  have hD:0≤((n+1:ℕ):ℝ):=by positivity
  have hrd:=Real.sq_sqrt hr.le
  have hDd:=Real.sq_sqrt hD
  push_cast at hDd ⊢
  refine ⟨?_,?_,Real.sqrt_pos.mpr hr⟩
  · apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    nlinarith [h.1]
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith [h.2]

/-- The law of a truly uniform spherical coordinate scaled by sqrt(d)
dominates a fixed positive multiple of Lebesgue measure on [-π,π]. -/
theorem sphereScaledCoord_window_lower {d:ℕ} (hd:64≤ d) (i:Fin d)
    {f:ℝ→ℝ} (hf:Measurable f) (hfn:∀ z,0≤ f z) {M:ℝ} (hM:∀ z,‖f z‖≤ M):
    (sphereDensityConst/2)*(∫ z in Icc (-Real.pi) Real.pi,f z)≤
      ∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d :=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:d≠0)
  have hD:64≤((n+1:ℕ):ℝ):=by exact_mod_cast hd
  have hGmass:=sphereGaussianGood_mass (n:=n) (by omega)
  rw [←sphereGaussCoord_direction_law_measurable (by omega) i hf hM,sphereGaussCoordProb_eq_pi]
  let E:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i
  let H:ℝ×R245.HeatSpace n→ℝ := fun xy=>f (sphereZMap ((n+1:ℕ):ℝ) (Real.sqrt (R245.radiusSq xy.2)) xy.1)
  have hE:MeasurePreserving E (sphereNormalPi (n+1)) (sphereNormal.prod (sphereNormalPi n)) :=
    measurePreserving_piFinSuccAbove (fun _=>sphereNormal) i
  have hEq:∀ x:R245.HeatSpace (n+1),
    H (E x)=f (Real.sqrt ((n+1:ℕ):ℝ)*x i/Real.sqrt (R245.radiusSq x)):=by
    intro x
    unfold H sphereZMap E
    have hE1:(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i x).1=x i:=rfl
    have hE2:∀ j:Fin n,(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i x).2 j=x (i.succAbove j):=fun _=>rfl
    rw [hE1,Real.sq_sqrt (by unfold R245.radiusSq;positivity)]
    congr 3
    unfold R245.radiusSq
    rw [i.sum_univ_succAbove]
    simp_rw [hE2]
  simp_rw [←hEq]
  rw [hE.integral_comp E.measurableEmbedding]
  have hHm:Measurable H:=by
    unfold H sphereZMap R245.radiusSq
    apply hf.comp
    fun_prop
  have hHi:Integrable H (sphereNormal.prod (sphereNormalPi n)):=
    (integrable_const (μ:=sphereNormal.prod (sphereNormalPi n)) M).mono' hHm.aestronglyMeasurable
      (Eventually.of_forall (fun xy=>hM _))
  rw [integral_prod_symm H hHi]
  let C:=sphereDensityConst*(∫ z in Icc (-Real.pi) Real.pi,f z)
  have hC:0≤ C:=mul_nonneg sphereDensityConst_pos.le (setIntegral_nonneg measurableSet_Icc (fun z _=>hfn z))
  have hInner:∀ y:R245.HeatSpace n,
      (sphereGaussianGood n).indicator (fun _=>C) y≤∫ x,H (x,y) ∂sphereNormal:=by
    intro y
    by_cases hy:y∈sphereGaussianGood n
    · have hR:=sphereGaussianGood_radius (by omega) y hy
      rw [indicator_of_mem hy]
      exact sphereZMap_normal_lower hD hR.2.2 hR.1 hR.2.1 hf hfn hM
    · rw [indicator_of_notMem hy]
      exact integral_nonneg (fun x=>hfn _)
  have hInt:=integral_mono
    ((integrable_const (μ:=sphereNormalPi n) C).indicator (sphereGaussianGood_measurable n))
    hHi.integral_prod_right hInner
  rw [integral_indicator (sphereGaussianGood_measurable n),setIntegral_const,smul_eq_mul] at hInt
  change _≤∫ y,∫ x,H (x,y) ∂sphereNormal ∂sphereNormalPi n
  calc
    _=(1/2:ℝ)*C:=by unfold C;ring
    _≤(sphereNormalPi n).real (sphereGaussianGood n)*C:=mul_le_mul_of_nonneg_right hGmass hC
    _≤_:=hInt

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSpherePolarIntegrability -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section

-- Genuine integrability under polar transport, not merely an integral identity.
theorem spherePolar_product_integrable {d:ℕ} (hd:0< d) {E:Type*}
    [NormedAddCommGroup E] {f:Space d→E} (hf:Integrable f volume):
    Integrable (fun p:UnitSphere d×Ioi (0:ℝ)=>f (p.2.1 • p.1.1))
      ((sphereSurface d).prod (Measure.volumeIoiPow (d-1))) :=by
  letI : Nontrivial (Space d) := by
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ : Measure (Space d) := volume
  let e := homeomorphUnitSphereProd (Space d)
  let g : UnitSphere d × Ioi (0:ℝ)→E := fun p=>f (p.2.1 • (p.1:Space d))
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  have hfsub : Integrable (fun x:({(0:Space d)}ᶜ:Set (Space d))=>f x.1) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hG : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
    apply (hp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
    convert! hfsub using 1
    funext x
    change f ((e x).2.1 • (e x).1.1)=f x.1
    congr 1
    exact congrArg Subtype.val (e.left_inv x)
  exact hG

lemma spherePolar_outer_integrable {d:ℕ} (hd:0< d) {f:Space d→ℝ} (hf:Integrable f volume):
    IntegrableOn (fun r:ℝ=>r^(d-1)*(∫ u:UnitSphere d,f (r • u.1) ∂sphereSurface d)) (Ioi 0):=by
  have h:= (spherePolar_product_integrable hd hf).integral_prod_right
  unfold Measure.volumeIoiPow at h
  have h' := (integrable_withDensity_iff_integrable_smul'
    (f:=fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.1^(d-1))) (by fun_prop)
    (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))).mp h
  have he : (fun r:Ioi (0:ℝ)=>(ENNReal.ofReal (r.1^(d-1))).toReal •
    ∫ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d) =
    fun r:Ioi (0:ℝ)=>r.1^(d-1)*∫ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d:=by
    funext r
    rw [ENNReal.toReal_ofReal (pow_nonneg r.2.out.le _),smul_eq_mul]
  rw [he] at h'
  exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr h'

lemma spherePolar_slice_integrable {d:ℕ} (hd:0< d) {f:Space d→ℝ} (hf:Integrable f volume):
    ∀ᵐ r∂volume.restrict (Ioi (0:ℝ)),Integrable (fun u:UnitSphere d=>f (r • u.1)) (sphereProb d):=by
  have h:∀ᵐ r ∂Measure.volumeIoiPow (d-1), Integrable (fun u:UnitSphere d=>f (r.1 • u.1)) (sphereSurface d):=
    (spherePolar_product_integrable hd hf).prod_left_ae
  unfold Measure.volumeIoiPow at h
  have h' : ∀ᵐ r:Ioi (0:ℝ) ∂(volume.comap (Subtype.val : Ioi (0:ℝ)→ℝ)),Integrable (fun u:UnitSphere d=>f (r.1 • u.1)) (sphereSurface d):=by
    rw [ae_withDensity_iff (by fun_prop : Measurable (fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.1^(d-1))))] at h
    -- volume on positive radius is the comap measure
    filter_upwards [h] with r hr
    exact hr (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos r.2.out _))
  have h'' : ∀ᵐ r∂volume.restrict (Ioi (0:ℝ)),Integrable (fun u:UnitSphere d=>f (r • u.1)) (sphereSurface d):=
    (ae_restrict_iff_subtype measurableSet_Ioi).mpr h'
  filter_upwards [h''] with r hr
  unfold sphereProb
  exact hr.smul_measure (ENNReal.inv_ne_top.mpr (sphereMass_pos hd).ne')

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualBallLower -/

@[expose] public section
namespace R248.Actual
open Real MeasureTheory Filter Set Finset Metric
open scoped ENNReal Topology Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000

local instance ballLowerSphereProb (d:ℕ) [Fact (0< d)]:IsProbabilityMeasure (sphereProb d):=sphereProb_probability Fact.out

-- Actual coordinate density and unweighted oddness receiver.
theorem sphereWindow_lacunary_lower {d:ℕ} (hd:64≤ d) (i:Fin d)
    (K:ℕ) (c:ℕ→ℝ) {a A E:ℝ} (ha:0< a) (hA:0< A) (hE:0≤ E)
    (hc0:∀ k∈range K,a≤ c k) (hc1:∀ k∈range K,c k≤ A)
    (G:UnitSphere d→ℂ) (m:ℂ) (hG:Integrable (fun u=>‖G u-m‖) (sphereProb d))
    (hApprox:∀ u:UnitSphere d, |Real.sqrt (d:ℝ)*u.1 i|≤ Real.pi →
      ‖G u-(((1-(Real.sqrt (d:ℝ)*u.1 i)^2/(d:ℝ))*
        frozenLacunary K c (Real.sqrt (d:ℝ)*u.1 i)):ℝ)‖≤ E):
    sphereDensityConst*Real.pi*((a^3/(Real.sqrt 6*A^2))*Real.sqrt K/2-E)≤
      ∫ u,‖G u-m‖ ∂sphereProb d :=by
  let I:=Icc (-Real.pi) Real.pi
  let F:=fun z:ℝ=>(1-z^2/(d:ℝ))*frozenLacunary K c z
  let J:=fun z:ℝ=>‖(F z:ℂ)-m‖
  let f:=I.indicator (fun z=>max (J z-E) 0)
  have hdR:(64:ℝ)≤ d:=by exact_mod_cast hd
  have hF:Continuous F:=by unfold F;exact (continuous_const.sub (continuous_id.pow 2 |>.div_const _)).mul (frozenLacunary_continuous K c)
  have hOdd:∀ z,F (-z)= -F z:=by intro z;unfold F;rw [neg_sq,frozenLacunary_odd];ring
  have hJ:Continuous J:=((Complex.continuous_ofReal.comp hF).sub continuous_const).norm
  have hf0:∀ z,0≤ f z:=by intro z;exact indicator_nonneg (fun _ _=>le_max_right _ _) _
  have hfM:Measurable f:=((hJ.sub continuous_const).max continuous_const).measurable.indicator measurableSet_Icc
  have hFC:Continuous (fun z:ℝ=>max (J z-E) 0):=(hJ.sub continuous_const).max continuous_const
  obtain ⟨M,hM⟩:=(show IsCompact I from isCompact_Icc).exists_bound_of_continuousOn hFC.continuousOn
  have hM0:0≤ M:=(norm_nonneg _).trans (hM 0 ⟨by linarith [Real.pi_pos],Real.pi_pos.le⟩)
  have hfBound:∀ z,‖f z‖≤ M:=by
    intro z
    by_cases hz:z∈I
    · rw [show f z=max (J z-E) 0 from indicator_of_mem hz _]
      exact hM z hz
    · rw [show f z=0 from indicator_of_notMem hz _,norm_zero]
      exact hM0
  have hInt:=sphereScaledCoord_window_lower hd i hfM hf0 hfBound
  have hfi:IntegrableOn f I:=by
    letI:IsFiniteMeasure (volume.restrict I:Measure ℝ):=⟨by rw [Measure.restrict_apply_univ];exact isCompact_Icc.measure_lt_top⟩
    exact (integrable_const (μ:=volume.restrict I) M).mono' hfM.aestronglyMeasurable (Eventually.of_forall hfBound)
  have hJL:∫ z in I,J z-E=(∫ z in I,J z)-2*Real.pi*E:=by
    rw [integral_sub (hJ.continuousOn.integrableOn_compact isCompact_Icc) (integrable_const _),integral_const,
      measureReal_restrict_apply_univ,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),smul_eq_mul]
    ring
  have hFcmp:∫ z in I,J z-E≤∫ z in I,f z:=by
    apply setIntegral_mono_on ((hJ.continuousOn.integrableOn_compact isCompact_Icc).sub (integrable_const _)) hfi measurableSet_Icc
    intro z hz
    change J z-E≤ I.indicator (fun z=>max (J z-E) 0) z
    rw [indicator_of_mem hz]
    exact le_max_left _ _
  have hLac:=R248.Lacunary.lacunary_L1_lower ha hA hc0 hc1
  have hscale:=lacunary_interval_scale Real.pi_pos K c
  simp only [div_self Real.pi_pos.ne',one_mul] at hscale
  have hBase: (2*Real.pi)*((a^3/(Real.sqrt 6*A^2))*Real.sqrt K)≤∫ z in I,|frozenLacunary K c z|:=by
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hLac (by positivity)
  have hOddJ:=paired_odd_integral Real.pi_pos hF hOdd m
  have hLower:(∫ z in I,(1/2:ℝ)*|frozenLacunary K c z|)≤∫ z in I,|F z|:=by
    apply setIntegral_mono_on ((frozenLacunary_continuous K c).abs.continuousOn.integrableOn_compact isCompact_Icc |>.const_mul _)
      (hF.abs.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
    intro z hz
    have hz4:|z|≤4:=abs_le.mpr ⟨by linarith [hz.1,Real.pi_lt_four],by linarith [hz.2,Real.pi_lt_four]⟩
    have hsq:z^2≤16:=by nlinarith [(abs_le.mp hz4).1,(abs_le.mp hz4).2]
    have hP:1/2≤1-z^2/(d:ℝ):=by have hh: z^2/(d:ℝ)≤1/2:=(div_le_iff₀ (by positivity:(0:ℝ)< d)).mpr (by linarith);linarith
    unfold F
    rw [abs_mul,abs_of_nonneg ((show (0:ℝ)≤1/2 by norm_num).trans hP)]
    exact mul_le_mul_of_nonneg_right hP (abs_nonneg _)
  rw [integral_const_mul] at hLower
  have hI: (2*Real.pi)*((a^3/(Real.sqrt 6*A^2))*Real.sqrt K/2-E)≤∫ z in I,f z:=by
    rw [hJL] at hFcmp
    nlinarith [mul_le_mul_of_nonneg_left hBase (by norm_num:(0:ℝ)≤1/2),hLower,hOddJ]
  letI:Fact (0< d):=⟨by omega⟩
  have hComp:∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d≤∫ u,‖G u-m‖ ∂sphereProb d:=by
    apply integral_mono ((integrable_const M).mono' (hfM.comp (continuous_const.mul (sphere_coord_cont i)).measurable).aestronglyMeasurable
      (Eventually.of_forall (fun u=>hfBound _))) hG
    intro u
    let z:=Real.sqrt (d:ℝ)*u.1 i
    by_cases hz:z∈I
    · have h:=hApprox u (abs_le.mpr hz)
      have hT:=norm_sub_le (G u-m) (G u-(F z:ℂ))
      have he:(G u-m)-(G u-(F z:ℂ))=(F z:ℂ)-m:=by ring
      rw [he] at hT
      change J z≤‖G u-m‖+‖G u-(F z:ℂ)‖ at hT
      change f z≤_
      rw [show f z=max (J z-E) 0 from indicator_of_mem hz _]
      exact max_le (by linarith) (norm_nonneg _)
    · change f z≤_
      rw [show f z=0 from indicator_of_notMem hz _]
      exact norm_nonneg _
  calc
    _=(sphereDensityConst/2)*((2*Real.pi)*((a^3/(Real.sqrt 6*A^2))*Real.sqrt K/2-E)):=by ring
    _≤(sphereDensityConst/2)*(∫ z in I,f z):=mul_le_mul_of_nonneg_left hI (div_nonneg sphereDensityConst_pos.le (by norm_num))
    _≤_:=hInt.trans hComp

lemma ballAnnulus_radial_mass {d:ℕ} (hd:2≤ d):
    (1/2:ℝ)≤(d:ℝ)*∫ r in Icc (1-1/(d:ℝ)) 1,r^(d-1) :=by
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  have hd0:0<(d:ℝ):=by linarith
  let a:=1-1/(d:ℝ)
  have ha:0≤ a:=sub_nonneg.mpr ((div_le_iff₀ hd0).mpr (by linarith))
  have ha1:a≤1:=sub_le_self _ (by positivity)
  have hB:(1:ℝ)+(d:ℝ)*(1/(d:ℝ))≤(1+1/(d:ℝ))^d:=one_add_mul_le_pow (le_trans (by norm_num : (-2:ℝ)≤0) (div_nonneg (by norm_num) hd0.le)) d
  have hA:a*(1+1/(d:ℝ))≤1:=by
    unfold a
    have he:(1-1/(d:ℝ))*(1+1/(d:ℝ))=1-(1/(d:ℝ))^2:=by ring
    rw [he]
    exact sub_le_self _ (sq_nonneg _)
  have hP: a^d*(1+1/(d:ℝ))^d≤1:=by rw [←mul_pow];exact pow_le_one₀ (by positivity) hA
  have h2:2≤(1+1/(d:ℝ))^d:=by
    have he:(d:ℝ)*(1/(d:ℝ))=1:=by field_simp [hd0.ne']
    rw [he] at hB
    linarith
  have hpa:a^d≤1/2:=by nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg ha d)]
  have hcalc:(d:ℝ)*∫ r in Icc a 1,r^(d-1)=1-a^d:=by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ha1,integral_pow]
    rw [show d-1+1=d by omega]
    field_simp [hd0.ne'] <;> simp
    left; rw [Nat.cast_sub (by omega : 1≤d)]; ring
  rw [show 1-1/(d:ℝ)=a from rfl,hcalc]
  linarith

end
end R248.Actual

end

/-! ## R248.ActualBallLowerFinal -/

@[expose] public section
namespace R248.Actual
open Real MeasureTheory Filter Set Finset Metric
open scoped ENNReal Topology Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

lemma sphereBallArea_eq {d:ℕ} (hd:0< d):
    sphereArea d=(d:ℝ)*regionVolume (geometricRegion .ball (0:Space d) 1):=by
  rw [sphereArea_eq]
  unfold regionVolume geometricRegion
  haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
  change (d:ℝ)*(volume (ball (0:Space d) 1)).toReal=(d:ℝ)*(volume (closedBall (0:Space d) 1)).toReal
  rw [EuclideanSpace.volume_ball,EuclideanSpace.volume_closedBall]

lemma shellBallAnnulus_in_window {d:ℕ} (hd:256≤ d) {s:ℝ} (hs:s∈Icc (1-1/(d:ℝ)) 1):
    s∈shellWindow d:=by
  have hdR:(256:ℝ)≤ d:=by exact_mod_cast hd
  have hd0:0<(d:ℝ):=by linarith
  have hR:0< Real.sqrt (d:ℝ):=Real.sqrt_pos.mpr hd0
  have hR2:=Real.sq_sqrt hd0.le
  have hR1:1≤ Real.sqrt (d:ℝ):=(Real.le_sqrt (by norm_num) hd0.le).mpr (by linarith)
  have hD:1/(d:ℝ)≤8/Real.sqrt (d:ℝ):=(div_le_div_iff₀ hd0 hR).mpr (by nlinarith)
  exact ⟨by linarith [hs.1,hD],by linarith [hs.2,show 0≤8/Real.sqrt (d:ℝ) by positivity]⟩

theorem shellBall_lower_large {d:ℕ} (hd:ShellDimensionGood d)
    (hE:0≤ lacunaryUniversal*Real.sqrt (shellCount d)-600) (p:OscExponent):
    ENNReal.ofReal (sphereDensityConst*Real.pi/4*(lacunaryUniversal*Real.sqrt (shellCount d)-600))≤
      fullRieszNorm (by have h:=hd.1;omega :d>0) .ball p (⟨0,by have h:=hd.1;omega⟩:Fin d) :=by
  have hd0:0< d:=by have h:=hd.1;omega
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd0.ne'
  let d:=n+1
  let b:=GeometricBasis.ball
  let K:=shellCount d
  let L:=shellFrequencyCap d
  let S:=geometricRegion b (0:Space d) 1
  let f:=shellInput (n:=n) b K (r₀:=1) one_pos
  let g:=riesz (0:Fin d) f
  let m:=localMean S g
  let C:=convolution (classicalKernel (0:Fin d)) (shellTest b 1 K)
  let F:Space d→ℝ:=S.indicator (fun x=>‖C x-m‖)
  let U:=sphereDensityConst*Real.pi/2*(lacunaryUniversal*Real.sqrt K-600)
  have hD:(256:ℕ)≤ d:=hd.1
  have hdR:(256:ℝ)≤ d:=by exact_mod_cast hD
  have hD0:0<(d:ℝ):=by linarith
  have hU0:0≤ U:=mul_nonneg (div_nonneg (mul_nonneg sphereDensityConst_pos.le Real.pi_pos.le) (by norm_num)) hE
  have ⟨hL,hLd,hLm,hDim,hLs⟩:=shell_dimension_parameters hd
  have hFreq:∀ k∈range K,shellFrequency b k≤ L:=fun k hk=>shellCount_frequency (by omega) hd.2.2.1 b hk
  have hsep:1<1+(1/1000:ℝ)/L^2:=by linarith [show 0<(1/1000:ℝ)/L^2 by positivity]
  have hS:MeasurableSet S:=(geometricRegion_closed b (0:Space d) 1).measurableSet
  have hP:=region_volume_pos_finite b (0:Space d) 1 one_pos
  have hVol:0< regionVolume S:=ENNReal.toReal_pos hP.1.ne' hP.2.ne
  have hOff:=shellInput_off_support (n:=n) b K (r₀:=1) one_pos hL hFreq hsep
  have hEq:F=ᵐ[volume] S.indicator (fun x=>‖centeredCoord S g x‖):=by
    filter_upwards [hOff] with x hx
    by_cases hxS:x∈S
    · have hxN:‖x‖≤1:=by simpa [S,b,geometricRegion,mem_closedBall,dist_eq_norm] using hxS
      change F x=S.indicator (fun x=>‖centeredCoord S g x‖) x
      unfold F
      rw [indicator_of_mem hxS,indicator_of_mem hxS]
      change ‖C x-m‖=‖g x-m‖
      have h:=hx (by simpa using hxN)
      change g x=C x at h
      rw [h]
    · simp [F,indicator_of_notMem hxS]
  have hFi:Integrable F volume:=((integrable_indicator_iff hS).mpr (centeredCoord_integrable_restrict S hP.2 g).norm).congr hEq.symm
  have hFI:(∫ x,F x)=∫ x in S,‖centeredCoord S g x‖:=by rw [integral_congr_ae hEq,integral_indicator hS]
  have hOsc:localOscillation .one S (fun _:Fin 1=>g)=(regionVolume S)⁻¹*(∫ x,F x):=by
    unfold localOscillation oscillationSq
    simp_rw [Fin.sum_univ_one,Real.sqrt_sq (norm_nonneg _)]
    rw [←hFI]
  have hSlice:=spherePolar_slice_integrable hd0 hFi
  let A:=Icc (1-1/(d:ℝ)) 1
  have hApos:0<1-1/(d:ℝ):=sub_pos.mpr ((div_lt_iff₀ hD0).mpr (by linarith))
  have hAs:A⊆Ioi 0:=fun s hs=>hApos.trans_le hs.1
  have hSliceA:∀ᵐ r∂volume.restrict A,Integrable (fun u:UnitSphere d=>F (r • u.1)) (sphereProb d):=
    ae_mono (Measure.restrict_mono hAs le_rfl) hSlice
  have hPoint:∀ᵐ r∂volume.restrict A,U≤∫ u:UnitSphere d,F (r • u.1) ∂sphereProb d:=by
    filter_upwards [hSliceA,ae_restrict_mem (show MeasurableSet A from measurableSet_Icc)] with r hri hrA
    have hr0:0< r:=hAs hrA
    have hrW:=shellBallAnnulus_in_window hD hrA
    have hFS:∀ u:UnitSphere d,F (r • u.1)=‖C (r • u.1)-m‖:=by
      intro u
      have hmem:r • u.1∈S:=by
        change dist (r • u.1) (0:Space d)≤1
        rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,sphere_unit_norm u,mul_one]
        exact hrA.2
      exact indicator_of_mem hmem _
    simp_rw [hFS] at hri ⊢
    let j:Fin d:=⟨1,by omega⟩
    have hij:(0:Fin d)≠j:=by intro H;have H':(0:Fin d).val=j.val:=congrArg Fin.val H;norm_num [j] at H'
    let coeff:=fun k=>shellCoeff (shellFrequency b k) r 0 j
    have hMargin:∀ k∈range K,8/Real.sqrt (d:ℝ)≤1/(4000*(shellFrequency b k)^2):=by
      intro k hk
      exact hLm.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos (shellFrequency_pos b k)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shellFrequency_pos b k).le (hFreq k hk) 2) (by norm_num)))
    have hD':∀ k∈range K,1/(d:ℝ)≤1/(2000*(shellFrequency b k)^2):=by
      intro k hk
      exact hDim.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos (shellFrequency_pos b k)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shellFrequency_pos b k).le (hFreq k hk) 2) (by norm_num)))
    have hco (k:ℕ) (hk:k∈range K):1/2000≤ coeff k ∧ coeff k≤3/10:=
      shellCoeff_bounds hD (shellFrequency_ge_one b k) (hMargin k hk) (hD' k hk) hrW hij
    have hApp:∀ u:UnitSphere d,|Real.sqrt (d:ℝ)*u.1 (0:Fin d)|≤ Real.pi→
      ‖C (r • u.1)-(((1-(Real.sqrt (d:ℝ)*u.1 0)^2/(d:ℝ))*frozenLacunary K coeff (Real.sqrt (d:ℝ)*u.1 0)):ℝ)‖≤300:=by
      intro u hu
      have H:=actual_shell_uniform_response hD b K (r₀:=1) one_pos hrW hL hLd hFreq hLm hDim u j hij (hu.trans Real.pi_lt_four.le)
      change _≤_ at H
      unfold frozenLacunary R248.Lacunary.lacunarySinSum coeff
      have hω:∀ k:ℕ,shellFrequency b k=(((8:ℕ)^(k+1):ℝ)):=by intro k;unfold b shellFrequency;norm_num
      simp_rw [hω] at H ⊢
      simpa [C,d,one_mul] using H
    have H:=sphereWindow_lacunary_lower (by omega :64≤ d) (0:Fin d) K coeff
      (by norm_num : (0:ℝ)<1/2000) (by norm_num : (0:ℝ)<3/10) (E:=300) (by norm_num)
      (fun k hk=>(hco k hk).1) (fun k hk=>(hco k hk).2) (fun u=>C (r • u.1)) m hri hApp
    change U≤_
    unfold U lacunaryUniversal at *
    convert! H using 1 <;> ring
  have hOuter:=spherePolar_outer_integrable hd0 hFi
  let J:=fun r:ℝ=>r^(d-1)*(∫ u:UnitSphere d,F (r • u.1) ∂sphereSurface d)
  have hJo:IntegrableOn J (Ioi 0):=hOuter
  have hJ:IntegrableOn J A:=hJo.mono_set hAs
  have hLo:IntegrableOn (fun r:ℝ=>r^(d-1)*(sphereArea d*U)) A:=(continuous_id.pow _ |>.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have hCmp:∫ r in A,r^(d-1)*(sphereArea d*U)≤∫ r in A,J r:=by
    apply integral_mono_ae hLo hJ
    filter_upwards [hPoint,ae_restrict_mem (show MeasurableSet A from measurableSet_Icc)] with r hr hrA
    unfold J
    rw [sphereSurface_integral_eq hd0]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (sphereArea_pos hd0).le) (pow_nonneg (hAs hrA).le _)
  have hJ0:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] J:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.le _) (integral_nonneg (fun u=>indicator_nonneg (fun _ _=>norm_nonneg _) _))
  have hBig:=setIntegral_mono_set hJo hJ0 (Eventually.of_forall hAs)
  have hp:=sphere_polar_integral_radial_first hd0 hFi
  have hAU:0≤ sphereArea d*U:=mul_nonneg (sphereArea_pos hd0).le hU0
  rw [integral_mul_const] at hCmp
  have hMass:=ballAnnulus_radial_mass (by omega:d≥2)
  have hArea:sphereArea d=(d:ℝ)*regionVolume S:=sphereBallArea_eq hd0
  have hMain:(regionVolume S)*(U/2)≤∫ x,F x:=by
    have H:=mul_le_mul_of_nonneg_right hMass (mul_nonneg hVol.le hU0)
    rw [hp]
    change _≤∫ r in Ioi (0:ℝ),J r
    apply le_trans _ (hCmp.trans hBig)
    rw [hArea]
    change (regionVolume S)*(U/2)≤(∫ r in A,r^(d-1))*((d:ℝ)*regionVolume S*U)
    convert! H using 1 <;> ring
  have hMain':U/2≤ localOscillation .one S (fun _:Fin 1=>g):=by
    rw [hOsc,←div_eq_inv_mul]
    apply (le_div_iff₀ hVol).mpr
    simpa [mul_comm] using hMain
  have hP':U/2≤ localOscillation p S (fun _:Fin 1=>g):=by
    cases p
    · exact hMain'
    · exact hMain'.trans (finite_local_osc_one_le_two S hP.1 hP.2 _)
  have hTransfer:=supported_L2_actual_extension hd0 b p (0:Fin d) 0 ⟨1,one_pos⟩ f
    (shellInput_bounded b K one_pos) (shellInput_support b K one_pos)
  apply le_trans _ hTransfer
  apply ENNReal.ofReal_le_ofReal
  change _≤ localOscillation p S (fun _:Fin 1=>g)
  unfold U at hP'
  convert! hP' using 1 <;> ring

theorem ball_lower_eventually:
    ∀ᶠ d:ℕ in atTop, ∀ hd:0< d,∀ p:OscExponent,
      ENNReal.ofReal ((sphereDensityConst*Real.pi*sharpLowerCoeff/8)*Real.sqrt (Real.log ((d:ℝ)+2)))≤
        fullRieszNorm hd .ball p ⟨0,hd⟩ :=by
  filter_upwards [shell_large_error_absorb 600 (by norm_num)] with d h
  intro hd p
  have H:=shellBall_lower_large h.1 h.2.1 p
  apply le_trans _ H
  apply ENNReal.ofReal_le_ofReal
  have M:=mul_le_mul_of_nonneg_left h.2.2 (show 0≤ sphereDensityConst*Real.pi/4 from div_nonneg (mul_nonneg sphereDensityConst_pos.le Real.pi_pos.le) (by norm_num))
  convert! M using 1 <;> ring

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualPaperAssembly -/

@[expose] public section

/-! The complete dimensional combination of the two actual endpoint
receivers. Only the explicitly referenced physical ball upper theorem
is supplied at final assignment. -/
namespace R248.Actual
open Real MeasureTheory Filter
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def ballLowerCoeff:ℝ:=sphereDensityConst*Real.pi*sharpLowerCoeff/8

theorem ballLowerCoeff_pos:0< ballLowerCoeff:=by
  unfold ballLowerCoeff
  exact div_pos (mul_pos (mul_pos sphereDensityConst_pos Real.pi_pos) sharpLowerCoeff_pos) (by norm_num)

theorem cube_lower_eventually:
    ∀ᶠ d:ℕ in atTop,∀ hd:0< d,∀ p:OscExponent,
      ENNReal.ofReal (cubeLowerCoeff*Real.sqrt (Real.log ((d:ℝ)+2)))≤ fullRieszNorm hd .cube p ⟨0,hd⟩:=by
  filter_upwards [shell_large_error_absorb 2309 (by norm_num)] with d h
  intro hd p
  cases d with
  | zero=> omega
  | succ n=> exact cube_full_scalar_large_lower h.1 h.2.1 h.2.2 p

theorem paper_R248_assemble (C:ℝ) (hC:0< C)
    (hBallU:∀ d:ℕ,(hd:0< d)→3≤ d→∀ p:OscExponent,
      fullRieszVectorNorm hd .ball p≤ ENNReal.ofReal (C*Real.sqrt (Real.log ((d:ℝ)+2)))):
    ∃ c C':ℝ,0< c ∧ 0< C' ∧ ∀ d:ℕ,(hd:0< d)→∀ b p,
      ENNReal.ofReal (c*Real.sqrt (Real.log ((d:ℝ)+2)))≤ fullRieszNorm hd b p ⟨0,hd⟩ ∧
      fullRieszNorm hd b p ⟨0,hd⟩≤ fullRieszVectorNorm hd b p ∧
      fullRieszVectorNorm hd b p≤ ENNReal.ofReal (C'*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  let c:=min cubeLowerCoeff ballLowerCoeff
  let U:=max cubeUpperUniversal C
  apply finish_uniform_actual_bounds c U (lt_min cubeLowerCoeff_pos ballLowerCoeff_pos) (hC.trans_le (le_max_right _ _))
  filter_upwards [cube_lower_eventually,ball_lower_eventually,eventually_ge_atTop (3:ℕ)] with d hc hb hd3
  intro hd b p
  cases b with
  | ball=>
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))).trans (hb hd p),
      (hBallU d hd hd3 p).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))⟩
  | cube=>
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))).trans (hc hd p),
      (cube_full_vector_sharp_upper hd p).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))⟩

end
end R248.Actual

end

/-! ## R248.ActualSphereHarmonicFinite -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereHomSubspace (d l:ℕ):Submodule ℝ (Space d→ℝ) where
  carrier:={f|SphereHom l f}
  zero_mem':=sphereHom_zero l
  add_mem':=by intro f g hf hg;exact sphereHom_add hf hg
  smul_mem':=by intro c f hf;exact sphereHom_const_mul hf c

def sphereHomPartialLinear (d l:ℕ):sphereHomSubspace d (l+1)→ₗ[ℝ](Fin d→sphereHomSubspace d l) where
  toFun f i:=⟨spherePartial f.1 i,sphereHom_partial f.2 i⟩
  map_add' :=by
    intro f g
    funext i
    apply Subtype.ext
    funext x
    exact spherePartial_add (f.2.smooth.differentiable (by simp) x)
      (g.2.smooth.differentiable (by simp) x) i
  map_smul' :=by
    intro c f
    funext i
    apply Subtype.ext
    funext x
    exact spherePartial_const_mul (f.2.smooth.differentiable (by simp) x) c i

lemma sphereHomPartialLinear_injective (d l:ℕ):Function.Injective (sphereHomPartialLinear d l) :=by
  intro f g hfg
  apply Subtype.ext
  funext x
  have hgrad:sphereGradient f.1 x=sphereGradient g.1 x:=by
    apply PiLp.ext
    intro i
    exact congrArg (fun p:Fin d→sphereHomSubspace d l=>(p i).1 x) hfg
  have hf:=sphereHom_Euler f.2 x
  have hg:=sphereHom_Euler g.2 x
  rw [hgrad,hg] at hf
  exact (mul_left_cancel₀ (by positivity : ((l+1:ℕ):ℝ)≠0)) hf.symm

def sphereHomEvalZero (d:ℕ):sphereHomSubspace d 0→ₗ[ℝ]ℝ where
  toFun f:=f.1 0
  map_add':=by intros;rfl
  map_smul':=by intros;rfl

lemma sphereHomEvalZero_injective (d:ℕ):Function.Injective (sphereHomEvalZero d) :=by
  intro f g h
  apply Subtype.ext
  funext x
  rw [sphereHom_degree_zero_const f.2 x,sphereHom_degree_zero_const g.2 x]
  exact h

/-- Genuine finite dimensionality of all smooth homogeneous functions of
degree l: the derivative map into d spaces of degree l−1 is injective by the
actual Euler identity. This avoids assuming finite-dimensional spherical
harmonic spaces or polynomial identification. -/
theorem sphereHom_finiteDimensional (d l:ℕ):FiniteDimensional ℝ (sphereHomSubspace d l) :=by
  induction l with
  | zero=>exact FiniteDimensional.of_injective (sphereHomEvalZero d) (sphereHomEvalZero_injective d)
  | succ l ih=>
    letI:=ih
    exact FiniteDimensional.of_injective (sphereHomPartialLinear d l) (sphereHomPartialLinear_injective d l)

def sphereHarmonicSubspace (d l:ℕ):Submodule ℝ (sphereHomSubspace d l) where
  carrier:={f|∀ x,sphereLaplacian f.1 x=0}
  zero_mem':=sphereLaplacian_const 0
  add_mem':=by
    intro f g hf hg x
    change sphereLaplacian (fun y=>f.1 y+g.1 y) x=0
    rw [sphereLaplacian_add (f.2.smooth.of_le (by simp)) (g.2.smooth.of_le (by simp)),hf x,hg x,zero_add]
  smul_mem':=by
    intro c f hf x
    change sphereLaplacian (fun y=>c*f.1 y) x=0
    rw [sphereLaplacian_const_mul (f.2.smooth.of_le (by simp)) c,hf x,mul_zero]

lemma sphereHarmonicSubspace_finiteDimensional (d l:ℕ):FiniteDimensional ℝ (sphereHarmonicSubspace d l) :=by
  letI:=sphereHom_finiteDimensional d l
  infer_instance

lemma sphereHarmonicSubspace_harmonic {d l:ℕ} (f:sphereHarmonicSubspace d l):SphereHarmonic l f.1.1 :=
  ⟨f.1.2,f.2⟩

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereHilbertBasis -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1000000

local instance sphereCompact (d:ℕ):CompactSpace (UnitSphere d):=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance sphereProbability (d:ℕ) [Fact (0< d)]:IsProbabilityMeasure (sphereProb d):=
  sphereProb_probability Fact.out

abbrev SphereL2 (d:ℕ):=Lp ℝ 2 (sphereProb d)
def sphereHarmonicContinuous (d l:ℕ):sphereHarmonicSubspace d l→ₗ[ℝ] C(UnitSphere d,ℝ) where
  toFun f:=⟨fun u=>f.1.1 u.1,f.1.2.smooth.continuous.comp continuous_subtype_val⟩
  map_add':=by intro f g;ext u;rfl
  map_smul':=by intro c f;ext u;rfl

def sphereHarmonicToLp (d l:ℕ) [Fact (0< d)]:
    sphereHarmonicSubspace d l→ₗ[ℝ] SphereL2 d :=
  (ContinuousMap.toLp 2 (sphereProb d) ℝ).toLinearMap.comp (sphereHarmonicContinuous d l)

def sphereHarmonicImage (d l:ℕ) [Fact (0< d)]:Submodule ℝ (SphereL2 d):=
  LinearMap.range (sphereHarmonicToLp d l)

local instance sphereHarmonicImageFinite (d l:ℕ) [Fact (0< d)]:
    FiniteDimensional ℝ (sphereHarmonicImage d l):=by
  letI:=sphereHarmonicSubspace_finiteDimensional d l
  unfold sphereHarmonicImage
  infer_instance

abbrev SphereHarmonicIndex (d:ℕ) [Fact (0< d)] :=
  Σ l:ℕ,Fin (Module.finrank ℝ (sphereHarmonicImage d l))

def sphereDegreeBasis (d l:ℕ) [Fact (0< d)] :
    OrthonormalBasis (Fin (Module.finrank ℝ (sphereHarmonicImage d l))) ℝ (sphereHarmonicImage d l):=
  stdOrthonormalBasis ℝ _

def sphereHarmonicBasisVector (d:ℕ) [Fact (0< d)] (k:SphereHarmonicIndex d):SphereL2 d :=
  (sphereDegreeBasis d k.1 k.2).1

lemma sphereHarmonicBasisVector_mem (d:ℕ) [Fact (0< d)] (k:SphereHarmonicIndex d):
    sphereHarmonicBasisVector d k∈sphereHarmonicImage d k.1:=(sphereDegreeBasis d k.1 k.2).2

def sphereHarmonicBasisFunction (d:ℕ) [Fact (0< d)] (k:SphereHarmonicIndex d):sphereHarmonicSubspace d k.1:=
  Classical.choose (sphereHarmonicBasisVector_mem d k)
lemma sphereHarmonicBasisFunction_eq (d:ℕ) [Fact (0< d)] (k:SphereHarmonicIndex d):
    sphereHarmonicToLp d k.1 (sphereHarmonicBasisFunction d k)=sphereHarmonicBasisVector d k :=
  Classical.choose_spec (sphereHarmonicBasisVector_mem d k)

lemma sphereHarmonicToLp_inner {d l m:ℕ} [Fact (0< d)] (f:sphereHarmonicSubspace d l)
    (g:sphereHarmonicSubspace d m):
    ⟪sphereHarmonicToLp d l f,sphereHarmonicToLp d m g⟫_ℝ =
      ∫ u:UnitSphere d,f.1.1 u.1*g.1.1 u.1 ∂sphereProb d :=by
  unfold sphereHarmonicToLp
  rw [LinearMap.comp_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    ContinuousMap.inner_toLp]
  simp [sphereHarmonicContinuous,mul_comm]

lemma sphereHarmonicToLp_orthogonal {d l m:ℕ} [Fact (0< d)] (hlm:l≠m)
    (f:sphereHarmonicSubspace d l) (g:sphereHarmonicSubspace d m):
    ⟪sphereHarmonicToLp d l f,sphereHarmonicToLp d m g⟫_ℝ=0 :=by
  rw [sphereHarmonicToLp_inner]
  have hd:0< d:=Fact.out
  have h:=sphereHarmonic_orthogonal hd hlm (sphereHarmonicSubspace_harmonic f) (sphereHarmonicSubspace_harmonic g)
  rw [sphereSurface_integral_eq hd] at h
  exact (mul_eq_zero.mp h).resolve_left (sphereArea_pos hd).ne'

theorem sphereHarmonicBasis_orthonormal (d:ℕ) [Fact (0< d)]:
    Orthonormal ℝ (sphereHarmonicBasisVector d) :=by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨l,i⟩ ⟨m,j⟩
  by_cases he:l=m
  · subst m
    have h:=orthonormal_iff_ite.mp (sphereDegreeBasis d l).orthonormal i j
    simpa [sphereHarmonicBasisVector] using h
  · have h:=sphereHarmonicToLp_orthogonal he (sphereHarmonicBasisFunction d ⟨l,i⟩)
      (sphereHarmonicBasisFunction d ⟨m,j⟩)
    have h1:=sphereHarmonicBasisFunction_eq d ⟨l,i⟩
    have h2:=sphereHarmonicBasisFunction_eq d ⟨m,j⟩
    dsimp only at h1 h2
    rw [h1,h2] at h
    rw [h,if_neg]
    intro hh
    exact he (congrArg Sigma.fst hh)

lemma sphereHarmonicImage_mem_span (d l:ℕ) [Fact (0< d)] (x:sphereHarmonicImage d l):
    x.1∈Submodule.span ℝ (range (sphereHarmonicBasisVector d)) :=by
  have he:(∑ i,(sphereDegreeBasis d l).repr x i • sphereHarmonicBasisVector d ⟨l,i⟩)=x.1:=by
    have h:=congrArg Subtype.val ((sphereDegreeBasis d l).sum_repr x)
    simpa [sphereHarmonicBasisVector] using h
  rw [←he]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l,i⟩,rfl⟩)

lemma sphereHarmSum_continuous {d:ℕ} {f:UnitSphere d→ℝ} (hf:SphereHarmSum d f):
    Continuous f :=by
  induction hf with
  | zero=>exact continuous_const
  | add _ _ h1 h2=>exact h1.add h2
  | term l h=>exact h.1.smooth.continuous.comp continuous_subtype_val

lemma sphereHarmSum_toLp_span {d:ℕ} [Fact (0< d)] {f:UnitSphere d→ℝ} (hf:SphereHarmSum d f):
    ContinuousMap.toLp 2 (sphereProb d) ℝ ⟨f,sphereHarmSum_continuous hf⟩∈
      Submodule.span ℝ (range (sphereHarmonicBasisVector d)) :=by
  induction hf with
  | zero=>
    have h:(⟨fun _:UnitSphere d=>0,continuous_const⟩:C(UnitSphere d,ℝ))=0:=by ext; rfl
    rw [h,map_zero]
    exact Submodule.zero_mem _
  | @add f g hf hg h1 h2=>
    have he:(⟨fun u=>f u+g u,(sphereHarmSum_continuous hf).add (sphereHarmSum_continuous hg)⟩:C(UnitSphere d,ℝ))=
      (⟨f,sphereHarmSum_continuous hf⟩:C(UnitSphere d,ℝ))+⟨g,sphereHarmSum_continuous hg⟩:=by ext; rfl
    rw [he,map_add]
    exact Submodule.add_mem _ h1 h2
  | @term l f hf=>
    let F:sphereHarmonicSubspace d l:=⟨⟨f,hf.1⟩,hf.2⟩
    let x:sphereHarmonicImage d l:=⟨sphereHarmonicToLp d l F,⟨F,rfl⟩⟩
    exact sphereHarmonicImage_mem_span d l x

/-- The entire genuine L² sphere is generated by the countable collection of
orthonormal bases of actual finite-dimensional harmonic subspaces. -/
theorem sphereHarmonicBasis_dense (d:ℕ) [Fact (0< d)]:
    ⊤≤(Submodule.span ℝ (range (sphereHarmonicBasisVector d))).topologicalClosure :=by
  let M:=Submodule.span ℝ (range (sphereHarmonicBasisVector d))
  have hd:0< d:=Fact.out
  have hDense: DenseRange (ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,ℝ)→L[ℝ] SphereL2 d):=
    ContinuousMap.toLp_denseRange _ _ ℝ (by norm_num)
  have hmem:∀ f:C(UnitSphere d,ℝ),ContinuousMap.toLp 2 (sphereProb d) ℝ f∈M.topologicalClosure :=by
    intro f
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨g,hg,hnear⟩:=sphereHarmSum_uniform_dense hd f.continuous (ε:=ε/2) (by positivity)
    let gc:C(UnitSphere d,ℝ):=⟨g,sphereHarmSum_continuous hg⟩
    refine ⟨ContinuousMap.toLp 2 (sphereProb d) ℝ gc,sphereHarmSum_toLp_span hg,?_⟩
    rw [dist_comm,dist_eq_norm,←map_sub]
    have hnorm:‖gc-f‖<ε/2:=(ContinuousMap.norm_lt_iff _ (by positivity)).mpr (fun u=>by
      rw [ContinuousMap.sub_apply,Real.norm_eq_abs]
      change |g u-f u| < ε/2
      exact hnear u)
    have hOp:‖(ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,ℝ)→L[ℝ] SphereL2 d)‖≤1:=by
      have h:=ContinuousMap.toLp_norm_le (μ:=sphereProb d) (p:=2) (𝕜:=ℝ) (E:=ℝ)
      simpa [measureUnivNNReal,sphereProb_univ hd] using h
    calc
      _≤‖(ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,ℝ)→L[ℝ] SphereL2 d)‖*‖gc-f‖:=
        ContinuousLinearMap.le_opNorm _ _
      _≤‖gc-f‖:=by simpa using mul_le_mul_of_nonneg_right hOp (norm_nonneg (gc-f))
      _<ε:=hnorm.trans_le (by linarith)
  intro x _
  exact (closure_minimal (Set.range_subset_iff.mpr hmem) M.isClosed_topologicalClosure) (hDense x)

def sphereHilbertBasis (d:ℕ) [Fact (0< d)]:HilbertBasis (SphereHarmonicIndex d) ℝ (SphereL2 d) :=
  HilbertBasis.mk (sphereHarmonicBasis_orthonormal d) (sphereHarmonicBasis_dense d)

lemma sphereHilbertBasis_apply (d:ℕ) [Fact (0< d)] (k:SphereHarmonicIndex d):
    sphereHilbertBasis d k=sphereHarmonicBasisVector d k:=by
  change (HilbertBasis.mk (sphereHarmonicBasis_orthonormal d) (sphereHarmonicBasis_dense d)) k=_
  rw [HilbertBasis.coe_mk]

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereTauDifferential -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

lemma betaParam_hasDeriv {d:ℕ} (hd:2≤ d) {x a b:ℝ} (ha:a< x) (hb:x< b)
    {F G:ℝ→ℝ→ℝ}
    (hF:ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc 0 1))
    (hG:ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc 0 1))
    (hFm:∀ r,Measurable (F r)) (hGm:Measurable (G x))
    (hD:∀ r∈Icc a b,∀ v∈Icc 0 1,HasDerivAt (fun y=>F y v) (G r v) r):
    HasDerivAt (fun r=>∫ v,F r v ∂sphereBetaProb d) (∫ v,G x v ∂sphereBetaProb d) x :=by
  let ε:=min (x-a) (b-x)
  have hε:0<ε:=lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hsub:ball x ε⊆Icc a b:=by
    intro r hr
    rw [mem_ball,Real.dist_eq,abs_lt] at hr
    exact ⟨by linarith [min_le_left (x-a) (b-x)],by linarith [min_le_right (x-a) (b-x)]⟩
  have hFc:ContinuousOn (F x) (Icc 0 1):=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv=>⟨⟨ha.le,hb.le⟩,hv⟩)
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  letI:=sphereBetaProb_probability hd
  have hmF : ∀ᶠ r in 𝓝 x,AEStronglyMeasurable (F r) (sphereBetaProb d):=
    Eventually.of_forall (fun r=>(hFm r).aestronglyMeasurable)
  have hiF:Integrable (F x) (sphereBetaProb d):=sphereBetaProb_integrable_contOn hd hFc (hFm x)
  have hmG:AEStronglyMeasurable (G x) (sphereBetaProb d):=hGm.aestronglyMeasurable
  have hB:∀ᵐ v ∂sphereBetaProb d,∀ r∈ball x ε,‖G r v‖≤ M :=by
    filter_upwards [sphereBetaProb_ae_mem d] with v hv
    intro r hr
    exact hM (r,v) ⟨hsub hr,⟨hv.1.le,hv.2.le⟩⟩
  have hDiff:∀ᵐ v ∂sphereBetaProb d,∀ r∈ball x ε,HasDerivAt (fun r=>F r v) (G r v) r :=by
    filter_upwards [sphereBetaProb_ae_mem d] with v hv
    intro r hr
    exact hD r (hsub hr) v ⟨hv.1.le,hv.2.le⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds x hε) hmF hiF hmG hB (integrable_const M) hDiff).2

lemma sphereTau_hasDeriv {d:ℕ} (hd:2≤ d) (l:ℕ) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1):
    HasDerivAt (sphereTau d l) (sphereTauDr d l ρ) ρ :=by
  let a:=ρ/2
  let b:=(1+ρ)/2
  have ha:0≤ a:=by unfold a;positivity
  have hb:b<1:=by unfold b;linarith
  have hax:a<ρ:=by unfold a;linarith
  have hbx:ρ< b:=by unfold b;linarith
  let F (r v:ℝ):ℝ:=sphereBetaWeight r v*(r*v)^l
  let G (r v:ℝ):ℝ:=(l:ℝ)*(r*v)^(l-1)*v*sphereBetaWeight r v+(r*v)^l*sphereBetaWeightDr r v
  have hF:ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc 0 1):=sphereTau_integrand_contOn l ha hb
  have hG:ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc 0 1):=sphereTau_integrandDr_contOn l ha hb
  have hmF (r:ℝ):Measurable (F r):=by unfold F sphereBetaWeight;fun_prop
  have hmG:Measurable (G ρ):=by unfold G sphereBetaWeight sphereBetaWeightDr;fun_prop
  have hDiff:∀ r∈Icc a b,∀ v∈Icc 0 1,HasDerivAt (fun y=>F y v) (G r v) r:=
    fun r hr v hv=>sphereTau_integrand_hasDeriv l (ha.trans hr.1) (hr.2.trans_lt hb) hv
  have h:=betaParam_hasDeriv hd hax hbx hF hG hmF hmG hDiff
  have he:(fun r=>∫ v,F r v ∂sphereBetaProb d)=sphereTau d l:=funext (fun r=>(sphereTau_beta_prob hd l r).symm)
  rw [he] at h
  exact h

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereSpectralGradient -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

lemma sphereHom_fderiv_scale {d l:ℕ} {f:Space d→ℝ} (hf:SphereHom l f) {r:ℝ} (hr:0< r)
    (x q:Space d):fderiv ℝ f (r • x) q=r^l/r*fderiv ℝ f x q :=by
  have hDiff (y:Space d):DifferentiableAt ℝ f y:=hf.smooth.differentiable (by simp) y
  have he:(fun y:Space d=>f (r • y))=(fun y:Space d=>r^l*f y):=funext (hf.scale r hr)
  have hL:=((hDiff (r • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)).fderiv
  change fderiv ℝ (fun y:Space d=>f (r • y)) x = _ at hL
  rw [he,((hDiff x).hasFDerivAt.const_mul (r^l)).fderiv] at hL
  have h:=congrArg (fun L:Space d→L[ℝ]ℝ=>L q) hL
  simp only [_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul] at h
  apply mul_left_cancel₀ hr.ne' 
  rw [←h]
  field_simp [hr.ne']

lemma sphereNormLine_hasDeriv {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (v:UnitSphere d) (q:Space d):
    HasDerivAt (fun t:ℝ=>‖ρ • v.1+t • q‖) ⟪v.1,q⟫_ℝ 0 :=by
  have hX:HasDerivAt (fun t:ℝ=>ρ • v.1+t • q) q 0:=by
    have hq : HasDerivAt (fun t:ℝ=>t • q) q 0 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const q
    have H : HasDerivAt (fun t:ℝ=>ρ • v.1+t • q) ((0:Space d)+q) 0 :=
      (hasDerivAt_const (0:ℝ) (ρ • v.1)).fun_add hq
    simpa only [zero_add] using H
  have h0:‖ρ • v.1+(0:ℝ) • q‖=ρ:=by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphere_unit_norm v]
  have H:=hX.norm_sq.sqrt (by rw [h0];exact pow_ne_zero 2 hρ.ne')
  convert! H using 1
  · funext t
    rw [Real.sqrt_sq (norm_nonneg _)]
  · rw [h0,Real.sqrt_sq hρ.le,zero_smul,add_zero,real_inner_smul_left]
    field_simp [hρ.ne'] <;> ring

lemma sphereBallPotential_harmonic_arbitrary {d l:ℕ} (hd:3≤ d) {f:Space d→ℝ} (hf:SphereHarmonic l f)
    {x:Space d} (hx:0<‖x‖) (hx1:‖x‖<1):
    sphereBallPotential (fun u=>f u.1) x=sphereTau d l ‖x‖*f x/‖x‖^l :=by
  let r:=‖x‖
  let v:UnitSphere d:=⟨r⁻¹ • x,by simp [UnitSphere,r,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']⟩
  have he:r • v.1=x:=by change r • (r⁻¹ • x)=x;rw [smul_smul,mul_inv_cancel₀ hx.ne',one_smul]
  conv_lhs=>rw [←he,sphereBallPotential_pole,spherePotential_harmonic_multiplier hd hx hx1 hf]
  have hh:=hf.1.scale r hx v.1
  rw [he] at hh
  change sphereTau d l r*f v.1=sphereTau d l r*f x/r^l
  rw [hh]
  have hr0:r≠0:=hx.ne'
  exact (by field_simp [pow_ne_zero l hr0])

lemma sphereHarmonic_affine_deriv {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f)
    {ρ:ℝ} (hρ:0<ρ) (v:UnitSphere d) (q:Space d):
    HasDerivAt (fun t:ℝ=>f (ρ • v.1+t • q))
      (ρ^l/ρ*⟪sphereGradient f v.1,q⟫_ℝ) 0 :=by
  have hX:HasDerivAt (fun t:ℝ=>ρ • v.1+t • q) q 0:=by
    have hq : HasDerivAt (fun t:ℝ=>t • q) q 0 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const q
    have H : HasDerivAt (fun t:ℝ=>ρ • v.1+t • q) ((0:Space d)+q) 0 :=
      (hasDerivAt_const (0:ℝ) (ρ • v.1)).fun_add hq
    simpa only [zero_add] using H
  have hfD:DifferentiableAt ℝ f (ρ • v.1+(0:ℝ) • q):=hf.1.smooth.differentiable (by simp) _
  have h:=hfD.hasFDerivAt.comp_hasDerivAt 0 hX
  rw [zero_smul,add_zero,sphereHom_fderiv_scale hf.1 hρ,sphere_fderiv_inner] at h
  exact h

lemma spherePower_degree_deriv_scale (l:ℕ) {r:ℝ} (hr:0< r):
    (l:ℝ)*r^(l-1)= (l:ℝ)*r^l/r :=by
  cases l with
  | zero=>simp
  | succ l=>
    rw [Nat.succ_sub_one,pow_succ]
    field_simp [hr.ne'] <;> ring

/-- Genuine spectral derivative identity. Radial and tangent coefficients are
computed from true beta multipliers and actual Euclidean differentiation,
with no assumed basis action. -/
theorem sphereDerivativeKernel_harmonic {d l:ℕ} (hd:3≤ d) {f:Space d→ℝ} (hf:SphereHarmonic l f)
    {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (v:UnitSphere d) (q:Space d):
    (∫ u:UnitSphere d,f u.1*⟪q,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d) =
      sphereTauDr d l ρ*f v.1*⟪q,v.1⟫_ℝ+
        sphereTau d l ρ/ρ*⟪q,sphereTangentGradient f v⟫_ℝ :=by
  let r (t:ℝ):ℝ:=‖ρ • v.1+t • q‖
  let X (t:ℝ):Space d:=ρ • v.1+t • q
  have hL:=sphereBallPotential_line_hasDeriv (by omega) hρ.le hρ1
    (hf.1.smooth.continuous.comp continuous_subtype_val) v q
  have hr0:r 0=ρ:=by simp [r,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphere_unit_norm]
  have hrc:Continuous r:=by unfold r;fun_prop
  have he:(fun t:ℝ=>sphereBallPotential (fun u=>f u.1) (X t))=ᶠ[𝓝 (0:ℝ)]
      (fun t=>sphereTau d l (r t)*f (X t)/(r t)^l) :=by
    have ha:∀ᶠ t in 𝓝 (0:ℝ),0< r t:=
      (hrc.continuousAt.tendsto.eventually (Ioi_mem_nhds (by rwa [hr0])))
    have hb:∀ᶠ t in 𝓝 (0:ℝ),r t<1:=
      (hrc.continuousAt.tendsto.eventually (Iio_mem_nhds (by rwa [hr0])))
    filter_upwards [ha,hb] with t ht ht1
    exact sphereBallPotential_harmonic_arbitrary hd hf ht ht1
  have hr:=sphereNormLine_hasDeriv hρ v q
  have hr' : HasDerivAt r ⟪v.1,q⟫_ℝ 0:=hr
  have hTau : HasDerivAt (sphereTau d l) (sphereTauDr d l ρ) (r 0):=by rw [hr0];exact sphereTau_hasDeriv (by omega) l hρ hρ1
  have hT:=hTau.comp 0 hr'
  have hF:=sphereHarmonic_affine_deriv hf hρ v q
  have h1:HasDerivAt (fun t=>sphereTau d l (r t)*f (X t))
      (sphereTauDr d l ρ*⟪v.1,q⟫_ℝ *f (X 0)+sphereTau d l (r 0)*(ρ^l/ρ*⟪sphereGradient f v.1,q⟫_ℝ)) 0:=
    hT.fun_mul hF
  have h2:HasDerivAt (fun t=>r t^l) ((l:ℝ)*(r 0)^(l-1)*⟪v.1,q⟫_ℝ) 0:=hr'.fun_pow l
  have hR:=h1.fun_div h2 (by rw [hr0]; exact pow_ne_zero _ hρ.ne')
  have hEq:=hL.unique (hR.congr_of_eventuallyEq he)
  rw [hr0,show X 0=ρ • v.1 by simp [X],hf.1.scale ρ hρ,spherePower_degree_deriv_scale l hρ] at hEq
  simp only [Function.comp_apply] at hEq
  rw [hEq]
  unfold sphereTangentGradient
  rw [inner_sub_right,real_inner_smul_right,sphereHom_Euler hf.1,real_inner_comm v.1 q,
    real_inner_comm (sphereGradient f v.1) q]
  field_simp [hρ.ne',pow_ne_zero l hρ.ne'] <;> ring

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereKernelLp -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1000000

local instance sphereKernelCompact (d:ℕ):CompactSpace (UnitSphere d):=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance sphereKernelProbability (d:ℕ) [Fact (0< d)]:IsProbabilityMeasure (sphereProb d):=
  sphereProb_probability Fact.out

abbrev SphereVectorL2 (d:ℕ):=Lp (Space d) 2 (sphereProb d)
def sphereVecToLp (d:ℕ) [Fact (0< d)] (f:C(UnitSphere d,Space d)):SphereVectorL2 d:=
  ContinuousMap.toLp 2 (sphereProb d) ℝ f
def sphereScalToLp (d:ℕ) [Fact (0< d)] (f:C(UnitSphere d,ℝ)):SphereL2 d:=
  ContinuousMap.toLp 2 (sphereProb d) ℝ f

lemma sphereVecToLp_inner {d:ℕ} [Fact (0< d)] (q:SphereVectorL2 d) (f:C(UnitSphere d,Space d)):
    ⟪q,sphereVecToLp d f⟫_ℝ=∫ u:UnitSphere d,⟪q u,f u⟫_ℝ ∂sphereProb d :=by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) f] with u hu
  change (sphereVecToLp d f) u=f u at hu
  rw [hu]
lemma sphereScalToLp_inner {d:ℕ} [Fact (0< d)] (f g:C(UnitSphere d,ℝ)):
    ⟪sphereScalToLp d f,sphereScalToLp d g⟫_ℝ=∫ u:UnitSphere d,f u*g u ∂sphereProb d :=by
  simp [sphereScalToLp,ContinuousMap.inner_toLp,mul_comm]

lemma sphereVecToLp_inner_cont {d:ℕ} [Fact (0< d)] (f g:C(UnitSphere d,Space d)):
    ⟪sphereVecToLp d f,sphereVecToLp d g⟫_ℝ=∫ u:UnitSphere d,⟪f u,g u⟫_ℝ ∂sphereProb d :=by
  rw [sphereVecToLp_inner]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) f] with u hu
  change (sphereVecToLp d f) u=f u at hu
  rw [hu]

def sphereKernelMap {d:ℕ} [Fact (0< d)] (K:C(UnitSphere d×UnitSphere d,Space d)) (u:UnitSphere d):
    SphereVectorL2 d:=sphereVecToLp d (K.curry u)
lemma sphereKernelMap_cont {d:ℕ} [Fact (0< d)] (K:C(UnitSphere d×UnitSphere d,Space d)):
    Continuous (sphereKernelMap K):=
  (ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,Space d)→L[ℝ]SphereVectorL2 d).continuous.comp K.curry.continuous

def sphereKernelOutput {d:ℕ} [Fact (0< d)] (K:C(UnitSphere d×UnitSphere d,Space d))
    (q:SphereVectorL2 d):C(UnitSphere d,ℝ):=
  ⟨fun u=>⟪q,sphereKernelMap K u⟫_ℝ,continuous_const.inner (sphereKernelMap_cont K)⟩
def sphereKernelLp {d:ℕ} [Fact (0< d)] (K:C(UnitSphere d×UnitSphere d,Space d))
    (q:SphereVectorL2 d):SphereL2 d:=sphereScalToLp d (sphereKernelOutput K q)

lemma sphereKernelOutput_eq {d:ℕ} [Fact (0< d)] (K:C(UnitSphere d×UnitSphere d,Space d))
    (q:SphereVectorL2 d) (u:UnitSphere d):
    sphereKernelOutput K q u=∫ v:UnitSphere d,⟪q v,K (u,v)⟫_ℝ ∂sphereProb d :=
  sphereVecToLp_inner q (K.curry u)

lemma sphereKernel_product_integrable {d:ℕ} [Fact (0< d)] (K:C(UnitSphere d×UnitSphere d,Space d))
    (q:SphereVectorL2 d) (f:C(UnitSphere d,ℝ)):
    Integrable (fun p:UnitSphere d×UnitSphere d=>f p.1*⟪q p.2,K p⟫_ℝ)
      ((sphereProb d).prod (sphereProb d)) :=by
  have hq:Integrable (fun u:UnitSphere d=>q u) (sphereProb d):=
    (Lp.memLp q).integrable (by norm_num)
  have hqN:=hq.norm
  let M:ℝ:=‖K‖*‖f‖
  have hB:Integrable (fun p:UnitSphere d×UnitSphere d=>M*‖q p.2‖)
      ((sphereProb d).prod (sphereProb d)):=(integrable_const M).mul_prod hqN
  have hmeas:Measurable (fun p:UnitSphere d×UnitSphere d=>f p.1*⟪q p.2,K p⟫_ℝ):=
    (f.continuous.measurable.comp measurable_fst).mul
      (((Lp.stronglyMeasurable q).measurable.comp measurable_snd).inner K.continuous.measurable)
  apply hB.mono' hmeas.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  rw [norm_mul]
  have hf:=ContinuousMap.norm_coe_le_norm f p.1
  have hk:=ContinuousMap.norm_coe_le_norm K p
  have hinner:=norm_inner_le_norm (𝕜:=ℝ) (q p.2) (K p)
  have h1:‖f p.1‖*‖⟪q p.2,K p⟫_ℝ‖≤‖f‖*(‖q p.2‖*‖K‖):=
    mul_le_mul hf (hinner.trans (mul_le_mul_of_nonneg_left hk (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _)
  exact h1.trans_eq (by unfold M;ring)

lemma sphereKernelLp_pair {d:ℕ} [Fact (0< d)] (K:C(UnitSphere d×UnitSphere d,Space d))
    (q:SphereVectorL2 d) (f:C(UnitSphere d,ℝ)):
    ⟪sphereKernelLp K q,sphereScalToLp d f⟫_ℝ =
      ∫ v:UnitSphere d,∫ u:UnitSphere d,f u*⟪q v,K (u,v)⟫_ℝ ∂sphereProb d ∂sphereProb d :=by
  unfold sphereKernelLp
  rw [sphereScalToLp_inner]
  simp_rw [sphereKernelOutput_eq,mul_comm (∫ v:UnitSphere d,⟪q v,K (_,v)⟫_ℝ ∂sphereProb d),
    ←integral_const_mul]
  exact integral_integral_swap (sphereKernel_product_integrable K q f)

/-- Boundedness and continuity in an additional parameter follow directly
from the compact-open kernel, not from any spectral estimates. -/
lemma sphereKernelLp_param_cont {d:ℕ} [Fact (0< d)] {X:Type*} [TopologicalSpace X]
    {K:X→C(UnitSphere d×UnitSphere d,Space d)} (hK:Continuous K) (q:SphereVectorL2 d):
    Continuous (fun x=>sphereKernelLp (K x) q) :=by
  have h:Continuous (fun p:X×UnitSphere d=>sphereKernelMap (K p.1) p.2):=by
    unfold sphereKernelMap sphereVecToLp
    exact (ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,Space d)→L[ℝ]SphereVectorL2 d).continuous.comp
      (continuous_eval.comp ((ContinuousMap.continuous_curry.comp (hK.comp continuous_fst)).prodMk continuous_snd))
  have hc:Continuous (fun x=>sphereKernelOutput (K x) q):=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_const.inner h)
  exact (ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,ℝ)→L[ℝ]SphereL2 d).continuous.comp hc

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereSpectralL2 -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open R248.SphereBetaAlgebra R248.ActualSphereScalar
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1200000
local instance specCompact (d:ℕ):CompactSpace (UnitSphere d):=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance specProb (d:ℕ) [Fact (0< d)]:IsProbabilityMeasure (sphereProb d):=sphereProb_probability Fact.out

abbrev SphereRho := Ico (0:ℝ) 1
def sphereRhoKernelFun {d:ℕ} (p:SphereRho×(UnitSphere d×UnitSphere d)):Space d:=
  sphereDerivativeKernel (p.1:ℝ) p.2.1 p.2.2
lemma sphereRhoKernelFun_cont (d:ℕ):Continuous (@sphereRhoKernelFun d) :=by
  unfold sphereRhoKernelFun sphereDerivativeKernel D_rho
  have hρ:Continuous (fun p:SphereRho×(UnitSphere d×UnitSphere d)=>(p.1:ℝ)):=continuous_subtype_val.comp continuous_fst
  have hu:Continuous (fun p:SphereRho×(UnitSphere d×UnitSphere d)=>p.2.1.1):=continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hv:Continuous (fun p:SphereRho×(UnitSphere d×UnitSphere d)=>p.2.2.1):=continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hD:Continuous (fun p:SphereRho×(UnitSphere d×UnitSphere d)=>1-2*(p.1:ℝ)*⟪p.2.1.1,p.2.2.1⟫_ℝ+(p.1:ℝ)^2):=
    (continuous_const.sub ((continuous_const.mul hρ).mul (hu.inner hv))).add (hρ.pow 2)
  have hDp:∀ p:SphereRho×(UnitSphere d×UnitSphere d),0<1-2*(p.1:ℝ)*⟪p.2.1.1,p.2.2.1⟫_ℝ+(p.1:ℝ)^2:=by
    intro p
    exact D_rho_pos p.1.2.1 p.1.2.2 (sphereInner_abs_le p.2.1 p.2.2)
  exact (continuous_const.mul (hD.rpow_const (fun p=>Or.inl (hDp p).ne'))).smul (hu.sub (hρ.smul hv))

def sphereDMap {d:ℕ} (r:SphereRho):C(UnitSphere d×UnitSphere d,Space d):=
  ⟨fun p=>sphereRhoKernelFun (r,p),(sphereRhoKernelFun_cont d).comp (continuous_const.prodMk continuous_id)⟩
lemma sphereDMap_cont (d:ℕ):Continuous (@sphereDMap d):=
  ContinuousMap.continuous_of_continuous_uncurry _ (sphereRhoKernelFun_cont d)

def sphereRadialFun {d:ℕ} (p:SphereRho×(UnitSphere d×UnitSphere d)):Space d:=
  ⟪p.2.2.1,sphereRhoKernelFun p⟫_ℝ • p.2.2.1
lemma sphereRadialFun_cont (d:ℕ):Continuous (@sphereRadialFun d):=by
  have h:Continuous (fun p:SphereRho×(UnitSphere d×UnitSphere d)=>p.2.2.1):=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hi : Continuous (fun p : SphereRho×(UnitSphere d×UnitSphere d)=>⟪p.2.2.1,sphereRhoKernelFun p⟫_ℝ) := h.inner (sphereRhoKernelFun_cont d)
  exact hi.fun_smul h
def sphereRadialMap {d:ℕ} (r:SphereRho):C(UnitSphere d×UnitSphere d,Space d):=
  ⟨fun p=>sphereRadialFun (r,p),(sphereRadialFun_cont d).comp (continuous_const.prodMk continuous_id)⟩
def sphereTangentMap {d:ℕ} (r:SphereRho):C(UnitSphere d×UnitSphere d,Space d):=sphereDMap r-sphereRadialMap r
lemma sphereRadialMap_cont (d:ℕ):Continuous (@sphereRadialMap d):=
  ContinuousMap.continuous_of_continuous_uncurry _ (sphereRadialFun_cont d)
lemma sphereTangentMap_cont (d:ℕ):Continuous (@sphereTangentMap d):=(sphereDMap_cont d).sub (sphereRadialMap_cont d)

def sphereBasisFun (d:ℕ) [Fact (0< d)] (k:SphereHarmonicIndex d):Space d→ℝ:=
  (sphereHarmonicBasisFunction d k).1.1
lemma sphereBasisFun_harm (d:ℕ) [Fact (0< d)] (k:SphereHarmonicIndex d):
    SphereHarmonic k.1 (sphereBasisFun d k):=sphereHarmonicSubspace_harmonic _
def sphereBasisCont (d:ℕ) [Fact (0< d)] (k:SphereHarmonicIndex d):C(UnitSphere d,ℝ):=
  sphereHarmonicContinuous d k.1 (sphereHarmonicBasisFunction d k)
lemma sphereBasisCont_toLp (d:ℕ) [Fact (0< d)] (k:SphereHarmonicIndex d):
    sphereScalToLp d (sphereBasisCont d k)=sphereHilbertBasis d k:=by
  rw [sphereHilbertBasis_apply]
  exact sphereHarmonicBasisFunction_eq d k
lemma sphereBasis_prod_integral (d:ℕ) [Fact (0< d)] (k j:SphereHarmonicIndex d):
    (∫ u:UnitSphere d,sphereBasisFun d k u.1*sphereBasisFun d j u.1 ∂sphereProb d)=if k=j then 1 else 0:=by
  classical
  have h:=sphereScalToLp_inner (sphereBasisCont d k) (sphereBasisCont d j)
  rw [sphereBasisCont_toLp,sphereBasisCont_toLp,orthonormal_iff_ite.mp (sphereHilbertBasis d).orthonormal] at h
  exact h.symm

def sphereBasisRadialC (d:ℕ) [Fact (0< d)] (k:SphereHarmonicIndex d):C(UnitSphere d,Space d):=
  ⟨fun u=>sphereBasisFun d k u.1 • u.1,(sphereBasisCont d k).continuous.smul continuous_subtype_val⟩
def sphereBasisTangentC (d:ℕ) [Fact (0< d)] (k:SphereHarmonicIndex d):C(UnitSphere d,Space d):=
  ⟨fun u=>sphereTangentGradient (sphereBasisFun d k) u,by
    unfold sphereTangentGradient
    have hG : Continuous (fun u : UnitSphere d=>sphereGradient (sphereBasisFun d k) u.1) := (sphereHarmonic_gradient_cont (sphereBasisFun_harm d k)).comp continuous_subtype_val
    have hU : Continuous (fun u : UnitSphere d=>u.1) := continuous_subtype_val
    have hI : Continuous (fun u : UnitSphere d=>⟪sphereGradient (sphereBasisFun d k) u.1,u.1⟫_ℝ) := hG.inner hU
    exact hG.fun_sub (hI.fun_smul hU)⟩
def sphereBasisRadial (d:ℕ) [Fact (0< d)] (k:SphereHarmonicIndex d):SphereVectorL2 d:=sphereVecToLp d (sphereBasisRadialC d k)
def sphereBasisTangent (d:ℕ) [Fact (0< d)] (k:SphereHarmonicIndex d):SphereVectorL2 d:=sphereVecToLp d (sphereBasisTangentC d k)
abbrev SpherePosIndex (d:ℕ) [Fact (0< d)]:= {k:SphereHarmonicIndex d // 0< k.1}
def sphereBasisGrad (d:ℕ) [Fact (0< d)] (j:SpherePosIndex d):SphereVectorL2 d:=
  (Real.sqrt (tangentialLambda d j.1.1))⁻¹ • sphereBasisTangent d j.1

lemma sphereBasisRadial_ortho (d:ℕ) [Fact (0< d)]:Orthonormal ℝ (sphereBasisRadial d):=by
  classical
  rw [orthonormal_iff_ite]
  intro k j
  unfold sphereBasisRadial
  rw [sphereVecToLp_inner_cont]
  have he:∀ u:UnitSphere d,⟪sphereBasisRadialC d k u,sphereBasisRadialC d j u⟫_ℝ=
    sphereBasisFun d k u.1*sphereBasisFun d j u.1:=by
    intro u
    change ⟪sphereBasisFun d k u.1 • u.1,sphereBasisFun d j u.1 • u.1⟫_ℝ=_
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,sphere_unit_norm u]
    ring
  simp_rw [he]
  exact sphereBasis_prod_integral d k j

lemma sphereBasisTangent_pair {d:ℕ} [Fact (0< d)] (hd:2≤ d) (k j:SphereHarmonicIndex d):
    ⟪sphereBasisTangent d k,sphereBasisTangent d j⟫_ℝ=
    tangentialLambda d j.1 * (if k=j then 1 else 0):=by
  classical
  have h:=sphereHarmonic_tangent_energy hd (sphereBasisFun_harm d k) (sphereBasisFun_harm d j)
  rw [sphereSurface_integral_eq Fact.out,sphereSurface_integral_eq Fact.out,sphereBasis_prod_integral] at h
  unfold sphereBasisTangent tangentialLambda
  rw [sphereVecToLp_inner_cont]
  change (∫ u:UnitSphere d,⟪sphereTangentGradient (sphereBasisFun d k) u,sphereTangentGradient (sphereBasisFun d j) u⟫_ℝ ∂sphereProb d)=_
  apply mul_left_cancel₀ (sphereArea_pos (d:=d) Fact.out).ne'
  linarith

lemma sphereLambda_pos {d l:ℕ} (hd:2≤ d) (hl:0< l):0< tangentialLambda d l:=by
  unfold tangentialLambda
  have hlR:0<(l:ℝ):=by exact_mod_cast hl
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  exact mul_pos hlR (by linarith)

lemma sphereBasisGrad_ortho {d:ℕ} [Fact (0< d)] (hd:2≤ d):Orthonormal ℝ (sphereBasisGrad d):=by
  classical
  rw [orthonormal_iff_ite]
  intro k j
  unfold sphereBasisGrad
  rw [real_inner_smul_left,real_inner_smul_right,sphereBasisTangent_pair hd]
  by_cases h:k=j
  · subst j
    rw [if_pos rfl,if_pos rfl,mul_one]
    have hp:=sphereLambda_pos hd k.2
    have hs:=Real.sqrt_pos.mpr hp
    field_simp [hs.ne'] <;> nlinarith [Real.sq_sqrt hp.le]
  · have he:k.1≠j.1:=fun h'=>h (Subtype.ext h')
    simp [he,h]

lemma sphereTangent_zero {d:ℕ} [Fact (0< d)] (k:SphereHarmonicIndex d) (hk:k.1=0):
    sphereBasisTangent d k=0:=by
  have hf:SphereHarmonic 0 (sphereBasisFun d k):=hk ▸ sphereBasisFun_harm d k
  have hh:=sphereHarmonic_gradient_zero hf
  have he:sphereBasisTangentC d k=0:=by
    apply ContinuousMap.ext
    intro u
    change sphereTangentGradient (sphereBasisFun d k) u=0
    simp [sphereTangentGradient,hh]
  simp [sphereBasisTangent,sphereVecToLp,he]

lemma sphereTangent_inner_radialzero {d:ℕ} [Fact (0< d)] (k:SphereHarmonicIndex d) (v:UnitSphere d):
    ⟪v.1,sphereTangentGradient (sphereBasisFun d k) v⟫_ℝ=0:=by
  unfold sphereTangentGradient
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,sphere_unit_norm v,real_inner_comm v.1]
  ring

lemma sphereKernel_radial_inner {d:ℕ} [Fact (0< d)] (hd:3≤ d) (r:SphereRho) (hr:0<(r:ℝ))
    (q:SphereVectorL2 d) (k:SphereHarmonicIndex d):
    ⟪sphereKernelLp (sphereRadialMap r) q,sphereHilbertBasis d k⟫_ℝ=
      sphereTauDr d k.1 r*⟪q,sphereBasisRadial d k⟫_ℝ :=by
  rw [←sphereBasisCont_toLp,sphereKernelLp_pair,sphereBasisRadial,sphereVecToLp_inner,←integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  have he:∀ u:UnitSphere d,sphereBasisCont d k u*⟪q v,sphereRadialMap r (u,v)⟫_ℝ=
      sphereBasisFun d k u.1*⟪(⟪q v,v.1⟫_ℝ • v.1),sphereDerivativeKernel r u v⟫_ℝ:=by
    intro u
    change sphereBasisFun d k u.1*⟪q v,⟪v.1,sphereDerivativeKernel r u v⟫_ℝ • v.1⟫_ℝ=_
    rw [real_inner_smul_right,real_inner_smul_left]
    ring
  simp_rw [he]
  rw [sphereDerivativeKernel_harmonic hd (sphereBasisFun_harm d k) hr r.2.2]
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sphere_unit_norm v,real_inner_smul_left,
    sphereTangent_inner_radialzero,mul_zero,mul_zero,add_zero]
  change _=sphereTauDr d k.1 r*⟪q v,sphereBasisFun d k v.1 • v.1⟫_ℝ
  rw [real_inner_smul_right]
  ring

lemma sphereVec_inner_integrable {d:ℕ} [Fact (0< d)] (q:SphereVectorL2 d) (f:C(UnitSphere d,Space d)):
    Integrable (fun u=>⟪q u,f u⟫_ℝ) (sphereProb d):=by
  apply (L2.integrable_inner (𝕜:=ℝ) q (sphereVecToLp d f)).congr
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) f] with u hu
  change (sphereVecToLp d f) u=f u at hu
  rw [hu]

lemma sphereKernel_full_inner {d:ℕ} [Fact (0< d)] (hd:3≤ d) (r:SphereRho) (hr:0<(r:ℝ))
    (q:SphereVectorL2 d) (k:SphereHarmonicIndex d):
    ⟪sphereKernelLp (sphereDMap r) q,sphereHilbertBasis d k⟫_ℝ=
      sphereTauDr d k.1 r*⟪q,sphereBasisRadial d k⟫_ℝ+
      (sphereTau d k.1 r/(r:ℝ))*⟪q,sphereBasisTangent d k⟫_ℝ :=by
  rw [←sphereBasisCont_toLp,sphereKernelLp_pair,sphereBasisRadial,sphereBasisTangent,
    sphereVecToLp_inner,sphereVecToLp_inner,←integral_const_mul,←integral_const_mul]
  rw [←integral_add]
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro v
    change (∫ u:UnitSphere d,sphereBasisFun d k u.1*⟪q v,sphereDerivativeKernel r u v⟫_ℝ ∂sphereProb d)=_
    rw [sphereDerivativeKernel_harmonic hd (sphereBasisFun_harm d k) hr r.2.2]
    change _=sphereTauDr d k.1 r*⟪q v,sphereBasisFun d k v.1 • v.1⟫_ℝ+
      (sphereTau d k.1 r/(r:ℝ))*⟪q v,sphereTangentGradient (sphereBasisFun d k) v⟫_ℝ
    rw [real_inner_smul_right]
    ring
  · exact (sphereVec_inner_integrable q (sphereBasisRadialC d k)).const_mul _
  · exact (sphereVec_inner_integrable q (sphereBasisTangentC d k)).const_mul _

lemma sphereKernelLp_sub {d:ℕ} [Fact (0< d)] (K L:C(UnitSphere d×UnitSphere d,Space d))
    (q:SphereVectorL2 d):sphereKernelLp (K-L) q=sphereKernelLp K q-sphereKernelLp L q:=by
  unfold sphereKernelLp sphereScalToLp
  rw [←map_sub]
  congr 1
  ext u
  unfold sphereKernelOutput sphereKernelMap sphereVecToLp
  change ⟪q,ContinuousMap.toLp 2 (sphereProb d) ℝ ((K-L).curry u)⟫_ℝ=
    ⟪q,ContinuousMap.toLp 2 (sphereProb d) ℝ (K.curry u)⟫_ℝ-
      ⟪q,ContinuousMap.toLp 2 (sphereProb d) ℝ (L.curry u)⟫_ℝ
  have he:(K-L).curry u=K.curry u-L.curry u:=by ext v;rfl
  rw [he,map_sub,inner_sub_right]

lemma sphereKernel_tangent_inner {d:ℕ} [Fact (0< d)] (hd:3≤ d) (r:SphereRho) (hr:0<(r:ℝ))
    (q:SphereVectorL2 d) (k:SphereHarmonicIndex d):
    ⟪sphereKernelLp (sphereTangentMap r) q,sphereHilbertBasis d k⟫_ℝ=
      (sphereTau d k.1 r/(r:ℝ))*⟪q,sphereBasisTangent d k⟫_ℝ:=by
  rw [sphereTangentMap,sphereKernelLp_sub,inner_sub_left,sphereKernel_full_inner hd r hr,sphereKernel_radial_inner hd r hr]
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualBallUpperPolar -/

@[expose] public section

/-! Positive polar transport and reciprocal radial clock for actual
arbitrary measurable functions. No integrability shortcut at the pole. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open scoped ENNReal Topology Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem sphereSurface_lintegral_eq {d:ℕ} (hd:0< d) (f:UnitSphere d→ℝ≥0∞):
    (∫⁻ u,f u ∂sphereSurface d)=ENNReal.ofReal (sphereArea d)*(∫⁻ u,f u ∂sphereProb d):=by
  unfold sphereProb
  rw [lintegral_smul_measure,smul_eq_mul]
  have H:ENNReal.ofReal (sphereArea d)=sphereSurface d univ:=ENNReal.ofReal_toReal (sphereMass_ne_top d)
  rw [H,←mul_assoc,ENNReal.mul_inv_cancel (sphereMass_pos hd).ne' (sphereMass_ne_top d),one_mul]

theorem sphere_polar_lintegral_radial_first {d:ℕ} (hd:0< d) {f:Space d→ℝ≥0∞} (hf:Measurable f):
    (∫⁻ x,f x)=∫⁻ r in Ioi 0,ENNReal.ofReal (r^(d-1))*(∫⁻ u:UnitSphere d,f (r • u.1) ∂sphereSurface d):=by
  letI:Nontrivial (Space d):=by
    haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ:Measure (Space d):=volume
  let e:=homeomorphUnitSphereProd (Space d)
  let g:=fun p:UnitSphere d×Ioi (0:ℝ)=>f (p.2.1 • p.1.1)
  have hg:Measurable g:=hf.comp ((measurable_subtype_coe.comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst))
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  calc
    _=∫⁻ x:({(0:Space d)}ᶜ:Set (Space d)),f x.1 ∂(μ.comap Subtype.val):=by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _=∫⁻ p,g p ∂(sphereSurface d).prod (Measure.volumeIoiPow (d-1)):=by
      change _=∫⁻ p,g p ∂μ.toSphere.prod (Measure.volumeIoiPow (d-1))
      rw [←hp.lintegral_comp hg]
      congr 1
      funext x
      change f x.1=f ((e x).2.1 • (e x).1.1)
      congr 1
      exact congrArg Subtype.val (e.left_inv x).symm
    _=∫⁻ r:Ioi (0:ℝ),∫⁻ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d ∂Measure.volumeIoiPow (d-1):=
      lintegral_prod_symm' _ hg
    _=_:=by
      unfold Measure.volumeIoiPow
      rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
        (show Measurable (fun r:Ioi (0:ℝ)=>∫⁻ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d) from hg.lintegral_prod_left')]
      exact lintegral_subtype_comap (μ:=(volume:Measure ℝ)) measurableSet_Ioi (fun r:ℝ=>ENNReal.ofReal (r^(d-1))*(∫⁻ u:UnitSphere d,f (r • u.1) ∂sphereSurface d))

theorem polar_lintegral_exterior_prob {d:ℕ} (hd:0< d) {f:Space d→ℝ≥0∞} (hf:Measurable f)
    {R:ℝ} (hR:0≤ R):
    (∫⁻ x in (closedBall (0:Space d) R)ᶜ,f x)=
      ENNReal.ofReal (sphereArea d)*(∫⁻ r in Ioi R,ENNReal.ofReal (r^(d-1))*(∫⁻ u:UnitSphere d,f (r • u.1) ∂sphereProb d)):=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd
  let T:=(closedBall (0:Space d) R)ᶜ
  rw [←lintegral_indicator measurableSet_closedBall.compl,sphere_polar_lintegral_radial_first hd (hf.indicator measurableSet_closedBall.compl)]
  have hEq:∀ r:ℝ,0< r→ (∫⁻ u:UnitSphere d,T.indicator f (r • u.1) ∂sphereSurface d)=
      (Ioi R).indicator (fun t=>∫⁻ u:UnitSphere d,f (t • u.1) ∂sphereSurface d) r:=by
    intro r hr
    have hn:∀ u:UnitSphere d,‖r • u.1‖=r:=by intro u;rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,sphere_unit_norm,mul_one]
    by_cases hh:R< r
    · rw [indicator_of_mem (show r∈Ioi R from hh)]
      apply lintegral_congr
      intro u
      apply indicator_of_mem
      change r • u.1∉closedBall 0 R
      rw [mem_closedBall,dist_zero_right,hn]
      exact not_le_of_gt hh
    · rw [indicator_of_notMem (show r∉Ioi R from hh)]
      rw [show (fun u:UnitSphere d=>T.indicator f (r • u.1))=fun _=>0 by
        funext u;apply indicator_of_notMem;change ¬ (r • u.1∉closedBall 0 R);rw [mem_closedBall,dist_zero_right,hn];exact not_not_intro (le_of_not_gt hh)]
      simp
  change (∫⁻ r in Ioi 0,ENNReal.ofReal (r^(d-1))*(∫⁻ u:UnitSphere d,T.indicator f (r • u.1) ∂sphereSurface d))=_
  calc
    _=∫⁻ r in Ioi 0,(Ioi R).indicator (fun t=>ENNReal.ofReal (t^(d-1))*(∫⁻ u:UnitSphere d,f (t • u.1) ∂sphereSurface d)) r:=by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [hEq r hr]
      by_cases hh:R< r <;> simp [indicator_of_mem,indicator_of_notMem,hh]
    _=∫⁻ r in Ioi R,ENNReal.ofReal (r^(d-1))*(∫⁻ u:UnitSphere d,f (r • u.1) ∂sphereSurface d):=by
      rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hR)]
    _=_:=by
      simp_rw [sphereSurface_lintegral_eq hd,mul_left_comm (ENNReal.ofReal (_^_))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem reciprocal_radial_clock {s R:ℝ} (hs:0< s) (hR:0< R) (F:ℝ→ℝ≥0∞):
    (∫⁻ r in Ioi R,ENNReal.ofReal (1/r)*F (s/r))=
      ∫⁻ t in Ioo 0 (s/R),ENNReal.ofReal (1/t)*F t:=by
  let f:=fun x:ℝ=>s/x
  let I:=Ioi R
  have hPos:∀ x∈I,0< x:=fun x hx=>hR.trans hx
  have hInj:InjOn f I:=by
    intro x hx y hy h
    change s/x=s/y at h
    field_simp [(hPos x hx).ne',(hPos y hy).ne'] at h
    exact h.symm
  have hImage:f '' I=Ioo 0 (s/R):=by
    ext t;constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨div_pos hs (hPos x hx),div_lt_div_of_pos_left hs hR hx⟩
    · intro ht
      refine ⟨s/t,?_,?_⟩
      · exact (lt_div_iff₀ ht.1).mpr (by linarith [(lt_div_iff₀ hR).mp ht.2])
      · unfold f;field_simp [hs.ne',ht.1.ne']
  let df:=fun x:ℝ=>(-(s/x^2)) • (1:ℝ→L[ℝ]ℝ)
  have hDer:∀ x∈I,HasFDerivWithinAt f (df x) I x:=by
    intro x hx
    have H:=((hasDerivAt_inv (hPos x hx).ne').const_mul s)
    change HasDerivAt (fun y:ℝ=>s*y⁻¹) (s*(-(x^2)⁻¹)) x at H
    have he:f=(fun y:ℝ=>s*y⁻¹):=by funext y;unfold f;rw [div_eq_mul_inv]
    have he':s*(-(x^2)⁻¹)=-(s/x^2):=by ring
    rw [←he,he'] at H
    have HF:=H.hasFDerivAt.hasFDerivWithinAt (s:=I)
    convert! HF using 1
    ext y
    simp [df]
  have hDet:∀ x∈I,|(df x).det|=s/x^2:=by
    intro x hx
    change |LinearMap.det ((-(s/x^2)) • (1:ℝ→ₗ[ℝ]ℝ))|=_
    rw [show (1:ℝ→ₗ[ℝ]ℝ)=LinearMap.id from rfl,LinearMap.det_smul,LinearMap.det_id,Module.finrank_self,pow_one,mul_one,abs_neg,abs_of_pos (div_pos hs (sq_pos_of_pos (hPos x hx)))]
  have H:=lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume:Measure ℝ) measurableSet_Ioi hDer hInj (fun t=>ENNReal.ofReal (1/t)*F t)
  rw [hImage] at H
  refine (lintegral_congr_ae ?_).trans H.symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [hDet x hx,←mul_assoc,←ENNReal.ofReal_mul (div_nonneg hs.le (sq_nonneg _))]
  change ENNReal.ofReal (1/x)*F (s/x)=ENNReal.ofReal (s/x^2*(1/(s/x)))*F (s/x)
  congr 2
  field_simp [hs.ne',(hPos x hx).ne'] <;> ring

end
end R248.Actual

end

/-! ## R248.ActualSphereBoundedKernel -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section

def sphereRhoEnd (d:ℕ):ℝ:=(d:ℝ)/((d:ℝ)+1)
lemma sphereRhoEnd_nonneg (d:ℕ):0≤ sphereRhoEnd d:=by unfold sphereRhoEnd;positivity
lemma sphereRhoEnd_lt_one (d:ℕ):sphereRhoEnd d<1:=(div_lt_one (by positivity)).mpr (by linarith)
def sphereRhoClamp (d:ℕ) (r:ℝ):SphereRho:=
  ⟨max 0 (min r (sphereRhoEnd d)),⟨le_max_left _ _,max_lt (by norm_num) ((min_le_right _ _).trans_lt (sphereRhoEnd_lt_one d))⟩⟩
lemma sphereRhoClamp_eq {d:ℕ} {r:ℝ} (hr:0≤ r) (hr1:r≤ sphereRhoEnd d):
    (sphereRhoClamp d r:ℝ)=r:=by change max 0 (min r (sphereRhoEnd d))=r;rw [min_eq_left hr1,max_eq_right hr]
lemma sphereRhoClamp_cont (d:ℕ):Continuous (sphereRhoClamp d):=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
def sphereDBoundedMap (d:ℕ) (r:ℝ):C(UnitSphere d×UnitSphere d,Space d):=sphereDMap (sphereRhoClamp d r)
def sphereRBoundedMap (d:ℕ) (r:ℝ):C(UnitSphere d×UnitSphere d,Space d):=sphereRadialMap (sphereRhoClamp d r)
def sphereTBoundedMap (d:ℕ) (r:ℝ):C(UnitSphere d×UnitSphere d,Space d):=sphereTangentMap (sphereRhoClamp d r)
lemma sphereDBoundedMap_cont (d:ℕ):Continuous (sphereDBoundedMap d):=(sphereDMap_cont d).comp (sphereRhoClamp_cont d)
lemma sphereRBoundedMap_cont (d:ℕ):Continuous (sphereRBoundedMap d):=(sphereRadialMap_cont d).comp (sphereRhoClamp_cont d)
lemma sphereTBoundedMap_cont (d:ℕ):Continuous (sphereTBoundedMap d):=(sphereTangentMap_cont d).comp (sphereRhoClamp_cont d)
lemma sphereDBoundedMap_apply {d:ℕ} {r:ℝ} (hr:0≤ r) (hr1:r≤ sphereRhoEnd d) (u v:UnitSphere d):
    sphereDBoundedMap d r (u,v)=sphereDerivativeKernel r u v:=by
  change sphereDerivativeKernel (sphereRhoClamp d r) u v=_
  rw [sphereRhoClamp_eq hr hr1]
end
end R248.Actual

end
