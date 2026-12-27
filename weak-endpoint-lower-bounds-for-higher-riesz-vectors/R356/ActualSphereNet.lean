module

public import R356.ActualHarmonicPolynomial
public import R248.ActualSphereIsotropy
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib
public import R356.ActualGammaIntegral
public import R248.ActualConvolution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! ## R356.ActualHarmonicSupport -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal Pointwise RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

/-- The actual cone definition of sphere measure gives positive mass to every
nonempty relatively open spherical set. -/
theorem sphereProb_openPos {d:ℕ} (hd:0<d):(sphereProb d).IsOpenPosMeasure:=by
  have hS:(sphereSurface d).IsOpenPosMeasure:=by
    constructor
    intro s hs hne
    let e:=homeomorphUnitSphereProd (Space d)
    let J:Ioi (0:ℝ)→Prop:=fun r=>r.1<1
    have he : (Ioo (0:ℝ) 1 • (Subtype.val '' s) : Set (Space d)) =
        Subtype.val '' (e ⁻¹' (s ×ˢ Iio ⟨(1:ℝ),Set.mem_Ioi.2 one_pos⟩)) :=by
      rw [←Homeomorph.image_symm,image_image]
      ext x
      constructor
      · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
        exact ⟨(v,⟨r,hr.1⟩),⟨hv,hr.2⟩,rfl⟩
      · rintro ⟨⟨v,r⟩,⟨hv,hr⟩,rfl⟩
        exact ⟨r.1,⟨r.2,hr⟩,v.1,⟨v,hv,rfl⟩,rfl⟩
    have hOpen:IsOpen (Ioo (0:ℝ) 1 • (Subtype.val '' s):Set (Space d)):=by
      rw [he]
      exact isOpen_compl_singleton.isOpenMap_subtype_val _ ((hs.prod isOpen_Iio).preimage e.continuous)
    obtain ⟨u,hu⟩:=hne
    have hNe:(Ioo (0:ℝ) 1 • (Subtype.val '' s):Set (Space d)).Nonempty:=
      ⟨(1/2:ℝ) • u.1,1/2,by norm_num,u.1,⟨u,hu,rfl⟩,rfl⟩
    unfold sphereSurface
    rw [Measure.toSphere_apply' _ hs.measurableSet,finrank_euclideanSpace_fin]
    exact mul_ne_zero (show (d:ℝ≥0∞) ≠ 0 by exact_mod_cast hd.ne') (hOpen.measure_ne_zero volume hNe)
  letI:=hS
  unfold sphereProb
  exact Measure.isOpenPosMeasure_smul (sphereSurface d) (ENNReal.inv_ne_zero.mpr (sphereMass_ne_top d))

lemma harmonic_eq_of_sphere_eq {d k:ℕ} (hd:0<d) {f g:Space d→ℝ}
    (hf:SphereHom k f) (hg:SphereHom k g)
    (he:∀ u:UnitSphere d,f u.1=g u.1):f=g:=by
  have hNZ:∀ x:Space d,x≠0→f x=g x:=by
    intro x hx
    let u:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    have hx':x=‖x‖ • u.1:=by
      dsimp [u];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    rw [hx',hf.scale _ (norm_pos_iff.mpr hx),hg.scale _ (norm_pos_iff.mpr hx),he]
  funext x
  by_cases hx:x=0
  · subst x
    by_cases hk:k=0
    · subst k
      let i:Fin d:=⟨0,hd⟩
      have hu: sphereAxis i≠0:=by intro h;simpa [h] using sphereAxis_norm i
      rw [←sphereHom_degree_zero_const hf (sphereAxis i),←sphereHom_degree_zero_const hg (sphereAxis i)]
      exact hNZ _ hu
    · have h2:1<(2:ℝ)^k:=one_lt_pow₀ (by norm_num) hk
      have hF:=hf.scale 2 (by norm_num) 0
      have hG:=hg.scale 2 (by norm_num) 0
      rw [smul_zero] at hF hG
      have hzF:f 0=0:=by nlinarith
      have hzG:g 0=0:=by nlinarith
      rw [hzF,hzG]
  · exact hNZ x hx

local instance sphereCompact (d:ℕ):CompactSpace (UnitSphere d):=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance sphereProbability (d:ℕ) [Fact (0<d)]:IsProbabilityMeasure (sphereProb d):=
  sphereProb_probability Fact.out

/-- Restriction of an actual homogeneous harmonic polynomial to the genuine
surface L² space is injective, not merely an abstract spectral encoding. -/
theorem harmonicToLp_injective (d k:ℕ) [Fact (0<d)]:
    Function.Injective (sphereHarmonicToLp d k):=by
  letI:=sphereProb_openPos (d:=d) Fact.out
  intro f g h
  have hC:sphereHarmonicContinuous d k f=sphereHarmonicContinuous d k g:=
    (ContinuousMap.toLp_injective (sphereProb d)) h
  apply Subtype.ext
  apply Subtype.ext
  exact harmonic_eq_of_sphere_eq Fact.out f.1.2 g.1.2 (fun u=>congrArg (fun T:C(UnitSphere d,ℝ)=>T u) hC)

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R356.Actual

end

/-! ## R356.ActualHarmonicNonzero -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

def complexPlaneMap {d:ℕ} (i j:Fin d):Space d→L[ℝ]ℂ:=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜:=ℝ) i)+
    Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜:=ℝ) j)

lemma complexPlaneMap_apply {d:ℕ} (i j:Fin d) (x:Space d):
    complexPlaneMap i j x=(x i:ℂ)+Complex.I*(x j:ℂ):=by rfl

def realPlanePower {d:ℕ} (i j:Fin d) (k:ℕ) (x:Space d):ℝ:=
  ((complexPlaneMap i j x)^k).re

lemma planePower_derivative {d:ℕ} (i j l:Fin d) (k:ℕ) (x:Space d) (c:ℂ):
    spherePartial (fun y=> (c*(complexPlaneMap i j y)^(k+1)).re) l x=
      (c*(k+1:ℕ)*(complexPlaneMap i j x)^k*complexPlaneMap i j (sphereAxis l)).re:=by
  let L:=complexPlaneMap i j
  have hp:HasDerivAt (fun z:ℂ=>c*z^(k+1)) (c*(k+1:ℕ)*(L x)^k) (L x):=by
    convert (hasDerivAt_pow (k+1) (L x)).const_mul c using 1
    push_cast
    ring
  have hF:=((hp.hasFDerivAt.restrictScalars ℝ).comp x L.hasFDerivAt)
  have hR:=Complex.reCLM.hasFDerivAt.comp x hF
  unfold spherePartial
  have H:fderiv ℝ (fun y=> (c*(L y)^(k+1)).re) x= _:=hR.fderiv
  change (fderiv ℝ (fun y=> (c*(L y)^(k+1)).re) x) (sphereAxis l)=_
  rw [H]
  simp [L,ContinuousLinearMap.comp_apply] <;> ring

lemma realPlanePower_hom {d:ℕ} (i j:Fin d) (k:ℕ):SphereHom k (realPlanePower i j k):=by
  refine ⟨Complex.reCLM.contDiff.comp ((complexPlaneMap i j).contDiff.pow k),?_⟩
  intro r hr x
  unfold realPlanePower
  rw [map_smul,smul_pow]
  rw [Complex.real_smul];simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem realPlanePower_harmonic {d:ℕ} {i j:Fin d} (hij:i≠j) (k:ℕ):
    SphereHarmonic k (realPlanePower i j k):=by
  refine ⟨realPlanePower_hom i j k,?_⟩
  rcases k with _|_|k
  · exact (sphereHom_degree_zero_harmonic (realPlanePower_hom i j 0)).2
  · exact (sphereHom_degree_one_harmonic (realPlanePower_hom i j 1)).2
  intro x
  let L:=complexPlaneMap i j
  unfold sphereLaplacian
  have hD (l:Fin d):spherePartial (realPlanePower i j (k+2)) l=fun y=>
      (((k+2:ℕ):ℂ)*L (sphereAxis l)*(L y)^(k+1)).re:=by
    funext y
    change spherePartial (fun y=> (L y^(k+2)).re) l y=_
    have h:=planePower_derivative i j l (k+1) y 1
    simp only [one_mul] at h
    rw [show (fun y:Space d=> (L y^(k+2)).re)=(fun y=> (1*(L y)^(k+2)).re) by funext y;rw [one_mul]]
    rw [planePower_derivative]
    apply congrArg Complex.re
    push_cast
    ring
  simp_rw [hD]
  have h (l:Fin d):spherePartial (fun y=> (((k+2:ℕ):ℂ)*L (sphereAxis l)*(L y)^(k+1)).re) l x=
      ((((k+2:ℕ):ℂ)*(k+1:ℕ)*(L x)^k)*(L (sphereAxis l))^2).re:=by
    rw [planePower_derivative i j l k x (((k+2:ℕ):ℂ)*L (sphereAxis l))]
    apply congrArg Complex.re
    ring
  simp_rw [h]
  have hS:∑ l:Fin d,(L (sphereAxis l))^2=0:=by
    classical
    have he (l:Fin d):(L (sphereAxis l))^2=(if i=l then 1 else if j=l then -1 else 0):=by
      dsimp [L]
      rw [complexPlaneMap_apply,sphereAxis_apply,sphereAxis_apply]
      by_cases hi:i=l
      · subst l;simp [hij,Ne.symm hij]
      · by_cases hj:j=l
        · subst l;simp [hi,hij,Complex.I_sq]
        · simp [hi,hj]
    simp_rw [he]
    rw [show (fun l:Fin d=>if i=l then (1:ℂ) else if j=l then -1 else 0)=
      (fun l=>(if i=l then 1 else 0)-(if j=l then 1 else 0)) by
      funext l;by_cases h:i=l <;> by_cases h':j=l <;> simp_all]
    simp [sum_sub_distrib]
  change (∑ l:Fin d,Complex.reCLM ((((k+2:ℕ):ℂ)*(k+1:ℕ)*(L x)^k)*(L (sphereAxis l))^2))=0
  rw [←map_sum]
  change (∑ l:Fin d,(((k+2:ℕ):ℂ)*(k+1:ℕ)*(L x)^k)*(L (sphereAxis l))^2).re=0
  rw [←mul_sum,hS,mul_zero,Complex.zero_re]

lemma realPlanePower_axis {d:ℕ} {i j:Fin d} (hij:i≠j) (k:ℕ):
    realPlanePower i j k (sphereAxis i)=1:=by
  unfold realPlanePower
  simp [complexPlaneMap_apply,sphereAxis_apply,hij,Ne.symm hij]

end
end R356.Actual

end

/-! ## R356.ActualHarmonicRotation -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

lemma spherePartial_comp_isometry {d:ℕ} {f:Space d→ℝ} (hf:Differentiable ℝ f)
    (U:Space d≃ₗᵢ[ℝ] Space d) (i:Fin d) (x:Space d):
    spherePartial (fun y=>f (U y)) i x=
      ∑ j:Fin d,(U (sphereAxis i)) j*spherePartial f j (U x):=by
  have H:=((hf (U x)).hasFDerivAt.comp x U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  unfold spherePartial at ⊢
  change (fderiv ℝ (f ∘ U) x) (sphereAxis i)=_
  rw [H]
  change (fderiv ℝ f (U x)) (U (sphereAxis i))=_
  exact sphere_fderiv_sum f (U x) (U (sphereAxis i))

lemma spherePartial_sum_actual {ι:Type*} [Fintype ι] {d:ℕ}
    (f:ι→Space d→ℝ) (hf:∀ j,Differentiable ℝ (f j)) (i:Fin d) (x:Space d):
    spherePartial (fun y=>∑ j,f j y) i x=∑ j,spherePartial (f j) i x:=by
  unfold spherePartial
  have H:=HasFDerivAt.sum (u:=univ) (fun j _=>(hf j x).hasFDerivAt)
  have he : (fun y => ∑ j, f j y) = ∑ j, f j := by
    funext y
    simp only [Finset.sum_apply]
  rw [he]
  rw [H.fderiv,_root_.sum_apply]

lemma rotation_entry_sum {d:ℕ} (U:Space d≃ₗᵢ[ℝ] Space d) (j k:Fin d):
    ∑ i:Fin d,(U (sphereAxis i)) j*(U (sphereAxis i)) k=if j=k then 1 else 0:=by
  have H (i j:Fin d): (U (sphereAxis i)) j=(U.symm (sphereAxis j)) i:=by
    calc
      _=⟪U (sphereAxis i),sphereAxis j⟫_ℝ:=(sphereAxis_inner _ _).symm
      _=⟪U (sphereAxis i),U (U.symm (sphereAxis j))⟫_ℝ:=by rw [U.apply_symm_apply]
      _=⟪sphereAxis i,U.symm (sphereAxis j)⟫_ℝ:=U.inner_map_map _ _
      _=_:=by rw [real_inner_comm,sphereAxis_inner]
  simp_rw [H]
  have HE:∑ i:Fin d,(U.symm (sphereAxis j)) i*(U.symm (sphereAxis k)) i=
      ⟪U.symm (sphereAxis j),U.symm (sphereAxis k)⟫_ℝ:=by
    rw [PiLp.inner_apply]
    congr 1
    funext i
    rw [real_inner_comm,RCLike.inner_apply]
    simp
  rw [HE,U.symm.inner_map_map,sphereAxis_inner]
  unfold sphereAxis
  by_cases h:j=k
  · subst k; simp
  · simp [h,Ne.symm h]

theorem sphereLaplacian_comp_isometry {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ ⊤ f)
    (U:Space d≃ₗᵢ[ℝ] Space d) (x:Space d):
    sphereLaplacian (fun y=>f (U y)) x=sphereLaplacian f (U x):=by
  have hD: Differentiable ℝ f:=hf.differentiable (by simp)
  have hD' (j:Fin d):Differentiable ℝ (spherePartial f j):=(spherePartial_contDiff hf j).differentiable (by simp)
  unfold sphereLaplacian
  have hInner (i:Fin d):spherePartial (spherePartial (fun y=>f (U y)) i) i x=
    ∑ j:Fin d,(U (sphereAxis i)) j*∑ k:Fin d,(U (sphereAxis i)) k*spherePartial (spherePartial f j) k (U x):=by
      have H:spherePartial (fun y=>f (U y)) i=fun y=>∑ j:Fin d,(U (sphereAxis i)) j*spherePartial f j (U y):=
        funext (spherePartial_comp_isometry hD U i)
      rw [H]
      have hDiff:∀ j:Fin d,Differentiable ℝ (fun y=> (U (sphereAxis i)) j*spherePartial f j (U y)):=fun j=>
        ((differentiable_const _).mul ((hD' j).comp U.differentiable))
      rw [spherePartial_sum_actual _ hDiff]
      apply sum_congr rfl
      intro j _
      have hSub:DifferentiableAt ℝ (fun y:Space d=>spherePartial f j (U y)) x:=((hD' j).comp U.differentiable) x
      rw [spherePartial_const_mul hSub _ i,spherePartial_comp_isometry (hD' j) U i x]
  simp_rw [hInner]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  calc
    _=∑ k:Fin d,(∑ i:Fin d,(U (sphereAxis i)) j*(U (sphereAxis i)) k)*spherePartial (spherePartial f j) k (U x):=by
      apply sum_congr rfl;intro k _;rw [sum_mul]
      apply sum_congr rfl;intro i _;ring
    _=_:=by simp_rw [rotation_entry_sum,ite_mul,one_mul,zero_mul];simp

theorem sphereHarmonic_comp_isometry {d k:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic k f)
    (U:Space d≃ₗᵢ[ℝ] Space d):SphereHarmonic k (fun x=>f (U x)):=by
  refine ⟨⟨hf.1.smooth.comp U.toContinuousLinearEquiv.contDiff,?_⟩,?_⟩
  · intro r hr x
    rw [map_smul,hf.1.scale r hr]
  · intro x
    rw [sphereLaplacian_comp_isometry hf.1.smooth U,hf.2]

end
end R356.Actual

end

/-! ## R356.ActualAddition -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2900000

local instance addSphereCompact (d:ℕ):CompactSpace (UnitSphere d):=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance addSphereProbability (d:ℕ) [Fact (0<d)]:IsProbabilityMeasure (sphereProb d):=
  sphereProb_probability Fact.out

def harmEquiv (d k:ℕ) [Fact (0<d)]:
    sphereHarmonicSubspace d k ≃ₗ[ℝ] sphereHarmonicImage d k:=
  LinearEquiv.ofInjective _ (harmonicToLp_injective d k)

def harmEval (d k:ℕ) [Fact (0<d)] (u:Space d):sphereHarmonicImage d k→ₗ[ℝ]ℝ where
  toFun f:=((harmEquiv d k).symm f).1.1 u
  map_add':=by intro f g;rw [map_add];rfl
  map_smul':=by intro c f;rw [map_smul];rfl

lemma harmEval_harmonic {d k:ℕ} [Fact (0<d)] (f:sphereHarmonicImage d k):
    SphereHarmonic k (fun u=>harmEval d k u f):=
  sphereHarmonicSubspace_harmonic ((harmEquiv d k).symm f)

lemma harmEval_inner {d k:ℕ} [Fact (0<d)] (f g:sphereHarmonicImage d k):
    ⟪f,g⟫_ℝ=∫ u:UnitSphere d,harmEval d k u.1 f*harmEval d k u.1 g ∂sphereProb d:=by
  have hf:(sphereHarmonicToLp d k ((harmEquiv d k).symm f))=f.1:=
    congrArg Subtype.val ((harmEquiv d k).apply_symm_apply f)
  have hg:(sphereHarmonicToLp d k ((harmEquiv d k).symm g))=g.1:=
    congrArg Subtype.val ((harmEquiv d k).apply_symm_apply g)
  change ⟪f.1,g.1⟫_ℝ=_
  rw [←hf,←hg,sphereHarmonicToLp_inner]
  rfl

def harmonicRotate {d k:ℕ} [Fact (0<d)] (U:Space d≃ₗᵢ[ℝ] Space d)
    (f:sphereHarmonicImage d k):sphereHarmonicImage d k:=
  harmEquiv d k ⟨⟨fun x=>harmEval d k (U x) f,(sphereHarmonic_comp_isometry (harmEval_harmonic f) U).1⟩,
      (sphereHarmonic_comp_isometry (harmEval_harmonic f) U).2⟩

lemma harmonicRotate_eval {d k:ℕ} [Fact (0<d)] (U:Space d≃ₗᵢ[ℝ] Space d)
    (f:sphereHarmonicImage d k) (x:Space d):
    harmEval d k x (harmonicRotate U f)=harmEval d k (U x) f:=by
  unfold harmEval harmonicRotate
  rw [LinearMap.coe_mk,AddHom.coe_mk]
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma harmEval_ext {d k:ℕ} [Fact (0<d)] {f g:sphereHarmonicImage d k}
    (h:∀ x,harmEval d k x f=harmEval d k x g):f=g:=by
  apply (harmEquiv d k).symm.injective
  apply Subtype.ext
  apply Subtype.ext
  exact funext h

def harmonicRotationEquiv {d k:ℕ} [Fact (0<d)] (U:Space d≃ₗᵢ[ℝ] Space d):
    sphereHarmonicImage d k ≃ₗ[ℝ] sphereHarmonicImage d k where
  toFun:=harmonicRotate U
  invFun:=harmonicRotate U.symm
  left_inv f:=by apply harmEval_ext;intro x;rw [harmonicRotate_eval,harmonicRotate_eval,U.apply_symm_apply]
  right_inv f:=by apply harmEval_ext;intro x;rw [harmonicRotate_eval,harmonicRotate_eval,U.symm_apply_apply]
  map_add' f g:=by apply harmEval_ext;intro x;simp only [harmonicRotate_eval,map_add]
  map_smul' c f:=by apply harmEval_ext;intro x;simp only [harmonicRotate_eval,map_smul];rfl

lemma harmonicRotate_inner {d k:ℕ} [Fact (0<d)] (U:Space d≃ₗᵢ[ℝ] Space d)
    (f g:sphereHarmonicImage d k):⟪harmonicRotate U f,harmonicRotate U g⟫_ℝ=⟪f,g⟫_ℝ:=by
  rw [harmEval_inner,harmEval_inner]
  simp_rw [harmonicRotate_eval]
  exact (sphereProb_invariant U).integral_comp (sphereIsometry U).measurableEmbedding (fun u:UnitSphere d=>harmEval d k u.1 f*harmEval d k u.1 g)

def harmonicRotation {d k:ℕ} [Fact (0<d)] (U:Space d≃ₗᵢ[ℝ] Space d):
    sphereHarmonicImage d k ≃ₗᵢ[ℝ] sphereHarmonicImage d k where
  toLinearEquiv:=harmonicRotationEquiv U
  norm_map' f:=by
    change ‖harmonicRotate U f‖=‖f‖
    rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner f,harmonicRotate_inner]

lemma sphere_axis_to_point {d:ℕ} (i:Fin d) (u:UnitSphere d):
    ∃ U:Space d≃ₗᵢ[ℝ]Space d,U (sphereAxis i)=u.1:=by
  let w:Fin d→Space d:=fun _=>u.1
  let S:Set (Fin d):={i}
  have hW:Orthonormal ℝ (S.restrict w):=by
    rw [orthonormal_iff_ite]
    intro a b
    have ha:a.1=i:=a.2
    have hb:b.1=i:=b.2
    have h:a=b:=Subtype.ext (ha.trans hb.symm)
    subst b
    change ⟪u.1,u.1⟫_ℝ=(if a=a then 1 else 0)
    rw [if_pos rfl,real_inner_self_eq_norm_sq,sphere_unit_norm,one_pow]
  obtain ⟨B,hB⟩:=hW.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace_fin] : Module.finrank ℝ (Space d)=Fintype.card (Fin d))
  refine ⟨B.repr.symm,?_⟩
  unfold sphereAxis
  rw [B.repr_symm_single,hB i (by simp [S])]

lemma sphere_isometry_transitive {d:ℕ} (hd:0<d) (u v:UnitSphere d):
    ∃ U:Space d≃ₗᵢ[ℝ]Space d,U u.1=v.1:=by
  obtain ⟨U,hU⟩:=sphere_axis_to_point ⟨0,hd⟩ u
  obtain ⟨V,hV⟩:=sphere_axis_to_point ⟨0,hd⟩ v
  exact ⟨U.symm.trans V,by rw [LinearIsometryEquiv.trans_apply,←hU,U.symm_apply_apply,hV]⟩

/-- Actual diagonal of the harmonic reproducing kernel is basis-independent. -/
lemma harmEval_diag_basis {d k:ℕ} [Fact (0<d)] {ι κ:Type*} [Fintype ι] [Fintype κ]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k))
    (c:OrthonormalBasis κ ℝ (sphereHarmonicImage d k)) (u:Space d):
    (∑ i,harmEval d k u (b i)^2)=∑ j,harmEval d k u (c j)^2:=by
  let F:=harmEval d k u
  let v:=∑ i,F (b i) • b i
  have hRepr (x:sphereHarmonicImage d k):⟪v,x⟫_ℝ=F x:=by
    unfold v
    simp only [sum_inner]
    have hF:=congrArg F (b.sum_repr' x)
    rw [map_sum] at hF
    simp only [map_smul,smul_eq_mul] at hF
    rw [←hF]
    apply sum_congr rfl
    intro i _
    exact (real_inner_smul_left (b i) x (F (b i))).trans (mul_comm _ _)
  change (∑ i,F (b i)^2)=∑ i,F (c i)^2
  simp_rw [←hRepr,pow_two]
  have hb:=b.sum_inner_mul_inner v v
  have hc:=c.sum_inner_mul_inner v v
  calc
    _=∑ i,⟪v,b i⟫_ℝ *⟪b i,v⟫_ℝ:=by
      apply sum_congr rfl;intro i _;rw [real_inner_comm (b i) v]
    _=⟪v,v⟫_ℝ:=hb
    _=∑ i,⟪v,c i⟫_ℝ *⟪c i,v⟫_ℝ:=hc.symm
    _=_:=by apply sum_congr rfl;intro i _;rw [real_inner_comm (c i) v]

lemma harmEval_diag_const {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u v:UnitSphere d):
    (∑ i,harmEval d k u.1 (b i)^2)=∑ i,harmEval d k v.1 (b i)^2:=by
  obtain ⟨U,hU⟩:=sphere_isometry_transitive Fact.out u v
  rw [←hU]
  have h:=harmEval_diag_basis b (b.map (harmonicRotation U)) u.1
  simp only [OrthonormalBasis.map_apply] at h
  have hEval (i:ι):harmEval d k u.1 ((harmonicRotation U) (b i))=harmEval d k (U u.1) (b i):=harmonicRotate_eval U (b i) u.1
  simp_rw [hEval] at h
  exact h

theorem harmEval_addition {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d):
    ∑ i,harmEval d k u.1 (b i)^2=Fintype.card ι:=by
  let A:=fun v:UnitSphere d=>∑ i,harmEval d k v.1 (b i)^2
  have hconst:A=fun _=>A u:=funext (fun v=>harmEval_diag_const b v u)
  have hInt:∀ i:ι,Integrable (fun v:UnitSphere d=>harmEval d k v.1 (b i)^2) (sphereProb d):=by
    intro i
    exact ((harmEval_harmonic (b i)).1.smooth.continuous.comp continuous_subtype_val).pow 2 |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI: (∫ v,A v ∂sphereProb d)=(Fintype.card ι:ℝ):=by
    unfold A
    rw [integral_finsetSum _ (fun i _=>hInt i)]
    have hEach (i:ι): (∫ v:UnitSphere d,harmEval d k v.1 (b i)^2 ∂sphereProb d)=1:=by
      rw [←show ⟪b i,b i⟫_ℝ=(∫ v:UnitSphere d,harmEval d k v.1 (b i)^2 ∂sphereProb d) from by
        rw [harmEval_inner];simp [pow_two]]
      rw [real_inner_self_eq_norm_sq,b.orthonormal.1 i,one_pow]
    simp [hEach]
  rw [hconst,integral_const,Measure.real,sphereProb_univ (d:=d) Fact.out,ENNReal.toReal_one,one_smul] at hI
  exact hI

end
end R356.Actual

end

/-! ## R356.ActualNormalizedBasis -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1800000

local instance imageFinite (d k:ℕ) [Fact (0<d)]:FiniteDimensional ℝ (sphereHarmonicImage d k):=by
  letI:=sphereHarmonicSubspace_finiteDimensional d k
  unfold sphereHarmonicImage
  infer_instance

theorem harmImage_nontrivial {d:ℕ} [Fact (0<d)] (hd:2≤d) (k:ℕ):
    Nontrivial (sphereHarmonicImage d k):=by
  let i:Fin d:=⟨0,by omega⟩
  let j:Fin d:=⟨1,by omega⟩
  have hij:i≠j:=by intro h;exact (by norm_num: (0:ℕ)≠1) (congrArg Fin.val h)
  let P:sphereHarmonicSubspace d k:=⟨⟨realPlanePower i j k,(realPlanePower_harmonic hij k).1⟩,
    (realPlanePower_harmonic hij k).2⟩
  have hp:P≠0:=by
    intro h
    have hE:=congrArg (fun q:sphereHarmonicSubspace d k=>q.1.1 (sphereAxis i)) h
    change realPlanePower i j k (sphereAxis i)=0 at hE
    rw [realPlanePower_axis hij k] at hE
    norm_num at hE
  exact ⟨⟨harmEquiv d k P,0,by intro h;apply hp;apply (harmEquiv d k).injective;simpa only [map_zero] using h⟩⟩

lemma harmBasis_card_pos {d k:ℕ} [Fact (0<d)] (hd:2≤d) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)):0<Fintype.card ι:=by
  letI:=harmImage_nontrivial hd k
  rw [←Module.finrank_eq_card_basis b.toBasis]
  exact Module.finrank_pos

/-- The paper's renormalized harmonic vector; the basis is arbitrary and
orthonormal in the genuine surface L² inner product. -/
def harmY {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (i:ι) (x:Space d):ℝ:=
  (Real.sqrt (Fintype.card ι:ℝ))⁻¹*harmEval d k x (b i)

theorem harmY_harmonic {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (i:ι):SphereHarmonic k (harmY b i):=by
  let f:= (harmEquiv d k).symm (b i)
  let Q:sphereHarmonicSubspace d k:=(Real.sqrt (Fintype.card ι:ℝ))⁻¹ • f
  exact sphereHarmonicSubspace_harmonic Q

theorem harmY_addition {d k:ℕ} [Fact (0<d)] (hd:2≤d) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d):
    ∑ i,harmY b i u.1^2=1:=by
  have hN:0<(Fintype.card ι:ℝ):=by exact_mod_cast harmBasis_card_pos hd b
  unfold harmY
  simp_rw [mul_pow]
  rw [←mul_sum,harmEval_addition b u,inv_pow,Real.sq_sqrt hN.le,inv_mul_cancel₀ hN.ne']

lemma harmY_inner {d k:ℕ} [Fact (0<d)] (hd:2≤d) {ι:Type*} [Fintype ι] [DecidableEq ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (i j:ι):
    ∫ u:UnitSphere d,harmY b i u.1*harmY b j u.1 ∂sphereProb d =
      if i=j then (Fintype.card ι:ℝ)⁻¹ else 0:=by
  have hN:0<(Fintype.card ι:ℝ):=by exact_mod_cast harmBasis_card_pos hd b
  let C:ℝ:=(Real.sqrt (Fintype.card ι:ℝ))⁻¹
  have hE:(fun u:UnitSphere d=>harmY b i u.1*harmY b j u.1)=
      fun u=>C^2*(harmEval d k u.1 (b i)*harmEval d k u.1 (b j)):=by
    funext u;unfold harmY C;ring
  rw [hE,integral_const_mul,←harmEval_inner,orthonormal_iff_ite.mp b.orthonormal]
  unfold C
  rw [inv_pow,Real.sq_sqrt hN.le]
  split_ifs <;> ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R356.Actual

end

/-! ## R356.Constants -/

@[expose] public section

/-!
# R356: Constants and Gamma Function Bounds

This module formalizes the geometric and singular-integral constants from Section 1–2 of
*Weak Endpoint Lower Bounds for Higher Riesz Vectors* (R356):
- `sphereArea d`: $S_d = \frac{2 \pi^{d/2}}{\Gamma(d/2)}$
- `unitBallVol d`: $v_d = \frac{S_d}{d}$
- `kernelConst d k`: $c_{d,k} = \frac{\Gamma((d+k)/2)}{\pi^{d/2} \Gamma(k/2)}$
- `weakLowerBound d k`: $D_{d,k} = \frac{2 \Gamma((d+k)/2)}{d \Gamma(d/2) \Gamma(k/2)}$

It proves exact algebraic identities, positivity, explicit even-$k$ product formulas,
and the uniform asymptotic lower bound $D_{d,k} \ge \alpha_k d^{k/2 - 1}$ for all $d \ge 2$
(via exact recursion for even $k$ and the elementary Gamma-ratio lower bound
$\Gamma(z + 1/2) / \Gamma(z) \ge \sqrt{z / 2}$ or Cauchy–Schwarz / log-convexity).
-/

open Real

namespace R356

/-- Surface area of the unit sphere $S^{d-1}$ in $\mathbb{R}^d$:
$S_d = \frac{2\pi^{d/2}}{\Gamma(d/2)}$. -/
noncomputable def sphereArea (d : ℕ) : ℝ :=
  2 * π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2)

/-- Volume of the unit ball $B^d$ in $\mathbb{R}^d$:
$v_d = S_d / d$. -/
noncomputable def unitBallVol (d : ℕ) : ℝ :=
  sphereArea d / d

/-- Normalization constant of the degree-$k$ higher Riesz kernel in $\mathbb{R}^d$:
$c_{d,k} = \frac{\Gamma((d+k)/2)}{\pi^{d/2} \Gamma(k/2)}$. -/
noncomputable def kernelConst (d k : ℕ) : ℝ :=
  Gamma (((d : ℝ) + k) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ((k : ℝ) / 2))

/-- The weak $(1,1)$ lower bound constant in Theorem 1.1:
$D_{d,k} = \frac{2\Gamma((d+k)/2)}{d \Gamma(d/2) \Gamma(k/2)}$. -/
noncomputable def weakLowerBound (d k : ℕ) : ℝ :=
  2 * Gamma (((d : ℝ) + k) / 2) / ((d : ℝ) * Gamma ((d : ℝ) / 2) * Gamma ((k : ℝ) / 2))

theorem sphereArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < sphereArea d := by
  unfold sphereArea
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hG : 0 < Gamma ((d : ℝ) / 2) := Gamma_pos_of_pos hd_pos
  have hpi : 0 < π ^ ((d : ℝ) / 2) := rpow_pos_of_pos pi_pos _
  positivity

theorem unitBallVol_pos {d : ℕ} (hd : 1 ≤ d) : 0 < unitBallVol d := by
  unfold unitBallVol
  have hS := sphereArea_pos hd
  have hd_pos : (0 : ℝ) < d := by positivity
  positivity

theorem kernelConst_pos {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) : 0 < kernelConst d k := by
  unfold kernelConst
  have h1 : 0 < Gamma (((d : ℝ) + k) / 2) := Gamma_pos_of_pos (by positivity)
  have h2 : 0 < π ^ ((d : ℝ) / 2) := rpow_pos_of_pos pi_pos _
  have h3 : 0 < Gamma ((k : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  positivity

theorem weakLowerBound_pos {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) : 0 < weakLowerBound d k := by
  unfold weakLowerBound
  have h1 : 0 < Gamma (((d : ℝ) + k) / 2) := Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Gamma ((d : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Gamma ((k : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have hd_pos : (0 : ℝ) < d := by positivity
  positivity

/-- Identity $S_d = d \cdot v_d$. -/
theorem sphereArea_eq_d_mul_vol {d : ℕ} (hd : 1 ≤ d) :
    sphereArea d = (d : ℝ) * unitBallVol d := by
  unfold unitBallVol
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Key constant identity from Lemma 2.1: $\frac{c_{d,k} S_d}{d} = D_{d,k}$. -/
theorem kernelConst_mul_sphereArea_div_d {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    kernelConst d k * sphereArea d / d = weakLowerBound d k := by
  unfold kernelConst sphereArea weakLowerBound
  have hpi : π ^ ((d : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have hGd : Gamma ((d : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hGk : Gamma ((k : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp <;> ring


/-- Equivalent form used in Proposition 5.1: $c_{d,k} v_d = D_{d,k}$. -/
theorem kernelConst_mul_vol {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    kernelConst d k * unitBallVol d = weakLowerBound d k := by
  rw [unitBallVol, ← mul_div_assoc, kernelConst_mul_sphereArea_div_d hd hk]

/-- Exact value at $k = 2$: $D_{d,2} = 1$ for all $d \ge 1$. -/
theorem weakLowerBound_k_two {d : ℕ} (hd : 1 ≤ d) :
    weakLowerBound d 2 = 1 := by
  unfold weakLowerBound
  have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have hdk : ((d : ℝ) + (2 : ℕ)) / 2 = (d : ℝ) / 2 + 1 := by push_cast; ring
  rw [h2, Gamma_one, hdk, Gamma_add_one (by positivity)]
  have hGd : Gamma ((d : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Exact value at $k = 4$: $D_{d,4} = (d + 2) / 2$ for all $d \ge 1$. -/
theorem weakLowerBound_k_four {d : ℕ} (hd : 1 ≤ d) :
    weakLowerBound d 4 = ((d : ℝ) + 2) / 2 := by
  unfold weakLowerBound
  have h4 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
  have hG2 : Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one, mul_one]
  have hdk : ((d : ℝ) + (4 : ℕ)) / 2 = ((d : ℝ) / 2 + 1) + 1 := by push_cast; ring
  rw [h4, hG2, hdk, Gamma_add_one (by positivity), Gamma_add_one (by positivity)]
  have hGd : Gamma ((d : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp <;> ring


/-- Stepping identity for the Gamma ratio:
$\frac{\Gamma(z + m)}{\Gamma(z)} = \prod_{j=0}^{m-1} (z + j)$. -/
theorem gamma_add_nat_eq_prod (z : ℝ) (hz : 0 < z) :
    ∀ m : ℕ, Gamma (z + m) = Gamma z * ∏ j ∈ Finset.range m, (z + j)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity),
      gamma_add_nat_eq_prod z hz m, Finset.prod_range_succ]
    ring

/-- Lower bound for even shift of Gamma: $\Gamma(z + m) \ge z^m \Gamma(z)$ for $z > 0$. -/
theorem gamma_add_nat_ge_pow_mul (z : ℝ) (hz : 0 < z) (m : ℕ) :
    z ^ m * Gamma z ≤ Gamma (z + m) := by
  rw [gamma_add_nat_eq_prod z hz m, mul_comm]
  gcongr
  calc z ^ m = ∏ _j ∈ Finset.range m, z := by simp
    _ ≤ ∏ j ∈ Finset.range m, (z + j) := by
      refine Finset.prod_le_prod₀ (fun _ _ => hz.le) (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j])

/-- For every even $k = 2m$ ($m \ge 1$) and $d \ge 1$, the exact leading lower bound holds:
$D_{d, 2m} \ge \frac{2^{1-m}}{\Gamma(m)} d^{m-1}$. -/
theorem weakLowerBound_even_ge {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    2 ^ (1 - (m : ℤ)) / Gamma (m : ℝ) * (d : ℝ) ^ ((m : ℝ) - 1) ≤ weakLowerBound d (2 * m) := by
  unfold weakLowerBound
  have hd_pos : (0 : ℝ) < d := by positivity
  have hz_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hGd : 0 < Gamma ((d : ℝ) / 2) := Gamma_pos_of_pos hz_pos
  have hGm : 0 < Gamma (m : ℝ) := Gamma_pos_of_pos (by positivity)
  have h1 : (((d : ℝ) + ((2 * m : ℕ) : ℝ)) / 2) = (d : ℝ) / 2 + m := by push_cast; ring
  have h2 : (((2 * m : ℕ) : ℝ) / 2) = (m : ℝ) := by push_cast; ring
  rw [h1, h2]
  have hstep := gamma_add_nat_ge_pow_mul ((d : ℝ) / 2) hz_pos m
  have hbound : 2 * (((d : ℝ) / 2) ^ m * Gamma ((d : ℝ) / 2)) /
      ((d : ℝ) * Gamma ((d : ℝ) / 2) * Gamma (m : ℝ)) ≤
      2 * Gamma ((d : ℝ) / 2 + m) / ((d : ℝ) * Gamma ((d : ℝ) / 2) * Gamma (m : ℝ)) := by
    gcongr
  refine le_trans ?_ hbound
  have hGd_ne : Gamma ((d : ℝ) / 2) ≠ 0 := hGd.ne'
  have hGm_ne : Gamma (m : ℝ) ≠ 0 := hGm.ne'
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hrpow : (d : ℝ) ^ ((m : ℝ) - 1) = (d : ℝ) ^ m / (d : ℝ) := by
    rw [rpow_sub hd_pos, rpow_natCast, rpow_one]
  rw [hrpow]
  have hzpow : (2 : ℝ) ^ (1 - (m : ℤ)) = 2 / (2 : ℝ) ^ m := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
  rw [hzpow, div_pow]
  apply le_of_eq
  have : Gamma ((d : ℝ) * (1 / 2)) ≠ 0 := by rwa [show (d : ℝ) * (1 / 2) = (d : ℝ) / 2 by ring]
  field_simp [this, hGd_ne, hGm_ne, hd_ne] <;> ring


/-- A clean lower bound on the shift-by-$1/2$ ratio:
for $z > 0$, if we pass a uniform lower bound $\Gamma(z + 1/2) \ge \gamma \sqrt{z} \Gamma(z)$
(which holds for all $z \ge 1$ by log-convexity/Gautschi's inequality: $\gamma = 1/\sqrt{2}$),
we get the full odd-$k$ lower bound. -/
theorem weakLowerBound_odd_ge {d m : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hhalf : γ * Real.sqrt ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2) ≤ Gamma ((d : ℝ) / 2 + 1 / 2)) :
    γ * 2 ^ (1 - ((2 * m + 1 : ℕ) : ℝ) / 2) / Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) *
      (d : ℝ) ^ ((((2 * m + 1 : ℕ) : ℝ) / 2) - 1) ≤ weakLowerBound d (2 * m + 1) := by
  unfold weakLowerBound
  have hd_pos : (0 : ℝ) < d := by positivity
  have hz_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hGd : 0 < Gamma ((d : ℝ) / 2) := Gamma_pos_of_pos hz_pos
  have hGk : 0 < Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have h1 : (((d : ℝ) + ((2 * m + 1 : ℕ) : ℝ)) / 2) = ((d : ℝ) / 2 + 1 / 2) + m := by
    push_cast; ring
  rw [h1]
  have hstep1 := gamma_add_nat_ge_pow_mul ((d : ℝ) / 2 + 1 / 2) (by positivity) m
  have hstep2 : ((d : ℝ) / 2) ^ m ≤ ((d : ℝ) / 2 + 1 / 2) ^ m := by
    gcongr; linarith
  have hnum : ((d : ℝ) / 2) ^ m * (γ * Real.sqrt ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2)) ≤
      Gamma (((d : ℝ) / 2 + 1 / 2) + m) := by
    calc ((d : ℝ) / 2) ^ m * (γ * Real.sqrt ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2))
        ≤ ((d : ℝ) / 2 + 1 / 2) ^ m * Gamma ((d : ℝ) / 2 + 1 / 2) := by
          exact mul_le_mul hstep2 hhalf (by positivity) (by positivity)
      _ ≤ Gamma (((d : ℝ) / 2 + 1 / 2) + m) := hstep1
  have hbound : 2 * (((d : ℝ) / 2) ^ m * (γ * Real.sqrt ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2))) /
      ((d : ℝ) * Gamma ((d : ℝ) / 2) * Gamma (((2 * m + 1 : ℕ) : ℝ) / 2)) ≤
      2 * Gamma (((d : ℝ) / 2 + 1 / 2) + m) /
      ((d : ℝ) * Gamma ((d : ℝ) / 2) * Gamma (((2 * m + 1 : ℕ) : ℝ) / 2)) := by
    gcongr
  refine le_trans ?_ hbound
  have hpow_d : (d : ℝ) ^ ((((2 * m + 1 : ℕ) : ℝ) / 2) - 1) =
      (d : ℝ) ^ m * Real.sqrt (d : ℝ) / (d : ℝ) := by
    rw [rpow_sub hd_pos, rpow_one]
    congr 1
    rw [show (((2 * m + 1 : ℕ) : ℝ) / 2) = (m : ℝ) + 1 / 2 by push_cast; ring,
      rpow_add hd_pos, rpow_natCast, Real.sqrt_eq_rpow]
  have hpow_2 : (2 : ℝ) ^ (1 - ((2 * m + 1 : ℕ) : ℝ) / 2) =
      2 / ((2 : ℝ) ^ m * Real.sqrt 2) := by
    rw [rpow_sub (by norm_num : (0 : ℝ) < 2), rpow_one]
    congr 1
    rw [show (((2 * m + 1 : ℕ) : ℝ) / 2) = (m : ℝ) + 1 / 2 by push_cast; ring,
      rpow_add (by norm_num : (0 : ℝ) < 2), rpow_natCast, Real.sqrt_eq_rpow]
  rw [hpow_d, hpow_2, div_pow, Real.sqrt_div hd_pos.le]
  have hGd_ne : Gamma ((d : ℝ) / 2) ≠ 0 := hGd.ne'
  have hGk_ne : Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) ≠ 0 := hGk.ne'
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  apply le_of_eq
  have : Gamma ((d : ℝ) * (1 / 2)) ≠ 0 := by rwa [show (d : ℝ) * (1 / 2) = (d : ℝ) / 2 by ring]
  field_simp [this, hGd_ne, hGk_ne, hd_ne, hsq2] <;> ring


/-- Gautschi-type lower bound for the half-step Gamma ratio at $z = d/2$ ($d \ge 2$):
for every $d \ge 2$, $\frac{\Gamma(d/2 + 1/2)}{\Gamma(d/2)} \ge \frac{1}{\sqrt{2}} \sqrt{d/2}$.
Proved by induction on $d$ with base cases $d = 2$ and $d = 3$, using $\Gamma(z+1) = z\Gamma(z)$! -/
theorem gamma_half_step_lower :
    ∀ d : ℕ, 2 ≤ d →
      (1 / Real.sqrt 2) * Real.sqrt ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2) ≤
        Gamma ((d : ℝ) / 2 + 1 / 2)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [h1, Gamma_one, Real.sqrt_one, mul_one, mul_one]
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_iff₀ hsq2_pos]
    have h : 1 ≤ Real.sqrt π * Real.sqrt 2 / 2 := by
      have h2pi : (2 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
      have hprod : 4 ≤ π * 2 := by linarith
      have hsq : Real.sqrt 4 ≤ Real.sqrt (π * 2) := Real.sqrt_le_sqrt hprod
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul Real.pi_pos.le] at hsq
      linarith
    linarith
  | 3, _ => by
    have hG32 : Gamma (((3 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt π := by
      rw [show ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 by norm_num,
        Gamma_add_one (by norm_num), Gamma_one_half_eq]
    have hG2 : Gamma (((3 : ℕ) : ℝ) / 2 + 1 / 2) = 1 := by
      rw [show ((3 : ℕ) : ℝ) / 2 + 1 / 2 = 1 + 1 by norm_num,
        Gamma_add_one one_ne_zero, Gamma_one, mul_one]
    rw [hG32, hG2]
    have hpi_lt : π < 4 := Real.pi_lt_four
    have hsq_bound : Real.sqrt (((3 : ℕ) : ℝ) / 2) * Real.sqrt π ≤ 2 * Real.sqrt 2 := by
      have hl : Real.sqrt (((3 : ℕ) : ℝ) / 2) * Real.sqrt π = Real.sqrt (3 / 2 * π) := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hr : 2 * Real.sqrt 2 = Real.sqrt 8 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hl, hr]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    calc (1 / Real.sqrt 2) * Real.sqrt (((3 : ℕ) : ℝ) / 2) * ((1 / 2 : ℝ) * Real.sqrt π)
        = (Real.sqrt (((3 : ℕ) : ℝ) / 2) * Real.sqrt π) / (2 * Real.sqrt 2) := by
          field_simp <;> (ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num)
      _ ≤ (2 * Real.sqrt 2) / (2 * Real.sqrt 2) := by gcongr
      _ = 1 := div_self (by positivity)
  | n + 4, _ => by
    have hd2 : 2 ≤ n + 2 := by omega
    have ih := gamma_half_step_lower (n + 2) hd2
    have hshift : (((n + 4 : ℕ) : ℝ) / 2) = (((n + 2 : ℕ) : ℝ) / 2) + 1 := by push_cast; ring
    have hd_pos : (0 : ℝ) < (((n + 2 : ℕ) : ℝ) / 2) := by positivity
    rw [hshift, show (((n + 2 : ℕ) : ℝ) / 2) + 1 + 1 / 2 = ((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) + 1 by ring,
      Gamma_add_one (by positivity), Gamma_add_one (by positivity)]
    have hsq_step : Real.sqrt ((((n + 2 : ℕ) : ℝ) / 2) + 1) * (((n + 2 : ℕ) : ℝ) / 2) ≤
        ((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) * Real.sqrt (((n + 2 : ℕ) : ℝ) / 2) := by
      have hsq : ((((n + 2 : ℕ) : ℝ) / 2) + 1) * (((n + 2 : ℕ) : ℝ) / 2) ^ 2 ≤
          ((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) ^ 2 * (((n + 2 : ℕ) : ℝ) / 2) := by
        nlinarith [hd_pos]
      have h1 : Real.sqrt (((((n + 2 : ℕ) : ℝ) / 2) + 1) * (((n + 2 : ℕ) : ℝ) / 2) ^ 2) ≤
          Real.sqrt (((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) ^ 2 * (((n + 2 : ℕ) : ℝ) / 2)) :=
        Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h1
      exact h1
    have hG_pos : 0 < Gamma (((n + 2 : ℕ) : ℝ) / 2) := Gamma_pos_of_pos hd_pos
    have hsq2_pos : 0 < 1 / Real.sqrt 2 := by positivity
    calc (1 / Real.sqrt 2) * Real.sqrt ((((n + 2 : ℕ) : ℝ) / 2) + 1) *
            ((((n + 2 : ℕ) : ℝ) / 2) * Gamma (((n + 2 : ℕ) : ℝ) / 2))
        = (1 / Real.sqrt 2) *
            (Real.sqrt ((((n + 2 : ℕ) : ℝ) / 2) + 1) * (((n + 2 : ℕ) : ℝ) / 2)) *
            Gamma (((n + 2 : ℕ) : ℝ) / 2) := by ring
      _ ≤ (1 / Real.sqrt 2) *
            (((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) * Real.sqrt (((n + 2 : ℕ) : ℝ) / 2)) *
            Gamma (((n + 2 : ℕ) : ℝ) / 2) := by gcongr
      _ = ((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) *
            ((1 / Real.sqrt 2) * Real.sqrt (((n + 2 : ℕ) : ℝ) / 2) *
              Gamma (((n + 2 : ℕ) : ℝ) / 2)) := by ring
      _ ≤ ((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) * Gamma ((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) := by
          gcongr

/-- Unconditional uniform lower bound for all $k \ge 1$ and $d \ge 2$:
there exists $\alpha_k > 0$ (independent of $d$) such that
$$D_{d,k} \ge \alpha_k d^{k/2 - 1}.$$ -/
theorem weakLowerBound_ge_const_mul_rpow (k : ℕ) (hk : 1 ≤ k) :
    ∃ α > 0, ∀ d : ℕ, 2 ≤ d → α * (d : ℝ) ^ ((k : ℝ) / 2 - 1) ≤ weakLowerBound d k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- k = m + m = 2*m
    have hm : 1 ≤ m := by omega
    refine ⟨2 ^ (1 - (m : ℤ)) / Gamma (m : ℝ), by
      have := Gamma_pos_of_pos (show (0 : ℝ) < m by positivity)
      positivity, ?_⟩
    intro d hd
    have h := weakLowerBound_even_ge (d := d) (m := m) (by omega) hm
    rw [show m + m = 2 * m by ring]
    simpa [show ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring] using h
  · -- k = 2*m + 1
    refine ⟨(1 / Real.sqrt 2) * 2 ^ (1 - ((2 * m + 1 : ℕ) : ℝ) / 2) /
      Gamma (((2 * m + 1 : ℕ) : ℝ) / 2), by
      have := Gamma_pos_of_pos (show (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) / 2 by positivity)
      positivity, ?_⟩
    intro d hd
    exact weakLowerBound_odd_ge (by omega) (by positivity) (gamma_half_step_lower d hd)

end R356

end

/-! ## R356.ActualRieszKernel -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2000000

def polyVector {d:ℕ} {ι:Type*} [Fintype ι] (P:ι→Space d→ℝ) (x:Space d):EuclideanSpace ℝ ι:=
  (WithLp.equiv 2 (ι→ℝ)).symm (fun i=>P i x)

lemma polyVector_apply {d:ℕ} {ι:Type*} [Fintype ι] (P:ι→Space d→ℝ) (x:Space d) (i:ι):
    polyVector P x i=P i x:=rfl

lemma polyVector_continuous {d:ℕ} {ι:Type*} [Fintype ι] {P:ι→Space d→ℝ} (hP:∀ i,Continuous (P i)):
    Continuous (polyVector P):=by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)).symm.continuous.comp (continuous_pi hP)

lemma polyVector_scale {d k:ℕ} {ι:Type*} [Fintype ι] {P:ι→Space d→ℝ} (hP:∀ i,SphereHom k (P i))
    {r:ℝ} (hr:0<r) (x:Space d):polyVector P (r • x)=r^k • polyVector P x:=by
  apply PiLp.ext;intro i
  exact (hP i).scale r hr x

def higherKernel {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (x:Space d):EuclideanSpace ℝ ι:=
  (R356.kernelConst d k / ‖x‖^(d+k)) • polyVector P x

lemma higherKernel_apply {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (x:Space d) (i:ι):
    higherKernel k P x i=R356.kernelConst d k*P i x/‖x‖^(d+k):=by
  unfold higherKernel
  change R356.kernelConst d k/‖x‖^(d+k)*P i x=_
  ring

lemma higherKernel_measurable {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) {P:ι→Space d→ℝ}
    (hP:∀ i,Continuous (P i)):Measurable (higherKernel k P):=
  ((measurable_const.div (continuous_norm.pow _).measurable).smul (polyVector_continuous hP).measurable)

lemma higherKernel_continuousAt {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) {P:ι→Space d→ℝ}
    (hP:∀ i,Continuous (P i)) {x:Space d} (hx:x≠0):
    ContinuousAt (higherKernel k P) x:=
  (continuousAt_const.div (continuous_norm.pow _).continuousAt (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).smul
    (polyVector_continuous hP).continuousAt

lemma higherKernel_norm_polar {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0<d) (hk:0<k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHom k (P i)) {r:ℝ} (hr:0<r) (u:UnitSphere d):
    ‖higherKernel k P (r • u.1)‖=R356.kernelConst d k*‖polyVector P u.1‖/r^d:=by
  unfold higherKernel
  rw [norm_smul,polyVector_scale hP hr,norm_smul,norm_smul,sphere_unit_norm]
  simp only [Real.norm_eq_abs,abs_of_pos hr,mul_one]
  rw [abs_of_nonneg (div_nonneg (R356.kernelConst_pos hd hk).le (pow_nonneg hr.le _)),
    abs_of_nonneg (pow_nonneg hr.le _),pow_add]
  field_simp [hr.ne'] <;> ring

lemma actual_area_eq_constant {d:ℕ} (hd:0<d):R248.Actual.sphereArea d=R356.sphereArea d:=by
  unfold R356.sphereArea
  rw [sphereArea_gamma hd,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul Real.pi_pos.le]
  congr 2
  ring

lemma actual_kernel_const_area {d k:ℕ} (hd:0<d) (hk:0<k):
    R356.kernelConst d k*R248.Actual.sphereArea d/d=R356.weakLowerBound d k:=by
  rw [actual_area_eq_constant hd,R356.kernelConst_mul_sphereArea_div_d hd hk]

lemma actual_normalized_vector_norm {d k:ℕ} [Fact (0<d)] (hd:2≤d) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d):
    ‖polyVector (harmY b) u.1‖=1:=by
  rw [EuclideanSpace.norm_eq]
  simp_rw [polyVector_apply,Real.norm_eq_abs,sq_abs,harmY_addition hd b u,Real.sqrt_one]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R356.Actual

end

/-! ## R356.ActualTimeKernel -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2800000

def timeWeight (d k:ℕ) (t:ℝ):ℝ:=t^(((d:ℝ)+(k:ℝ))/2-1)/(Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2))

def timeGaussian {d:ℕ} (f:Space d→ℝ) (t:ℝ) (x:Space d):ℂ:=
  (f x:ℂ)*Complex.exp (-(t:ℂ)*(‖x‖:ℂ)^2)

def timeCore {d:ℕ} (k:ℕ) (f:Space d→ℝ) (t:ℝ) (x:Space d):ℂ:=
  (timeWeight d k t:ℂ)*timeGaussian f t x

def timeKernel {d:ℕ} (k:ℕ) (f:Space d→ℝ) (n:ℕ) (x:Space d):ℂ:=
  ∫ t in timeCut n,timeCore k f t x

lemma timeWeight_nonneg {d k:ℕ} (hk:0<k) {t:ℝ} (ht:0<t):
    0≤timeWeight d k t:=by
  unfold timeWeight
  positivity

lemma timeWeight_int (d k n:ℕ):IntegrableOn (timeWeight d k) (timeCut n):=by
  apply ContinuousOn.integrableOn_compact (isCompact_Icc)
  unfold timeWeight
  exact (continuous_id.continuousOn.rpow_const (fun t ht=>Or.inl (timeCut_subset n ht).out.ne')).div_const _

lemma timeCore_continuous_measurable {d:ℕ} (k:ℕ) {f:Space d→ℝ} (hf:Continuous f):
    Measurable (fun p:ℝ×Space d=>timeCore k f p.1 p.2):=by
  unfold timeCore timeGaussian timeWeight
  have hT:Measurable (fun t:ℝ=>t^(((d:ℝ)+(k:ℝ))/2-1)/(Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2))):= (measurable_id.pow_const _).div measurable_const
  exact ((Complex.continuous_ofReal.measurable.comp (hT.comp measurable_fst)).mul
    ((Complex.continuous_ofReal.measurable.comp (hf.measurable.comp measurable_snd)).mul (by fun_prop)))

theorem timeCore_product_integrable {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom k f) (n:ℕ):
    Integrable (fun p:ℝ×Space d=>timeCore k f p.1 p.2) ((volume.restrict (timeCut n)).prod volume):=by
  let a:ℝ:=1/((n:ℝ)+1)
  have ha:0<a:=by unfold a;positivity
  let H:=fun x:Space d=>Real.exp (-a*‖x‖^2)*|f x|
  have hH:Integrable H:=by
    have h:=shifted_gaussian_integrable hd hf 0 ha
    simp only [zero_add] at h
    apply h.norm.congr
    exact Eventually.of_forall (fun x=>by change ‖Real.exp (-a*‖x‖^2)*f x‖=H x;unfold H;rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)])
  have hI:Integrable (fun p:ℝ×Space d=>‖timeWeight d k p.1‖*H p.2) ((volume.restrict (timeCut n)).prod volume):=
    (timeWeight_int d k n).norm.mul_prod hH
  refine hI.mono' (timeCore_continuous_measurable k hf.smooth.continuous).aestronglyMeasurable ?_
  have hA:∀ᵐ p:ℝ×Space d ∂((volume.restrict (timeCut n)).prod volume),p.1∈timeCut n:=by
    rw [Measure.ae_prod_iff_ae_ae (show MeasurableSet {p:ℝ×Space d|p.1∈timeCut n} from measurable_fst (timeCut_measurable n))]
    filter_upwards [ae_restrict_mem (timeCut_measurable n)] with t ht
    exact Eventually.of_forall (fun _=>ht)
  filter_upwards [hA] with p hp
  have ht:a≤p.1:=hp.1
  unfold timeCore timeGaussian H
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  have he: (-(p.1:ℂ)*(‖p.2‖:ℂ)^2).re= -p.1*‖p.2‖^2:=by
    rw [show -(p.1:ℂ)*(‖p.2‖:ℂ)^2=(((-p.1)*‖p.2‖^2:ℝ):ℂ) by push_cast;ring,Complex.ofReal_re]
  rw [he]
  have hE:Real.exp (-p.1*‖p.2‖^2)≤Real.exp (-a*‖p.2‖^2):=by
    rw [Real.exp_le_exp];nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg ‖p.2‖)]
  calc
    _≤|timeWeight d k p.1| * (|f p.2| * Real.exp (-a*‖p.2‖^2)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (abs_nonneg _)) (abs_nonneg _)
    _=_:=by ring

lemma timeKernel_integrable {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom k f) (n:ℕ):
    Integrable (timeKernel k f n):=(timeCore_product_integrable hd hf n).integral_prod_right

/-- Fubini on actual compact positive time cutoffs of the harmonic kernel. -/
theorem timeKernel_fourier_integral {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHarmonic k f) (n:ℕ)
    (w:Space d):
    𝓕 (timeKernel k f n) w =
      ∫ t in timeCut n,(timeWeight d k t:ℂ)*𝓕 (timeGaussian f t) w:=by
  let phase:=fun x:Space d=>Complex.exp (↑(-2*Real.pi*⟪x,w⟫_ℝ)*Complex.I)
  have hPhase:Continuous phase:=by unfold phase;fun_prop
  have hPN (x:Space d):‖phase x‖=1:=by
    unfold phase
    rw [Complex.norm_exp]
    simp
  have hI:Integrable (fun p:ℝ×Space d=>phase p.2*timeCore k f p.1 p.2) ((volume.restrict (timeCut n)).prod volume):=by
    refine (timeCore_product_integrable hd hf.1 n).norm.mono'
      ((hPhase.measurable.comp measurable_snd).mul (timeCore_continuous_measurable k hf.1.smooth.continuous)).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun p=>by rw [norm_mul,hPN,one_mul])
  rw [Real.fourier_eq']
  have hL:(∫ x:Space d,Complex.exp (↑(-2*Real.pi*⟪x,w⟫_ℝ)*Complex.I) • timeKernel k f n x)=
      ∫ x:Space d,∫ t in timeCut n,phase x*timeCore k f t x:=by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change phase x*(∫ t in timeCut n,timeCore k f t x)=(∫ t in timeCut n,phase x*timeCore k f t x)
    rw [integral_const_mul]
  rw [hL,←integral_prod_symm _ hI,integral_prod _ hI]
  apply setIntegral_congr_fun (timeCut_measurable n)
  intro t ht
  change (∫ x:Space d,phase x*timeCore k f t x)=(timeWeight d k t:ℂ)*𝓕 (timeGaussian f t) w
  rw [Real.fourier_eq']
  change (∫ x:Space d,phase x*((timeWeight d k t:ℂ)*timeGaussian f t x))=
    (timeWeight d k t:ℂ)*(∫ x:Space d,phase x*timeGaussian f t x)
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun _=>by ring)

end
end R356.Actual

end

/-! ## R356.ActualTimeFactor -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2400000

def kernelScalar {d:ℕ} (k:ℕ) (f:Space d→ℝ) (x:Space d):ℂ:=
  (R356.kernelConst d k*f x/‖x‖^(d+k):ℝ)

def timeReal {d:ℕ} (k:ℕ) (f:Space d→ℝ) (n:ℕ) (x:Space d):ℝ:=
  (f x)/(Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2))*
    (∫ t in timeCut n,t^(((d:ℝ)+k)/2-1)*Real.exp (-‖x‖^2*t))

lemma timeKernel_real {d:ℕ} (k:ℕ) (f:Space d→ℝ) (n:ℕ) (x:Space d):
    timeKernel k f n x=(timeReal k f n x:ℂ):=by
  unfold timeKernel timeReal
  rw [←integral_const_mul]
  have he:(fun t:ℝ=>timeCore k f t x)=fun t=>((f x/(Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2))*
      (t^(((d:ℝ)+k)/2-1)*Real.exp (-‖x‖^2*t)) :ℝ):ℂ):=by
    funext t
    unfold timeCore timeWeight timeGaussian
    push_cast
    rw [show -(t:ℂ)*(‖x‖:ℂ)^2= -((‖x‖:ℂ)^2)*(t:ℂ) by ring]
    ring
  rw [he,integral_complex_ofReal]

lemma harmonic_zero_at_origin {d k:ℕ} (hk:0<k) {f:Space d→ℝ} (hf:SphereHom k f):f 0=0:=by
  have H:=hf.scale 2 (by norm_num) 0
  rw [smul_zero] at H
  have h:1<(2:ℝ)^k:=one_lt_pow₀ (by norm_num) hk.ne'
  nlinarith

lemma timeKernel_full_eq {d k:ℕ} (hd:0<d) (hk:0<k) (f:Space d→ℝ) {x:Space d} (hx:x≠0):
    ((f x)/(Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2)) *
      (∫ t in Ioi (0:ℝ),t^(((d:ℝ)+k)/2-1)*Real.exp (-‖x‖^2*t)):ℝ)=
      R356.kernelConst d k*f x/‖x‖^(d+k):=by
  have hR:0<‖x‖:=norm_pos_iff.mpr hx
  rw [gamma_kernel_integral (a:=((d:ℝ)+k)/2) (q:=‖x‖^2) (by positivity) (by positivity)]
  unfold R356.kernelConst
  rw [←Real.rpow_natCast,←Real.rpow_mul hR.le]
  push_cast
  rw [show (2:ℝ)*(-(((d:ℝ)+k)/2))= -((d:ℝ)+k) by ring,
    Real.rpow_neg hR.le,←Nat.cast_add,Real.rpow_natCast]
  push_cast
  ring

theorem timeKernel_tendsto {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHom k f) (x:Space d):
    Tendsto (fun n=>timeKernel k f n x) atTop (𝓝 (kernelScalar k f x)):=by
  by_cases hx:x=0
  · subst x
    simp_rw [timeKernel_real,timeReal,harmonic_zero_at_origin hk hf,zero_div,zero_mul,Complex.ofReal_zero]
    simpa [kernelScalar,harmonic_zero_at_origin hk hf] using (tendsto_const_nhds : Tendsto (fun _:ℕ=>(0:ℂ)) atTop (𝓝 0))
  · simp_rw [timeKernel_real,timeReal]
    have h:=timeCut_tendsto_integral (gamma_kernel_integrable (a:=((d:ℝ)+k)/2) (q:=‖x‖^2) (by positivity) (pow_pos (norm_pos_iff.mpr hx) 2))
    have hT:=h.const_mul (f x/(Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2)))
    rw [timeKernel_full_eq hd hk f hx] at hT
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hT

theorem timeKernel_norm_le {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHom k f)
    (n:ℕ) (x:Space d):‖timeKernel k f n x‖≤‖kernelScalar k f x‖:=by
  rw [timeKernel_real,Complex.norm_real,Real.norm_eq_abs]
  by_cases hx:x=0
  · subst x
    simp [timeReal,kernelScalar,harmonic_zero_at_origin hk hf]
  have hR:0<‖x‖:=norm_pos_iff.mpr hx
  have hI:=gamma_kernel_integrable (a:=((d:ℝ)+k)/2) (q:=‖x‖^2) (by positivity) (by positivity)
  have hN:∀ t∈Ioi (0:ℝ),0≤t^(((d:ℝ)+k)/2-1)*Real.exp (-‖x‖^2*t):=by
    intro t ht;exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  have hCut:0≤∫ t in timeCut n,t^(((d:ℝ)+k)/2-1)*Real.exp (-‖x‖^2*t):=
    setIntegral_nonneg (timeCut_measurable n) (fun t ht=>hN t (timeCut_subset n ht))
  have hFull:0≤∫ t in Ioi (0:ℝ),t^(((d:ℝ)+k)/2-1)*Real.exp (-‖x‖^2*t):=
    setIntegral_nonneg measurableSet_Ioi hN
  have hLe:=setIntegral_mono_set hI (ae_restrict_of_forall_mem measurableSet_Ioi hN)
    (Eventually.of_forall (timeCut_subset n))
  rw [kernelScalar,Complex.norm_real,Real.norm_eq_abs,←timeKernel_full_eq hd hk f hx,timeReal,abs_mul,abs_mul,
    abs_of_nonneg hCut,abs_of_nonneg hFull]
  exact mul_le_mul_of_nonneg_left hLe (abs_nonneg _)

end
end R356.Actual

end

/-! ## R356.ActualTimeMultiplier -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2500000

def harmonicMultiplier {d:ℕ} (k:ℕ) (f:Space d→ℝ) (x:Space d):ℂ:=
  (-Complex.I)^k*(f x/‖x‖^k:ℝ)

def multiplierTimeReal {d:ℕ} (k:ℕ) (w:Space d) (n:ℕ):ℝ:=
  Real.pi^k/Real.Gamma ((k:ℝ)/2)*
    (∫ t in timeCut n,t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t))

lemma timeWeight_algebra (d k:ℕ) (hk:0<k) {t:ℝ} (ht:0<t):
    (timeWeight d k t:ℂ)*((Real.pi/t)^((d:ℝ)/2):ℝ)*(-Complex.I*Real.pi/(t:ℂ))^k=
    (-Complex.I)^k*(((Real.pi^k/Real.Gamma ((k:ℝ)/2))*t^(-(k:ℝ)/2-1):ℝ):ℂ) :=by
  have hp:0<Real.pi:=Real.pi_pos
  have htC:(t:ℂ)≠0:=by exact_mod_cast ht.ne'
  rw [show -Complex.I*Real.pi/(t:ℂ)=(-Complex.I)*((Real.pi/t:ℝ):ℂ) by push_cast;ring,mul_pow]
  rw [←mul_assoc]
  have he:timeWeight d k t*(Real.pi/t)^((d:ℝ)/2)*(Real.pi/t)^k=
      Real.pi^k/Real.Gamma ((k:ℝ)/2)*t^(-(k:ℝ)/2-1):=by
    unfold timeWeight
    rw [Real.div_rpow hp.le ht.le,div_pow,←Real.rpow_natCast t k]
    have hA:t^(((d:ℝ)+(k:ℝ))/2-1)/(t^((d:ℝ)/2)*t^(k:ℝ))=
        t^(-(k:ℝ)/2-1):=by
      rw [←Real.rpow_add ht,←Real.rpow_sub ht]
      congr 1;ring
    have hpD:Real.pi^((d:ℝ)/2)≠0:=(Real.rpow_pos_of_pos hp _).ne'
    have htD:t^((d:ℝ)/2)≠0:=(Real.rpow_pos_of_pos ht _).ne'
    have htK:t^(k:ℝ)≠0:=(Real.rpow_pos_of_pos ht _).ne'
    calc
      _=Real.pi^k/Real.Gamma ((k:ℝ)/2)*(t^(((d:ℝ)+(k:ℝ))/2-1)/(t^((d:ℝ)/2)*t^(k:ℝ))):=by
        field_simp [hpD,htD,htK,(Real.Gamma_pos_of_pos (by positivity : 0<(k:ℝ)/2)).ne'] <;> ring
      _=_:=by rw [hA]
  calc
    _=(-Complex.I)^k*((timeWeight d k t*(Real.pi/t)^((d:ℝ)/2)*(Real.pi/t)^k:ℝ):ℂ):=by
      push_cast;ring
    _=_:=by rw [he]

theorem timeKernel_fourier_factor {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f) (n:ℕ)
    (w:Space d):
    𝓕 (timeKernel k f n) w=(-Complex.I)^k*(f w:ℂ)*(multiplierTimeReal k w n:ℂ):=by
  rw [timeKernel_fourier_integral hd hf n]
  have hFn:(∫ t in timeCut n,(timeWeight d k t:ℂ)*𝓕 (timeGaussian f t) w)=
      ∫ t in timeCut n,((-Complex.I)^k*(f w:ℂ))*
      (((Real.pi^k/Real.Gamma ((k:ℝ)/2))*t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t):ℝ):ℂ):=by
    apply setIntegral_congr_fun (timeCut_measurable n)
    intro t ht
    have ht':0<t:=timeCut_subset n ht
    change (timeWeight d k t:ℂ)*𝓕 (timeGaussian f t) w=_
    unfold timeGaussian
    rw [harmonic_gaussian_fourier hd hf ht']
    have h:=timeWeight_algebra d k hk ht'
    rw [←mul_assoc,←mul_assoc,←mul_assoc,h]
    push_cast
    ring
  rw [hFn,integral_const_mul,integral_complex_ofReal,multiplierTimeReal,←integral_const_mul]
  congr 1
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  exact Eventually.of_forall (fun _=>by ring)

lemma multiplier_full {d k:ℕ} (hk:0<k) {w:Space d} (hw:w≠0):
    Real.pi^k/Real.Gamma ((k:ℝ)/2)*
      (∫ t in Ioi (0:ℝ),t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t))=
      (‖w‖^k)⁻¹:=by
  have hR:0<‖w‖:=norm_pos_iff.mpr hw
  have hP:=Real.pi_pos
  rw [show (fun t:ℝ=>t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t))=
      (fun t=>t^(-((k:ℝ)/2)-1)*Real.exp (-(Real.pi^2*‖w‖^2)/t)) by funext t;ring_nf,
    reciprocal_gamma_integral (a:=(k:ℝ)/2) (q:=Real.pi^2*‖w‖^2) (by positivity) (by positivity)]
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast Real.pi 2,←Real.rpow_natCast ‖w‖ 2,
    ←Real.rpow_mul hP.le,←Real.rpow_mul hR.le]
  push_cast
  rw [show (2:ℝ)*(-((k:ℝ)/2))=-(k:ℝ) by ring,
    Real.rpow_neg hP.le,Real.rpow_neg hR.le,Real.rpow_natCast,Real.rpow_natCast]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0<(k:ℝ)/2)).ne',hP.ne',hR.ne']

/-- Actual convergence of the Fourier transforms of the genuine time cutoffs
to the standard higher Riesz multiplier on every nonzero frequency. -/
theorem timeKernel_fourier_tendsto {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    (w:Space d):
    Tendsto (fun n=>𝓕 (timeKernel k f n) w) atTop (𝓝 (harmonicMultiplier k f w)):=by
  simp_rw [timeKernel_fourier_factor hd hk hf]
  by_cases hw:w=0
  · subst w
    simp only [harmonic_zero_at_origin hk hf.1,Complex.ofReal_zero,mul_zero]
    simpa [harmonicMultiplier,harmonic_zero_at_origin hk hf.1] using (tendsto_const_nhds : Tendsto (fun _:ℕ=>(0:ℂ)) atTop (𝓝 0))
  have hR:0<‖w‖:=norm_pos_iff.mpr hw
  have hI:IntegrableOn (fun t:ℝ=>t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t)) (Ioi 0):=by
    convert reciprocal_gamma_integrable (a:=(k:ℝ)/2) (q:=Real.pi^2*‖w‖^2) (by positivity) (by positivity) using 1
    funext t;ring_nf
  have hT: Tendsto (multiplierTimeReal k w) atTop (𝓝 ((‖w‖^k)⁻¹)):=by
    unfold multiplierTimeReal
    rw [←multiplier_full hk hw]
    exact (timeCut_tendsto_integral hI).const_mul _
  have hC:=Complex.continuous_ofReal.continuousAt.tendsto.comp hT
  have hL:=hC.const_mul ((-Complex.I)^k*(f w:ℂ))
  unfold harmonicMultiplier
  have he : (-Complex.I)^k*(f w/‖w‖^k:ℝ) =
      (-Complex.I)^k*(f w:ℂ)*(((‖w‖^k)⁻¹:ℝ):ℂ) := by
    rw [div_eq_mul_inv,Complex.ofReal_mul]
    ring
  rw [he]
  simpa only [Function.comp_def] using hL

theorem timeKernel_fourier_norm_le {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    (n:ℕ) (w:Space d):‖𝓕 (timeKernel k f n) w‖≤‖harmonicMultiplier k f w‖:=by
  rw [timeKernel_fourier_factor hd hk hf]
  by_cases hw:w=0
  · subst w
    simp [harmonicMultiplier,harmonic_zero_at_origin hk hf.1]
  have hR:0<‖w‖:=norm_pos_iff.mpr hw
  have hI:IntegrableOn (fun t:ℝ=>t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t)) (Ioi 0):=by
    convert reciprocal_gamma_integrable (a:=(k:ℝ)/2) (q:=Real.pi^2*‖w‖^2) (by positivity) (by positivity) using 1
    funext t;ring_nf
  have hN:∀ t∈Ioi (0:ℝ),0≤t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t):=by
    intro t ht;exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  have hCut:0 ≤ multiplierTimeReal k w n:=by
    unfold multiplierTimeReal
    exact mul_nonneg (by positivity) (setIntegral_nonneg (timeCut_measurable n) (fun t ht=>hN t (timeCut_subset n ht)))
  have hLe:multiplierTimeReal k w n ≤ (‖w‖^k)⁻¹:=by
    unfold multiplierTimeReal
    rw [←multiplier_full hk hw]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hI (ae_restrict_of_forall_mem measurableSet_Ioi hN)
      (Eventually.of_forall (timeCut_subset n))) (by positivity)
  unfold harmonicMultiplier
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_nonneg hCut,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),div_eq_mul_inv]
  rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))]
  exact mul_le_mul_of_nonneg_left hLe (abs_nonneg _)

end
end R356.Actual

end

/-! ## R356.ActualPVRadial -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2100000

lemma harmonic_sphere_mean_zero {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f):
    ∫ u:UnitSphere d,f u.1 ∂sphereSurface d=0:=by
  rw [sphereSurface_integral_eq hd]
  have h:=harmonic_mean_value hd hf 0 (r:=1) zero_le_one
  simp only [sphereMean,one_smul,zero_add,harmonic_zero_at_origin hk hf.1] at h
  rw [h,mul_zero]

theorem harmonic_radial_cancel {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    (g:ℝ→ℝ) (hI:Integrable (fun x:Space d=>g ‖x‖*f x)):
    (∫ x:Space d,g ‖x‖*f x)=0:=by
  rw [sphere_polar_integral_radial_first hd hI]
  have hInt:(∫ r in Ioi (0:ℝ),r^(d-1)*(∫ u:UnitSphere d,g ‖r • u.1‖*f (r • u.1) ∂sphereSurface d))=
      ∫ r in Ioi (0:ℝ),(0:ℝ):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr':0<r:=hr
    change r^(d-1)*(∫ u:UnitSphere d,g ‖r • u.1‖*f (r • u.1) ∂sphereSurface d)=0
    simp only [norm_smul,sphere_unit_norm,mul_one,Real.norm_eq_abs,abs_of_pos hr',hf.1.scale r hr',←mul_assoc,integral_const_mul]
    rw [harmonic_sphere_mean_zero hd hk hf,mul_zero]
  rw [hInt,integral_zero]

lemma kernelScalar_measurable {d:ℕ} (k:ℕ) {f:Space d→ℝ} (hf:Continuous f):
    Measurable (kernelScalar k f):=by
  unfold kernelScalar
  exact Complex.continuous_ofReal.measurable.comp ((measurable_const.mul hf.measurable).div (continuous_norm.pow _).measurable)

lemma timeKernel_measurable {d:ℕ} (k:ℕ) {f:Space d→ℝ} (hf:Continuous f) (n:ℕ):
    Measurable (timeKernel k f n):=
  ((timeCore_continuous_measurable k hf).stronglyMeasurable.integral_prod_left').measurable

lemma kernelScalar_bound {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHom k f):
    ∃ C>0,∀ x:Space d,‖kernelScalar k f x‖≤C/‖x‖^d:=by
  obtain ⟨C,hC,hB⟩:=hom_global_bound hd hf
  refine ⟨R356.kernelConst d k*C,mul_pos (R356.kernelConst_pos hd hk) hC,?_⟩
  intro x
  unfold kernelScalar
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (R356.kernelConst_pos hd hk),
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  by_cases hx:x=0
  · subst x
    simp [zero_pow hd.ne',zero_pow (by omega : d+k≠0)]
  · have hR:0<‖x‖:=norm_pos_iff.mpr hx
    calc
      _≤R356.kernelConst d k*(C*‖x‖^k)/‖x‖^(d+k):=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB x) (R356.kernelConst_pos hd hk).le) (by positivity)
      _=_:=by rw [pow_add];field_simp [hR.ne'] <;> ring

lemma radial_near_integrable {d:ℕ} (hd:0<d):
    Integrable (fun x:Space d=>(Ioc (0:ℝ) 1).indicator (fun r=>r^(-((d-1:ℕ):ℝ))) ‖x‖):=by
  let g:ℝ→ℝ:=(Ioc (0:ℝ) 1).indicator (fun r=>r^(-((d-1:ℕ):ℝ)))
  apply radial_integrable hd (g:=g) ((measurable_id.pow_const _).indicator measurableSet_Ioc)
  have hI:IntegrableOn ((Ioc (0:ℝ) 1).indicator (fun _=> (1:ℝ))) (Ioi 0):=by
    rw [←integrable_indicator_iff measurableSet_Ioi,indicator_indicator,inter_eq_right.mpr Ioc_subset_Ioi_self,
      integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (measure_Ioc_lt_top.ne)
  apply hI.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  by_cases h:r∈Ioc (0:ℝ) 1
  · simp only [g,indicator_of_mem h]
    rw [←Real.rpow_natCast,←Real.rpow_add hr,add_neg_cancel,Real.rpow_zero]
  · simp [g,indicator_of_notMem h]

lemma truncated_kernel_integrable {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHom k f)
    {ε:ℝ} (hε:0<ε):
    IntegrableOn (kernelScalar k f) {x:Space d|ε<‖x‖ ∧ ‖x‖≤1}:=by
  obtain ⟨C,hC,hB⟩:=kernelScalar_bound hd hk hf
  let S: Set (Space d):={x|ε<‖x‖ ∧ ‖x‖≤1}
  have hSM:MeasurableSet S:=(measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hI:IntegrableOn (fun _ :Space d=>C/ε^d) S:=
    integrableOn_const ((measure_mono (show S⊆closedBall 0 1 from fun _ hx=>by simpa [mem_closedBall,dist_zero_right] using hx.2)).trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne
  apply hI.mono' (kernelScalar_measurable k hf.smooth.continuous).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hSM] with x hx
  exact (hB x).trans (div_le_div_of_nonneg_left hC.le (pow_pos hε _) (pow_le_pow_left₀ hε.le hx.1.le _))

/-- Actual shell cancellation of the singular kernel with positive inner radius. -/
theorem truncated_kernel_cancel {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    {ε:ℝ} (hε:0<ε):
    ∫ x in {x:Space d|ε<‖x‖ ∧ ‖x‖≤1},kernelScalar k f x=0:=by
  let S:Set (Space d):={x|ε<‖x‖ ∧ ‖x‖≤1}
  have hSM:MeasurableSet S:=(measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  let g:ℝ→ℝ:=(Ioc ε 1).indicator (fun r=>R356.kernelConst d k/r^(d+k))
  have he:S.indicator (kernelScalar k f) =fun x:Space d=>((g ‖x‖*f x:ℝ):ℂ):=by
    funext x
    by_cases hx:x∈S
    · have h:‖x‖∈Ioc ε 1:=hx
      rw [indicator_of_mem hx,kernelScalar]
      simp only [g,indicator_of_mem h]
      congr 1
      ring
    · have h:‖x‖∉Ioc ε 1:=hx
      simp [hx,g,h]
  have hI:Integrable (S.indicator (kernelScalar k f)):=(integrable_indicator_iff hSM).mpr (truncated_kernel_integrable hd hk hf.1 hε)
  have hR:Integrable (fun x:Space d=>g ‖x‖*f x):=by
    have H:=Complex.reCLM.integrable_comp hI
    rw [he] at H
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using H
  rw [←integral_indicator hSM,he,integral_complex_ofReal,harmonic_radial_cancel hd hk hf g hR,Complex.ofReal_zero]

lemma timeKernel_cancel {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f) (n:ℕ):
    ∫ x in closedBall (0:Space d) 1,timeKernel k f n x=0:=by
  let S:=closedBall (0:Space d) 1
  let g:ℝ→ℝ:=(Iic (1:ℝ)).indicator (fun r=>
    (Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2))⁻¹*
      ∫ t in timeCut n,t^(((d:ℝ)+k)/2-1)*Real.exp (-r^2*t))
  have he:S.indicator (timeKernel k f n)=fun x=>((g ‖x‖*f x:ℝ):ℂ):=by
    funext x
    by_cases hx:x∈S
    · have h:‖x‖∈Iic (1:ℝ):=by simpa [S,mem_closedBall,dist_zero_right] using hx
      rw [indicator_of_mem hx,timeKernel_real]
      simp only [timeReal,g,indicator_of_mem h]
      congr 1;ring
    · have h:‖x‖∉Iic (1:ℝ):=by simpa [S,mem_closedBall,dist_zero_right] using hx
      simp [hx,g,h]
  have hI:Integrable (S.indicator (timeKernel k f n)):=(timeKernel_integrable hd hf.1 n).indicator measurableSet_closedBall
  have hR:Integrable (fun x:Space d=>g ‖x‖*f x):=by
    have H:=Complex.reCLM.integrable_comp hI
    rw [he] at H
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using H
  change (∫ x in S,timeKernel k f n x)=0
  rw [←integral_indicator measurableSet_closedBall,he,integral_complex_ofReal,harmonic_radial_cancel hd hk hf g hR,Complex.ofReal_zero]

end
end R356.Actual

end

/-! ## R356.ActualPVIntegrable -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2700000

def pvSub {d:ℕ} (f:Space d→ℂ) (x z:Space d):ℂ:=
  f (x-z)-(closedBall (0:Space d) 1).indicator (fun _=>f x) z

lemma pvSub_measurable {d:ℕ} {f:Space d→ℂ} (hf:Continuous f) (x:Space d):
    Measurable (pvSub f x):=
  (hf.measurable.comp (measurable_const.sub measurable_id)).sub
    (measurable_const.indicator measurableSet_closedBall)

lemma local_difference_bound {d:ℕ} {f:Space d→ℂ} (hf:ContDiff ℝ 1 f) (x:Space d):
    ∃ D>0,∀ z:Space d,‖z‖≤1→‖f (x-z)-f x‖≤D*‖z‖:=by
  have hDiff:Continuous (fderiv ℝ f):=hf.continuous_fderiv (by norm_num)
  obtain ⟨D,hD⟩:=(isCompact_closedBall x 1).exists_bound_of_continuousOn hDiff.continuousOn
  refine ⟨max D 1,by positivity,?_⟩
  intro z hz
  have hX:x∈closedBall x (1:ℝ):=mem_closedBall_self zero_le_one
  have hY:x-z∈closedBall x (1:ℝ):=by simpa [mem_closedBall,dist_eq_norm] using hz
  have H:=Convex.norm_image_sub_le_of_norm_fderiv_le (C:=max D 1)
    (fun y _=>hf.differentiable (by norm_num) y) (fun y hy=>(hD y hy).trans (le_max_left _ _))
    (convex_closedBall x 1) hX hY
  simpa using H

lemma pvSub_dominating {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {f:Space d→ℂ} (hf:ContDiff ℝ 1 f) (hI:Integrable f) (x:Space d):
    ∃ B:Space d→ℝ,Integrable B ∧ ∀ z,‖kernelScalar k P z*pvSub f x z‖≤B z:=by
  obtain ⟨C,hC,hK⟩:=kernelScalar_bound hd hk hP
  obtain ⟨D,hD,hL⟩:=local_difference_bound hf x
  let N:=fun z:Space d=>(Ioc (0:ℝ) 1).indicator (fun r=>r^(-((d-1:ℕ):ℝ))) ‖z‖
  let B:=fun z:Space d=>C*D*N z+C*‖f (x-z)‖
  have hI':Integrable B:=((radial_near_integrable hd).const_mul (C*D)).add ((hI.norm.comp_sub_left x).const_mul C)
  refine ⟨B,hI',?_⟩
  intro z
  have hN:0≤N z:=by
    change 0 ≤ (Ioc (0:ℝ) 1).indicator (fun r : ℝ => r ^ (-((d-1:ℕ):ℝ))) ‖z‖
    apply indicator_nonneg
    intro r hr
    exact Real.rpow_nonneg hr.1.le _
  have hBn:0≤B z:=by unfold B;positivity
  by_cases hz:z=0
  · subst z
    simp [kernelScalar,zero_pow (by omega:d+k≠0),hBn]
  have hR:0<‖z‖:=norm_pos_iff.mpr hz
  rw [norm_mul]
  by_cases hZ:‖z‖≤1
  · have hMem:z∈closedBall (0:Space d) 1:=by simpa [mem_closedBall,dist_zero_right] using hZ
    have hNmem:‖z‖∈Ioc (0:ℝ) 1:=⟨hR,hZ⟩
    unfold pvSub B N
    rw [indicator_of_mem hMem,indicator_of_mem hNmem]
    calc
      _≤(C/‖z‖^d)*(D*‖z‖):=mul_le_mul (hK z) (hL z hZ) (norm_nonneg _) (by positivity)
      _=C*D*‖z‖^(-((d-1:ℕ):ℝ)):=by
        rw [Real.rpow_neg hR.le,Real.rpow_natCast]
        have hE:‖z‖^d=‖z‖^(d-1)*‖z‖:=(congrArg (fun j:ℕ=>‖z‖^j) (show d=d-1+1 by omega)).trans (pow_succ _ _)
        rw [hE];field_simp [hR.ne'] <;> ring
      _≤_:=le_add_of_nonneg_right (by positivity)
  · have hM:z∉closedBall (0:Space d) 1:=by simpa [mem_closedBall,dist_zero_right] using hZ
    unfold pvSub
    rw [indicator_of_notMem hM,sub_zero]
    have hPow:1≤‖z‖^d:=one_le_pow₀ (le_of_not_ge hZ)
    have hKC:‖kernelScalar k P z‖≤C:=(hK z).trans (div_le_self hC.le hPow)
    calc
      _≤C*‖f (x-z)‖:=mul_le_mul_of_nonneg_right hKC (norm_nonneg _)
      _≤B z:=le_add_of_nonneg_left (mul_nonneg (mul_nonneg hC.le hD.le) hN)

lemma pvSub_integrable {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {f:Space d→ℂ} (hf:ContDiff ℝ 1 f) (hI:Integrable f) (x:Space d):
    Integrable (fun z=>kernelScalar k P z*pvSub f x z):=by
  obtain ⟨B,hB,hBd⟩:=pvSub_dominating hd hk hP hf hI x
  exact hB.mono' ((kernelScalar_measurable k hP.smooth.continuous).mul (pvSub_measurable hf.continuous x)).aestronglyMeasurable
    (Eventually.of_forall hBd)

end
end R356.Actual

end

/-! ## R356.ActualPVLimit -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

def truncKernelScalar {d:ℕ} (k:ℕ) (P:Space d→ℝ) (ε:ℝ) (z:Space d):ℂ:=
  {z:Space d|ε<‖z‖}.indicator (kernelScalar k P) z

def physicalScalarTrunc {d:ℕ} (k:ℕ) (P:Space d→ℝ) (f:Space d→ℂ) (ε:ℝ) (x:Space d):ℂ:=
  ∫ z,truncKernelScalar k P ε z*f (x-z)

def physicalScalarPV {d:ℕ} (k:ℕ) (P:Space d→ℝ) (f:Space d→ℂ) (x:Space d):ℂ:=
  ∫ z,kernelScalar k P z*pvSub f x z

lemma truncKernel_measurable {d:ℕ} (k:ℕ) {P:Space d→ℝ} (hP:Continuous P) (ε:ℝ):
    Measurable (truncKernelScalar k P ε):=
  (kernelScalar_measurable k hP).indicator (measurableSet_lt measurable_const measurable_norm)

lemma truncKernel_le {d:ℕ} (k:ℕ) (P:Space d→ℝ) (ε:ℝ) (z:Space d):
    ‖truncKernelScalar k P ε z‖≤‖kernelScalar k P z‖:=by
  unfold truncKernelScalar
  by_cases h:ε<‖z‖
  · rw [indicator_of_mem (show z∈{z:Space d|ε<‖z‖} from h)]
  · rw [indicator_of_notMem (show z∉{z:Space d|ε<‖z‖} from h),norm_zero];positivity

lemma physicalScalarTrunc_integrable {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {f:Space d→ℂ} (hf:Continuous f) (hI:Integrable f) {ε:ℝ} (hε:0<ε) (x:Space d):
    Integrable (fun z=>truncKernelScalar k P ε z*f (x-z)):=by
  obtain ⟨C,hC,hB⟩:=kernelScalar_bound hd hk hP
  refine ((hI.norm.comp_sub_left x).const_mul (C/ε^d)).mono'
    ((truncKernel_measurable k hP.smooth.continuous ε).mul (hf.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold truncKernelScalar
  by_cases h:ε<‖z‖
  · rw [indicator_of_mem (show z∈{z:Space d|ε<‖z‖} from h)]
    exact (hB z).trans (div_le_div_of_nonneg_left hC.le (pow_pos hε _) (pow_le_pow_left₀ hε.le h.le _))
  · rw [indicator_of_notMem (show z∉{z:Space d|ε<‖z‖} from h),norm_zero];positivity

lemma physicalScalarTrunc_eq_sub {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHarmonic k P)
    {f:Space d→ℂ} (hf:Continuous f) (hI:Integrable f) {ε:ℝ} (hε:0<ε) (x:Space d):
    physicalScalarTrunc k P f ε x=∫ z,truncKernelScalar k P ε z*pvSub f x z:=by
  let S:Set (Space d):={z|ε<‖z‖ ∧ ‖z‖≤1}
  have hM:MeasurableSet S:=(measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hF:(fun z=>truncKernelScalar k P ε z*pvSub f x z)=fun z=>
      truncKernelScalar k P ε z*f (x-z)-S.indicator (kernelScalar k P) z*f x:=by
    funext z
    unfold pvSub truncKernelScalar
    by_cases h1:ε<‖z‖ <;> by_cases h2:‖z‖≤1 <;>
      simp [S,h1,h2,mem_closedBall,dist_zero_right,mul_sub]
  rw [hF,integral_sub (physicalScalarTrunc_integrable hd hk hP.1 hf hI hε x)
    (((integrable_indicator_iff hM).mpr (truncated_kernel_integrable hd hk hP.1 hε)).mul_const _),
    integral_mul_const,integral_indicator hM,truncated_kernel_cancel hd hk hP hε,zero_mul,sub_zero]
  rfl

/-- The actual ε-truncations converge to the honest absolutely integrable
cancellation formula at every point for smooth integrable inputs. -/
theorem physicalScalarPV_tendsto {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHarmonic k P)
    {f:Space d→ℂ} (hf:ContDiff ℝ 1 f) (hI:Integrable f) (x:Space d):
    Tendsto (fun ε:ℝ=>physicalScalarTrunc k P f ε x) (𝓝[>] (0:ℝ)) (𝓝 (physicalScalarPV k P f x)):=by
  obtain ⟨B,hB,hBd⟩:=pvSub_dominating hd hk hP.1 hf hI x
  unfold physicalScalarPV
  have hA:Tendsto (fun ε:ℝ=>∫ z,truncKernelScalar k P ε z*pvSub f x z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z,kernelScalar k P z*pvSub f x z)):=by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall (fun ε=>((truncKernel_measurable k hP.1.smooth.continuous ε).mul
        (pvSub_measurable hf.continuous x)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun ε=>Eventually.of_forall (fun z=>by
        calc
          ‖truncKernelScalar k P ε z*pvSub f x z‖≤‖kernelScalar k P z*pvSub f x z‖:=by
            rw [norm_mul,norm_mul];exact mul_le_mul_of_nonneg_right (truncKernel_le k P ε z) (norm_nonneg _)
          _≤B z:=hBd z))
    · exact hB
    · exact Eventually.of_forall (fun z=>by
        by_cases hz:z=0
        · subst z
          have he:kernelScalar k P (0:Space d)=0:=by simp [kernelScalar,zero_pow (by omega:d+k≠0)]
          simp [truncKernelScalar,Set.indicator_apply,he,tendsto_const_nhds]
        · have hEv:∀ᶠ ε:ℝ in 𝓝[>] (0:ℝ),ε<‖z‖:=
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (norm_pos_iff.mpr hz))
          exact tendsto_const_nhds.congr' (hEv.mono (fun ε hε=>by change kernelScalar k P z*pvSub f x z=truncKernelScalar k P ε z*pvSub f x z;unfold truncKernelScalar;rw [indicator_of_mem (show z∈{z:Space d|ε<‖z‖} from hε)])))
  apply hA.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (physicalScalarTrunc_eq_sub hd hk hP hf.continuous hI hε x).symm

lemma timeKernel_conv_eq_sub {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHarmonic k P)
    {f:Space d→ℂ} (hf:Continuous f) (hBound:∃ C:ℝ,∀ y,‖f y‖≤C) (x:Space d) (n:ℕ):
    (∫ z,timeKernel k P n z*f (x-z))=∫ z,timeKernel k P n z*pvSub f x z:=by
  obtain ⟨C,hC⟩:=hBound
  have hI:=timeKernel_integrable hd hP.1 n
  have h1:Integrable (fun z=>timeKernel k P n z*f (x-z)):=
    (hI.norm.const_mul C).mono' ((timeKernel_measurable k hP.1.smooth.continuous n).mul (hf.measurable.comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Eventually.of_forall (fun z=>by rw [norm_mul];simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hC (x-z)) (norm_nonneg (timeKernel k P n z))))
  have h2:Integrable (fun z=>(closedBall (0:Space d) 1).indicator (timeKernel k P n) z*f x):=
    (hI.indicator (show MeasurableSet (closedBall (0:Space d) 1) from measurableSet_closedBall)).mul_const _
  have he:(fun z=>timeKernel k P n z*pvSub f x z)=fun z=>
      timeKernel k P n z*f (x-z)-(closedBall (0:Space d) 1).indicator (timeKernel k P n) z*f x:=by
    funext z
    unfold pvSub
    by_cases hz:z∈closedBall (0:Space d) 1 <;> simp [hz,mul_sub]
  rw [he,integral_sub h1 h2,integral_mul_const,integral_indicator measurableSet_closedBall,timeKernel_cancel hd hk hP n,zero_mul,sub_zero]

/-- Gaussian time cutoffs and actual geometric principal values agree in
the pointwise limit. The proof uses the same integrable cancellation. -/
theorem timeKernel_conv_tendsto_PV {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHarmonic k P)
    {f:Space d→ℂ} (hf:ContDiff ℝ 1 f) (hI:Integrable f) (hBound:∃ C:ℝ,∀ y,‖f y‖≤C) (x:Space d):
    Tendsto (fun n=>∫ z,timeKernel k P n z*f (x-z)) atTop (𝓝 (physicalScalarPV k P f x)):=by
  simp_rw [timeKernel_conv_eq_sub hd hk hP hf.continuous hBound x]
  obtain ⟨B,hB,hBd⟩:=pvSub_dominating hd hk hP.1 hf hI x
  unfold physicalScalarPV
  apply tendsto_integral_of_dominated_convergence B
  · intro n
    exact ((timeKernel_measurable k hP.1.smooth.continuous n).mul (pvSub_measurable hf.continuous x)).aestronglyMeasurable
  · exact hB
  · intro n
    exact Eventually.of_forall (fun z=>by
      calc
        ‖timeKernel k P n z*pvSub f x z‖≤‖kernelScalar k P z*pvSub f x z‖:=by
          rw [norm_mul,norm_mul]
          exact mul_le_mul_of_nonneg_right (timeKernel_norm_le hd hk hP.1 n z) (norm_nonneg _)
        _≤B z:=hBd z)
  · exact Eventually.of_forall (fun z=>(timeKernel_tendsto hd hk hP.1 z).mul_const _)

end
end R356.Actual

end

/-! ## R356.ActualHigherL2 -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2700000

lemma harmonicMultiplier_measurable {d:ℕ} (k:ℕ) {P:Space d→ℝ} (hP:Continuous P):
    Measurable (harmonicMultiplier k P):=by
  unfold harmonicMultiplier
  exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hP.measurable.div (continuous_norm.pow _).measurable))

lemma harmonicMultiplier_norm_polar {d k:ℕ} {P:Space d→ℝ} (hP:SphereHom k P) {r:ℝ} (hr:0<r) (u:UnitSphere d):
    ‖harmonicMultiplier k P (r • u.1)‖=|P u.1|:=by
  unfold harmonicMultiplier
  rw [norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,hP.scale r hr,
    norm_smul,sphere_unit_norm,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  rw [mul_div_cancel_left₀ _ (pow_pos hr _).ne']

lemma basis_multiplier_norm_le {d k:ℕ} [Fact (0<d)] (hd:2≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (i:ι) (x:Space d):
    ‖harmonicMultiplier k (harmY b i) x‖≤1:=by
  by_cases hx:x=0
  · subst x
    simp [harmonicMultiplier,harmonic_zero_at_origin hk (harmY_harmonic b i).1]
  · let u:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    have he:‖x‖ • u.1=x:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    rw [←he,harmonicMultiplier_norm_polar (harmY_harmonic b i).1 (norm_pos_iff.mpr hx)]
    calc
      _≤‖polyVector (harmY b) u.1‖:=PiLp.norm_apply_le _ i
      _=1:=actual_normalized_vector_norm hd b u

lemma basis_multiplier_energy {d k:ℕ} [Fact (0<d)] (hd:2≤d)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) {x:Space d} (hx:x≠0):
    ∑ i,‖harmonicMultiplier k (harmY b i) x‖^2=1:=by
  let u:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
  have he:‖x‖ • u.1=x:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
  rw [←he]
  simp_rw [harmonicMultiplier_norm_polar (harmY_harmonic b _).1 (norm_pos_iff.mpr hx),sq_abs]
  exact harmY_addition hd b u

def higherScalarCLM {d:ℕ} (k:ℕ) (P:Space d→ℝ) (hP:Continuous P)
    (hbd:∀ x,‖harmonicMultiplier k P x‖≤1):L2Space d→L[ℂ] L2Space d:=
  (R493.actualFourierL2 d).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((frequencyMultiplyCLM (harmonicMultiplier k P) (harmonicMultiplier_measurable k hP) hbd).comp
      (R493.actualFourierL2 d).toContinuousLinearEquiv.toContinuousLinearMap)

def higherBasisOperator {d k:ℕ} [Fact (0<d)] (hd:2≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (i:ι):L2Space d→L[ℂ] L2Space d:=
  higherScalarCLM k (harmY b i) (harmY_harmonic b i).1.smooth.continuous (basis_multiplier_norm_le hd hk b i)

theorem higherScalarCLM_fourier {d:ℕ} (k:ℕ) (P:Space d→ℝ) (hP:Continuous P)
    (hbd:∀ x,‖harmonicMultiplier k P x‖≤1) (f:L2Space d):
    R493.actualFourierL2 d (higherScalarCLM k P hP hbd f)=
      frequencyMultiply (harmonicMultiplier k P) (harmonicMultiplier_measurable k hP) hbd
        (R493.actualFourierL2 d f):=by
  unfold higherScalarCLM
  change R493.actualFourierL2 d ((R493.actualFourierL2 d).symm
    (frequencyMultiplyCLM (harmonicMultiplier k P) (harmonicMultiplier_measurable k hP) hbd ((R493.actualFourierL2 d) f)))=_
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The original normalized full harmonic vector is an actual L² isometry. -/
theorem paper_l2_isometry {d k:ℕ} [Fact (0<d)] (hd:2≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (f:L2Space d):
    ∑ i,‖higherBasisOperator hd hk b i f‖^2=‖f‖^2:=by
  classical
  let F:=R493.actualFourierL2 d f
  let u:ι→L2Space d:=fun i=>frequencyMultiply (harmonicMultiplier k (harmY b i))
    (harmonicMultiplier_measurable k (harmY_harmonic b i).1.smooth.continuous) (basis_multiplier_norm_le hd hk b i) F
  have he:∀ i,‖higherBasisOperator hd hk b i f‖=‖u i‖:=by
    intro i
    rw [←(R493.actualFourierL2 d).norm_map (higherBasisOperator hd hk b i f)]
    unfold higherBasisOperator
    rw [higherScalarCLM_fourier]
  have hF:‖f‖=‖F‖:=(R493.actualFourierL2 d).norm_map f |>.symm
  simp only [he,hF]
  rw [finite_l2_vector_energy,l2_norm_sq_integral]
  apply integral_congr_ae
  have hAE:∀ᵐ x ∂(volume:Measure (Space d)),∀ i,u i x=harmonicMultiplier k (harmY b i) x*F x:=by
    rw [ae_all_iff]
    exact fun i=>frequencyMultiply_ae _ _ _ _
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp (by omega)
  have hNZ:∀ᵐ x:Space d ∂volume,x≠0:=by
    apply ae_iff.mpr
    simp
  filter_upwards [hAE,hNZ] with x hx hx0
  simp only [hx,norm_mul,mul_pow,←Finset.sum_mul,basis_multiplier_energy hd b hx0,one_mul]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R356.Actual

end

/-! ## R356.ActualL2PVBridge -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2900000

/-- Pointwise convergence of a uniformly bounded sequence of symbols yields
strong convergence on actual Euclidean L². -/
theorem multiplier_strong_tendsto {d:ℕ} (m:ℕ→Space d→ℂ) (M:Space d→ℂ)
    (hm:∀ n,Measurable (m n)) (hM:Measurable M)
    (hb:∀ n x,‖m n x‖≤1) (hB:∀ x,‖M x‖≤1)
    (hT:∀ x,Tendsto (fun n=>m n x) atTop (𝓝 (M x))) (F:L2Space d):
    Tendsto (fun n=>frequencyMultiply (m n) (hm n) (hb n) F) atTop
      (𝓝 (frequencyMultiply M hM hB F)):=by
  let U:=fun n=>frequencyMultiply (m n) (hm n) (hb n) F
  let V:=frequencyMultiply M hM hB F
  have hNorm (n:ℕ):‖U n-V‖^2=∫ x:Space d,‖(m n x-M x)*F x‖^2:=by
    rw [l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U n) V,frequencyMultiply_ae (m n) (hm n) (hb n) F,
      frequencyMultiply_ae M hM hB F] with x h1 h2 h3
    rw [h1,Pi.sub_apply,h2,h3,sub_mul]
  have hG:Integrable (fun x:Space d=>4*‖F x‖^2):=(l2_norm_sq_integrable F).const_mul _
  have hI:Tendsto (fun n=>∫ x:Space d,‖(m n x-M x)*F x‖^2) atTop (𝓝 0):=by
    have h:=tendsto_integral_of_dominated_convergence (μ:=volume) (F:=fun n x=>‖(m n x-M x)*F x‖^2)
      (f:=fun _=>0) (fun x=>4*‖F x‖^2)
      (fun n=>(((hm n).sub hM).aestronglyMeasurable.mul (Lp.aestronglyMeasurable F)).norm.pow 2)
      hG (fun n=>Eventually.of_forall (fun x=>by
        change |‖(m n x-M x)*F x‖^2|≤4*‖F x‖^2
        rw [abs_of_nonneg (sq_nonneg _),norm_mul]
        have h:‖m n x-M x‖≤2:=(norm_sub_le _ _).trans (by linarith [hb n x,hB x])
        calc
          _≤(2*‖F x‖)^2:=pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h (norm_nonneg _)) _
          _=_:=by ring))
      (Eventually.of_forall (fun x=>by simpa using ((((hT x).sub (tendsto_const_nhds : Tendsto (fun _:ℕ=>M x) atTop (𝓝 (M x)))).mul_const (F x)).norm).pow 2))
    simpa using h
  have hPow:Tendsto (fun n=>‖U n-V‖^2) atTop (𝓝 0):=hI.congr (fun n=>(hNorm n).symm)
  have hS:=Real.continuous_sqrt.continuousAt.tendsto.comp hPow
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using hS

lemma bounded_input_convolution_memLp {d:ℕ} {k f:Space d→ℂ}
    (hk:Integrable k) (hkM:Measurable k) (hf:Integrable f) (hfM:Measurable f)
    {C:ℝ} (hC:∀ x,‖f x‖≤C):MemLp (convolution k f) 2 volume:=by
  have hI:=convolution_integrable hk hkM hf hfM
  have hBound (x:Space d):‖convolution k f x‖≤C*(∫ z,‖k z‖):=by
    unfold R248.Actual.convolution
    rw [←integral_const_mul]
    apply norm_integral_le_of_norm_le (hk.norm.const_mul _)
    exact Eventually.of_forall (fun z=>by rw [norm_mul,mul_comm C];exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  rw [memLp_two_iff_integrable_sq_norm hI.aestronglyMeasurable]
  apply (hI.norm.const_mul (C*∫ z,‖k z‖)).mono' (hI.aestronglyMeasurable.norm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)

theorem physicalPV_eq_actualL2 {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHarmonic k P)
    (hbd:∀ x,‖harmonicMultiplier k P x‖≤1) {f:Space d→ℂ} (hf:ContDiff ℝ 1 f)
    (hI:Integrable f) (hF:MemLp f 2 volume) (hBound:∃ C:ℝ,∀ y,‖f y‖≤C):
    (higherScalarCLM k P hP.1.smooth.continuous hbd (hF.toLp f))=ᵐ[volume] physicalScalarPV k P f:=by
  obtain ⟨C,hC⟩:=hBound
  let kn:=fun n=>timeKernel k P n
  have hknI (n:ℕ):Integrable (kn n):=timeKernel_integrable hd hP.1 n
  have hknM (n:ℕ):Measurable (kn n):=timeKernel_measurable k hP.1.smooth.continuous n
  have hconv (n:ℕ):MemLp (convolution (kn n) f) 2 volume:=
    bounded_input_convolution_memLp (hknI n) (hknM n) hI hf.continuous.measurable hC
  let U:=fun n=>(hconv n).toLp (convolution (kn n) f)
  let F:=R493.actualFourierL2 d (hF.toLp f)
  let M:=harmonicMultiplier k P
  let m:=fun n=>𝓕 (kn n)
  have hm (n:ℕ):Measurable (m n):=
    (VectorFourier.fourierIntegral_continuous (L:=innerₗ (Space d)) Real.continuous_fourierChar continuous_inner
      (hknI n)).measurable
  have hb (n:ℕ) (x:Space d):‖m n x‖≤1:=(timeKernel_fourier_norm_le hd hk hP n x).trans (hbd x)
  have hEq (n:ℕ):R493.actualFourierL2 d (U n)=frequencyMultiply (m n) (hm n) (hb n) F:=by
    apply Lp.ext
    filter_upwards [actualFourier_forward_ae (convolution_integrable (hknI n) (hknM n) hI hf.continuous.measurable)
          (hconv n),actualFourier_forward_ae hI hF,frequencyMultiply_ae (m n) (hm n) (hb n) F] with x h1 h2 h3
    rw [←h1,h3,←h2,convolution_fourier (hknI n) (hknM n) hI hf.continuous.measurable]
  have hT:=multiplier_strong_tendsto m M hm (harmonicMultiplier_measurable k hP.1.smooth.continuous)
    hb hbd (timeKernel_fourier_tendsto hd hk hP) F
  have hL:Tendsto U atTop (𝓝 (higherScalarCLM k P hP.1.smooth.continuous hbd (hF.toLp f))):=by
    have h:=((R493.actualFourierL2 d).symm.continuous.continuousAt.tendsto.comp hT)
    apply h.congr'
    exact Eventually.of_forall (fun n=>by change (R493.actualFourierL2 d).symm (frequencyMultiply (m n) (hm n) (hb n) F)=U n;rw [←hEq n,LinearIsometryEquiv.symm_apply_apply])
  obtain ⟨a,ha,hAE⟩:=(tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hAll:∀ᵐ x ∂(volume:Measure (Space d)),∀ n:ℕ,U (a n) x=convolution (kn (a n)) f x:=by
    rw [ae_all_iff]
    exact fun n=>(hconv (a n)).coeFn_toLp
  filter_upwards [hAE,hAll] with x hx hAllx
  simp_rw [hAllx] at hx
  have hPt:Tendsto (fun n=>convolution (kn (a n)) f x) atTop (𝓝 (physicalScalarPV k P f x)):=
    (timeKernel_conv_tendsto_PV hd hk hP hf hI ⟨C,hC⟩ x).comp ha.tendsto_atTop
  exact tendsto_nhds_unique hx hPt

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R356.Actual

end

/-! ## R356.ActualPolynomialGradient -/

@[expose] public section
namespace R356.Actual
open R248.Actual Polynomial MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace Polynomial
noncomputable section
set_option maxHeartbeats 2400000

/-- Restrict any genuine homogeneous polynomial to an affine real line. -/
theorem hom_line_polynomial {d k:ℕ} {f:Space d→ℝ} (hf:HomPolynomial d k f)
    (x v:Space d):
    ∃ p:ℝ[X],p.natDegree≤k ∧ ∀ t:ℝ,p.eval t=f (x+t • v):=by
  induction k generalizing f with
  | zero=>
    obtain ⟨c,rfl⟩:=hf
    exact ⟨Polynomial.C c,by simp,by simp⟩
  | succ k ih=>
    obtain ⟨g,hg,he⟩:=hf
    choose p hp hE using fun i=>ih (hg i)
    let q:Fin d→ℝ[X]:=fun i=>Polynomial.C (x i)+Polynomial.X*Polynomial.C (v i)
    have hq (i:Fin d):(q i).natDegree≤1:=by
      unfold q
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by simp)
    refine ⟨∑ i,q i*p i,Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _=>by
      exact (Polynomial.natDegree_mul_le_of_le (hq i) (hp i)).trans (by omega)),?_⟩
    intro t
    rw [he,Polynomial.eval_finsetSum]
    apply sum_congr rfl
    intro i _
    rw [eval_mul,hE i]
    simp only [q,eval_add,eval_C,eval_mul,eval_X,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

def lineNode (k:ℕ) (i:Fin (k+1)):ℝ:=(i.1:ℝ)/(k+1:ℕ)

lemma lineNode_injective (k:ℕ):Function.Injective (lineNode k):=by
  intro a b h
  unfold lineNode at h
  apply Fin.ext
  have hK:(((k+1:ℕ):ℝ))≠0:=by positivity
  exact_mod_cast (div_left_inj' hK).mp h

lemma lineNode_unit (k:ℕ) (i:Fin (k+1)):|lineNode k i|≤1:=by
  unfold lineNode
  have h0:0≤(i.1:ℝ)/((k+1:ℕ):ℝ):=by positivity
  rw [abs_of_nonneg h0,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast i.2.le

def lineDerivConst (k:ℕ):ℝ:=1+∑ i:Fin (k+1),|(Lagrange.basis univ (lineNode k) i).derivative.eval 0|
lemma lineDerivConst_pos (k:ℕ):0<lineDerivConst k:=by unfold lineDerivConst;positivity

lemma line_derivative_bound {k:ℕ} {p:ℝ[X]} (hp:p.natDegree≤k) {A:ℝ} (hA:0≤A)
    (hB:∀ t,|t|≤1→|p.eval t|≤A):|p.derivative.eval 0|≤lineDerivConst k*A:=by
  have hP:p.degree < #(univ:Finset (Fin (k+1))):=by
    have hle:p.degree≤(k:WithBot ℕ):=p.degree_le_natDegree.trans (by exact_mod_cast hp)
    simpa only [card_univ,Fintype.card_fin] using hle.trans_lt (by exact_mod_cast Nat.lt_succ_self k)
  have hEq:=Lagrange.eq_interpolate (s:=univ) (v:=lineNode k) (lineNode_injective k).injOn hP
  have hDer:p.derivative.eval 0=∑ i:Fin (k+1),p.eval (lineNode k i)*(Lagrange.basis univ (lineNode k) i).derivative.eval 0:=by
    nth_rw 1 [hEq]
    simp [Lagrange.interpolate_apply,Polynomial.derivative_mul,Polynomial.eval_finsetSum]
  rw [hDer]
  calc
    _≤∑ i:Fin (k+1),|p.eval (lineNode k i)*(Lagrange.basis univ (lineNode k) i).derivative.eval 0|:=abs_sum_le_sum_abs _ _
    _≤∑ i:Fin (k+1), A*|(Lagrange.basis univ (lineNode k) i).derivative.eval 0|:=by
      apply sum_le_sum;intro i _;rw [abs_mul];exact mul_le_mul_of_nonneg_right (hB _ (lineNode_unit k i)) (abs_nonneg _)
    _≤_:=by rw [←mul_sum,lineDerivConst];nlinarith

lemma hom_bound_from_unit {d k:ℕ} (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {A:ℝ} (hA:0≤A) (hB:∀ u:UnitSphere d,|P u.1|≤A) (x:Space d):|P x|≤A*‖x‖^k:=by
  by_cases hx:x=0
  · subst x
    simp [harmonic_zero_at_origin hk hP,zero_pow hk.ne']
  let u:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
  have he:‖x‖ • u.1=x:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
  have hF:P x=‖x‖^k*P u.1:=by rw [←hP.scale _ (norm_pos_iff.mpr hx),he]
  rw [hF,abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),mul_comm]
  exact mul_le_mul_of_nonneg_right (hB _) (pow_nonneg (norm_nonneg _) _)

def polynomialGradConst (k:ℕ):ℝ:=lineDerivConst k*2^k
lemma polynomialGradConst_pos (k:ℕ):0<polynomialGradConst k:=mul_pos (lineDerivConst_pos k) (by positivity)

theorem harmonic_polynomial_directional_bound {d k:ℕ} (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {A:ℝ} (hA:0≤A) (hB:∀ u:UnitSphere d,|P u.1|≤A)
    {x v:Space d} (hx:‖x‖≤1) (hv:‖v‖≤1):
    |fderiv ℝ P x v|≤polynomialGradConst k*A:=by
  obtain ⟨p,hp,hE⟩:=hom_line_polynomial (sphereHom_iff_polynomial.mp hP) x v
  have hLine (t:ℝ) (ht:|t|≤1):|p.eval t|≤2^k*A:=by
    rw [hE]
    have hN:‖x+t • v‖≤2:=(norm_add_le _ _).trans (by rw [norm_smul,Real.norm_eq_abs];nlinarith [mul_le_mul ht hv (norm_nonneg v) zero_le_one])
    calc
      _≤A*‖x+t • v‖^k:=hom_bound_from_unit hk hP hA hB _
      _≤A*2^k:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hN _) hA
      _=_:=by ring
  have hD:HasDerivAt (fun t:ℝ=>P (x+t • v)) (fderiv ℝ P x v) 0:=by
    have hh:=((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have H:HasFDerivAt P (fderiv ℝ P x) (x+(0:ℝ) • v):=by simp;exact (hP.smooth.differentiable (by simp) x).hasFDerivAt
    simpa using! H.comp_hasDerivAt 0 hh
  have hEq:fderiv ℝ P x v=p.derivative.eval 0:=hD.unique ((p.hasDerivAt 0).congr_of_eventuallyEq (Eventually.of_forall (fun t=>(hE t).symm)))
  rw [hEq]
  exact (line_derivative_bound hp (by positivity) hLine).trans (by unfold polynomialGradConst;ring_nf;exact le_rfl)

theorem harmonic_gradient_bound {d k:ℕ} (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {A:ℝ} (hA:0≤A) (hB:∀ u:UnitSphere d,|P u.1|≤A)
    {x:Space d} (hx:‖x‖≤1):
    ‖sphereGradient P x‖≤polynomialGradConst k*A:=by
  let g:=sphereGradient P x
  by_cases hz:g=0
  · change ‖g‖≤_;rw [hz,norm_zero];exact mul_nonneg (polynomialGradConst_pos k).le hA
  let v:=‖g‖⁻¹ • g
  have hv:‖v‖=1:=by unfold v;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have h:=harmonic_polynomial_directional_bound hk hP hA hB hx hv.le
  have he:⟪sphereGradient P x,v⟫_ℝ=‖g‖:=by
    change ⟪g,‖g‖⁻¹ • g⟫_ℝ=‖g‖
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hz] <;> ring
  rw [sphere_fderiv_inner,he,abs_of_nonneg (norm_nonneg _)] at h
  exact h

end
end R356.Actual

end

/-! ## R356.ActualSphereNet -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2000000

def sphereSeparated {d:ℕ} (δ:ℝ) (A:Finset (UnitSphere d)):Prop:=
  ∀ u∈A,∀ v∈A,u≠v→δ≤dist u.1 v.1

lemma volumeReal_ball_formula {d:ℕ} (hd:0<d) (x:Space d) {r:ℝ} (hr:0<r):
    volume.real (ball x r)=r^d*volume.real (ball (0:Space d) 1):=by
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
  unfold Measure.real
  rw [EuclideanSpace.volume_ball,EuclideanSpace.volume_ball,Fintype.card_fin,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le,ENNReal.ofReal_one,ENNReal.toReal_one,one_pow,one_mul]

/-- Exact Euclidean packing of disjoint balls around separated true sphere
points. The cardinality grows exponentially in dimension with a fixed base. -/
theorem sphereSeparated_card {d:ℕ} (hd:0<d) {δ:ℝ} (hδ:0<δ) {A:Finset (UnitSphere d)}
    (hA:sphereSeparated δ A):(A.card:ℝ)≤(1+2/δ)^d:=by
  let B:=fun u:UnitSphere d=>ball u.1 (δ/2)
  have hDis:PairwiseDisjoint (↑A:Set (UnitSphere d)) B:=by
    intro u hu v hv huv
    exact ball_disjoint_ball (by linarith [hA u hu v hv huv])
  have hU:(⋃ u∈A,B u)⊆ball (0:Space d) (1+δ/2):=by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨u,hu,hx⟩:=hx
    have h1:dist x u.1<δ/2:=hx
    have h2:dist u.1 (0:Space d)=1:=by rw [dist_zero_right,sphere_unit_norm]
    exact (dist_triangle x u.1 0).trans_lt (by linarith)
  have hVol:=measureReal_biUnion_finset (μ:=(volume:Measure (Space d))) hDis (fun u _=>measurableSet_ball)
    (fun u _=>(measure_ball_lt_top (μ:=volume)).ne)
  have hM:volume.real (⋃ u∈A,B u)≤volume.real (ball (0:Space d) (1+δ/2)):=
    measureReal_mono hU (measure_ball_lt_top (μ:=volume)).ne
  rw [hVol] at hM
  have hF (u:UnitSphere d):volume.real (B u)=(δ/2)^d*volume.real (ball (0:Space d) 1):=
    volumeReal_ball_formula hd _ (by positivity)
  simp_rw [hF,sum_const,nsmul_eq_mul,volumeReal_ball_formula hd (0:Space d) (r:=1+δ/2) (by positivity)] at hM
  have hV:0<volume.real (ball (0:Space d) 1):=
    ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) zero_lt_one).ne' measure_ball_lt_top.ne
  have h1:(A.card:ℝ)*(δ/2)^d≤(1+δ/2)^d:=by
    exact (mul_le_mul_iff_of_pos_right hV).mp (by simpa [mul_assoc] using hM)
  have he:(1+2/δ)^d=(1+δ/2)^d/(δ/2)^d:=by
    rw [←div_pow]
    congr 1
    field_simp [hδ.ne'];ring
  rw [he]
  exact (le_div_iff₀ (pow_pos (by positivity) _)).mpr h1

/-- A maximal finite separated family exists by the cardinality bound,
and hence covers the actual sphere with open chordal balls of radius δ. -/
theorem sphere_exists_net {d:ℕ} (hd:0<d) {δ:ℝ} (hδ:0<δ):
    ∃ A:Finset (UnitSphere d),(A.card:ℝ)≤(1+2/δ)^d ∧
      ∀ u:UnitSphere d,∃ v∈A,dist u.1 v.1<δ:=by
  classical
  let N:=Nat.ceil ((1+2/δ)^d)
  let P:=fun n:ℕ=>∃ A:Finset (UnitSphere d),sphereSeparated δ A ∧ A.card=n
  have hP0:P 0:=⟨∅,by simp [sphereSeparated],by simp⟩
  obtain ⟨A,hA,hCard⟩:=Nat.findGreatest_spec (P:=P) (Nat.zero_le N) hP0
  refine ⟨A,sphereSeparated_card hd hδ hA,?_⟩
  intro u
  by_contra hCov
  push_neg at hCov
  have hu:u∉A:=by
    intro h
    have :=hCov u h
    rw [dist_self] at this
    linarith
  have hSep:sphereSeparated δ (insert u A):=by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with hx'|hx'
    · subst x
      rcases mem_insert.mp hy with hy'|hy'
      · subst y;exact False.elim (hxy rfl)
      · exact hCov y hy'
    · rcases mem_insert.mp hy with hy'|hy'
      · subst y;rw [dist_comm];exact hCov x hx'
      · exact hA x hx' y hy' hxy
  have hMax:((insert u A).card:ℝ)≤(1+2/δ)^d:=sphereSeparated_card hd hδ hSep
  rw [card_insert_of_notMem hu,hCard] at hMax
  have hN:(insert u A).card≤N:=by
    rw [card_insert_of_notMem hu,hCard]
    exact_mod_cast hMax.trans (Nat.le_ceil _)
  have hP:P (Nat.findGreatest P N+1):=⟨insert u A,hSep,by rw [card_insert_of_notMem hu,hCard]⟩
  exact (Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self _) (by simpa [card_insert_of_notMem hu,hCard] using hN)) hP

end
end R356.Actual

end
