module

public import R339.CSWZGaussianQuadratic
public import Mathlib
public import R339.CSWZCubeHierarchy

/-! ## R339.CSWZGaussianArray -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {I E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

structure FiniteArrayItem (I E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  support:Finset I
  weights:I→ℝ
  values:I→E
  radius:ℝ
  radius_nonneg:0≤radius
  weights_nonneg:∀i∈support,0≤weights i
  mass_one:∑i∈support,weights i=1
  centered_bound:∀i∈support,‖values i-finiteMean support weights values‖≤radius

def FiniteArrayItem.centered (A:FiniteArrayItem I E)(i:I):E:=A.values i-finiteMean A.support A.weights A.values
def FiniteArrayItem.law (A:FiniteArrayItem I E):Measure E:=finiteLaw A.support A.weights A.centered
def FiniteArrayItem.gauss (A:FiniteArrayItem I E):Measure E:=gaussianFinite A.support A.weights A.centered
def FiniteArrayItem.var (A:FiniteArrayItem I E)(L:E→L[ℝ]ℝ):ℝ:=∑i∈A.support,A.weights i*(L (A.centered i))^2
lemma FiniteArrayItem.var_nonneg (A:FiniteArrayItem I E)(L:E→L[ℝ]ℝ):0≤A.var L:=
  Finset.sum_nonneg fun i hi=>mul_nonneg (A.weights_nonneg i hi) (sq_nonneg _)

instance FiniteArrayItem.law_probability (A:FiniteArrayItem I E):IsProbabilityMeasure A.law:=
  finiteLaw_probability _ _ _ A.weights_nonneg A.mass_one
instance FiniteArrayItem.gauss_gaussian (A:FiniteArrayItem I E):IsGaussian A.gauss:=
  gaussianFinite_gaussian _ _ _
lemma FiniteArrayItem.gauss_projection (A:FiniteArrayItem I E)(L:E→L[ℝ]ℝ):
    A.gauss.map L=gaussianReal 0 (A.var L).toNNReal:=
  gaussianFinite_projection _ _ _ A.weights_nonneg L

lemma FiniteArrayItem.law_third_bound (A:FiniteArrayItem I E):
    (∫x:E,‖x‖^3 ∂A.law)≤A.radius^3:=by
  unfold FiniteArrayItem.law
  rw [integral_finiteLaw _ _ _ A.weights_nonneg]
  calc
    _≤∑i∈A.support,A.weights i*A.radius^3:=Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (A.centered_bound i hi) 3) (A.weights_nonneg i hi)
    _=_:=by rw [←Finset.sum_mul,A.mass_one,one_mul]

lemma FiniteArrayItem.gauss_third_bound {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(A:FiniteArrayItem I E):
    (∫x:E,‖x‖^3 ∂A.gauss)≤(d:ℝ)^4*gaussianCubeConstant*A.radius^3:=by
  refine gaussian_vector_cube_bound b A.gauss (fun i=>(A.var (basisCoord b i)).toNNReal)
    (fun i=>A.gauss_projection _) A.radius A.radius_nonneg ?_
  intro i
  rw [Real.coe_toNNReal _ (A.var_nonneg _)]
  unfold FiniteArrayItem.var
  calc
    _≤∑j∈A.support,A.weights j*A.radius^2:=by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (A.weights_nonneg j hj)
      have hC:|basisCoord b i (A.centered j)|≤A.radius:=by
        rw [basisCoord_repr,b.repr_apply_apply]
        calc
          _≤‖b i‖*‖A.centered j‖:=abs_real_inner_le_norm _ _
          _≤_:=by rw [b.orthonormal.1 i,one_mul];exact A.centered_bound j hj
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hC 2
    _=_:=by rw [←Finset.sum_mul,A.mass_one,one_mul]

def arrayLaw (l:List (FiniteArrayItem I E)):Measure E:=sumLaw (l.map FiniteArrayItem.law)
def arrayGaussian (l:List (FiniteArrayItem I E)):Measure E:=sumLaw (l.map FiniteArrayItem.gauss)

instance arrayLaw_probability (l:List (FiniteArrayItem I E)):IsProbabilityMeasure (arrayLaw l):=
  sumLaw_probability _ fun μ hμ=>by obtain ⟨A,hA,rfl⟩:=List.mem_map.mp hμ;infer_instance
instance arrayGaussian_gaussian (l:List (FiniteArrayItem I E)):IsGaussian (arrayGaussian l):=by
  induction l with
  |nil=>simp [arrayGaussian,sumLaw];infer_instance
  |cons A l ih=>
    change IsGaussian (A.gauss∗arrayGaussian l)
    infer_instance

lemma arrayGaussian_projection (l:List (FiniteArrayItem I E))(L:E→L[ℝ]ℝ):
    (arrayGaussian l).map L=gaussianReal 0 ((l.map fun (A:FiniteArrayItem I E)=>A.var L).sum).toNNReal:=by
  induction l with
  |nil=>simp [arrayGaussian,sumLaw,Measure.map_dirac' (by fun_prop:Measurable L),gaussianReal_zero_var]
  |cons A l ih=>
    change (A.gauss∗arrayGaussian l).map L=_
    rw [Measure.map_conv_continuousLinearMap L,A.gauss_projection,ih,gaussianReal_conv_gaussianReal,zero_add,List.map_cons,List.sum_cons]
    rw [Real.toNNReal_add (A.var_nonneg _) (List.sum_nonneg (by intro z hz;obtain ⟨B,hB,rfl⟩:=List.mem_map.mp hz;exact B.var_nonneg _))]

/-- Quantitative actual finite-array Gaussian approximation with
arbitrary radii. No independent-identically-distributed premise:
each atom-weight law has its own covariance and the Gaussian
uses their exact sum. -/
theorem finite_array_gaussian_approx {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (l:List (FiniteArrayItem I E))(f:E→ℝ)(hf:ContDiff ℝ 3 f){M B:ℝ}
    (hM:∀x,‖iteratedFDeriv ℝ 3 f x‖≤M)(hB:∀x,|f x|≤B)(x:E):
    |(∫y,f (x+y) ∂arrayLaw l)-∫y,f (x+y) ∂arrayGaussian l|≤
      M/2*(1+(d:ℝ)^4*gaussianCubeConstant)*(l.map fun A=>A.radius^3).sum:=by
  let L:=l.map fun A=>(A.law,A.gauss)
  have hProb:∀p∈L,IsProbabilityMeasure p.1∧IsProbabilityMeasure p.2:=by
    intro p hp
    obtain ⟨A,hA,rfl⟩:=List.mem_map.mp hp
    exact ⟨inferInstance,inferInstance⟩
  have hMom:∀p∈L,sameMoments₂ p.1 p.2:=by
    intro p hp
    obtain ⟨A,hA,rfl⟩:=List.mem_map.mp hp
    exact finite_gaussian_match b A.support A.weights A.values A.weights_nonneg A.mass_one
  have h3:∀p∈L,Integrable (fun y:E=>‖y‖^3) p.1∧Integrable (fun y:E=>‖y‖^3) p.2:=by
    intro p hp
    obtain ⟨A,hA,rfl⟩:=List.mem_map.mp hp
    exact ⟨finiteLaw_integrable _ _ _ _,gaussian_norm_cube_integrable b A.gauss⟩
  have H:=lindeberg_independent_sums L hProb hMom h3 f hf hM hB x
  simp only [L,List.map_map,Function.comp_def] at H
  refine H.trans ?_
  have M0:0≤M:=(norm_nonneg _).trans (hM 0)
  have hBound:∀A:FiniteArrayItem I E,M/2*((∫x:E,‖x‖^3 ∂A.law)+∫x:E,‖x‖^3 ∂A.gauss)≤
      (M/2*(1+(d:ℝ)^4*gaussianCubeConstant))*A.radius^3:=by
    intro A
    calc
      _≤M/2*(A.radius^3+(d:ℝ)^4*gaussianCubeConstant*A.radius^3):=mul_le_mul_of_nonneg_left
        (add_le_add A.law_third_bound (A.gauss_third_bound b)) (by positivity)
      _=_:=by ring
  have hSum:∀l':List (FiniteArrayItem I E),
      (l'.map fun A=>M/2*((∫x:E,‖x‖^3 ∂A.law)+∫x:E,‖x‖^3 ∂A.gauss)).sum≤
      (l'.map fun A=>(M/2*(1+(d:ℝ)^4*gaussianCubeConstant))*A.radius^3).sum:=by
    intro l'
    induction l' with
    |nil=>simp
    |cons A l' ih=>simp only [List.map_cons,List.sum_cons];exact add_le_add (hBound A) ih
  calc
    _≤_:=hSum l
    _=_:=List.sum_map_mul_left l (fun A=>A.radius^3) _
end
end R339.CSWZ

end

/-! ## R339.CSWZGaussianSpectral -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {I E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def FiniteArrayItem.covOp (A:FiniteArrayItem I E):E→ₗ[ℝ]E:=
  ∑i∈A.support,A.weights i • ((innerSL ℝ (A.centered i)).smulRight (A.centered i)).toLinearMap

def arrayCovOp (l:List (FiniteArrayItem I E)):E→ₗ[ℝ]E:=(l.map FiniteArrayItem.covOp).sum

lemma FiniteArrayItem.covOp_bilinear (A:FiniteArrayItem I E)(x y:E):
    inner ℝ x (A.covOp y)=∑i∈A.support,A.weights i*inner ℝ (A.centered i) x*inner ℝ (A.centered i) y:=by
  unfold FiniteArrayItem.covOp
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,inner_sum,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [real_inner_comm (A.centered i) x]
  ring

lemma FiniteArrayItem.covOp_symm (A:FiniteArrayItem I E):A.covOp.IsSymmetric:=by
  intro x y
  rw [real_inner_comm y (A.covOp x),A.covOp_bilinear,A.covOp_bilinear]
  exact Finset.sum_congr rfl fun i hi=>by ring

lemma FiniteArrayItem.covOp_quadratic (A:FiniteArrayItem I E)(x:E):
    inner ℝ x (A.covOp x)=A.var (innerSL ℝ x):=by
  rw [A.covOp_bilinear]
  unfold FiniteArrayItem.var
  apply Finset.sum_congr rfl
  intro i hi
  rw [innerSL_apply_apply,real_inner_comm x (A.centered i)]
  ring

lemma arrayCovOp_quadratic (l:List (FiniteArrayItem I E))(x:E):
    inner ℝ x (arrayCovOp l x)=(l.map fun (A:FiniteArrayItem I E)=>A.var (innerSL ℝ x)).sum:=by
  induction l with
  |nil=>simp [arrayCovOp]
  |cons A l ih=>
    change inner ℝ x ((A.covOp+arrayCovOp l) x)=_
    rw [LinearMap.add_apply,inner_add_right,A.covOp_quadratic,ih,List.map_cons,List.sum_cons]
lemma arrayCovOp_symm (l:List (FiniteArrayItem I E)):(arrayCovOp l).IsSymmetric:=by
  induction l with
  |nil=>intro x y;simp [arrayCovOp]
  |cons A l ih=>
    intro x y
    change inner ℝ ((A.covOp+arrayCovOp l) x) y=inner ℝ x ((A.covOp+arrayCovOp l) y)
    simp only [LinearMap.add_apply,inner_add_left,inner_add_right,A.covOp_symm x y,ih x y]

lemma arrayCovOp_nonneg (l:List (FiniteArrayItem I E))(x:E):0 ≤ inner ℝ x (arrayCovOp l x):=by
  rw [arrayCovOp_quadratic]
  apply List.sum_nonneg
  intro z hz
  obtain ⟨A,hA,rfl⟩:=List.mem_map.mp hz
  exact A.var_nonneg _

variable [FiniteDimensional ℝ E] [CompleteSpace E]

def covBasis {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E)):OrthonormalBasis (Fin d) ℝ E:=
  (arrayCovOp_symm l).eigenvectorBasis hd
def covEigen {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E)):Fin d→ℝ:=
  (arrayCovOp_symm l).eigenvalues hd
lemma covEigen_nonneg {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E))(i:Fin d):
    0≤covEigen hd l i:=by
  have H:=arrayCovOp_nonneg l (covBasis hd l i)
  have he:arrayCovOp l (covBasis hd l i)=covEigen hd l i • covBasis hd l i:=(arrayCovOp_symm l).apply_eigenvectorBasis hd i
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,(covBasis hd l).orthonormal.1 i,one_pow,mul_one] at H
  exact H

lemma covSpectral_quadratic {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E))(x:E):
    inner ℝ x (arrayCovOp l x)=∑i,covEigen hd l i*(inner ℝ x (covBasis hd l i))^2:=by
  let b:=covBasis hd l
  have he:∀i,b.repr (arrayCovOp l x) i=covEigen hd l i*b.repr x i:=
    (arrayCovOp_symm l).eigenvectorBasis_apply_self_apply hd x
  calc
    _=inner ℝ x (∑i,b.repr (arrayCovOp l x) i • b i):=by rw [b.sum_repr]
    _=_:=by
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_smul_right,he,b.repr_apply_apply,real_inner_comm x (b i)]
      change _=covEigen hd l i*(inner ℝ x (b i))^2
      ring

lemma gaussian_measure_eq_of_dual_maps (μ ν:Measure E) [IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (h:∀L:E→L[ℝ]ℝ,μ.map L=ν.map L):μ=ν:=by
  apply Measure.ext_of_charFunDual
  funext L
  simp_rw [charFunDual_eq_charFun_map_one,h]

/-- Actual spectral diagonalization of the Gaussian law of the
finite-array replacement. The variances are the eigenvalues of
the true summed covariance operator, including zero eigenvalues. -/
theorem arrayGaussian_spectral {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E)):
    arrayGaussian l=gaussianFinite Finset.univ (covEigen hd l) (covBasis hd l):=by
  let b:=covBasis hd l
  let v:=covEigen hd l
  apply gaussian_measure_eq_of_dual_maps
  intro L
  rw [arrayGaussian_projection,gaussianFinite_projection _ _ _ (fun i _=>covEigen_nonneg hd l i)]
  let x: E:=(InnerProductSpace.toDual ℝ E).symm L
  have hL:innerSL ℝ x=L:=by
    ext y
    exact InnerProductSpace.toDual_symm_apply
  congr 2
  calc
    _=inner ℝ x (arrayCovOp l x):=by rw [arrayCovOp_quadratic,hL]
    _=∑i,v i*(inner ℝ x (b i))^2:=covSpectral_quadratic hd l x
    _=_:=by rw [←hL];rfl

end
end R339.CSWZ

end

/-! ## R339.CSWZGaussianProduct -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set Complex
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

def basisAssemble {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:Fin d→ℝ):E:=∑i,x i • b i

lemma basisAssemble_continuous {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E):Continuous (basisAssemble b):=by
  unfold basisAssemble
  fun_prop

lemma basisCoord_assemble {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:Fin d→ℝ)(i:Fin d):
    basisCoord b i (basisAssemble b x)=x i:=by
  rw [basisCoord_repr]
  unfold basisAssemble
  rw [b.sum_repr_symm (v:=WithLp.toLp 2 x),b.repr.apply_symm_apply]

def gaussianProduct {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ):Measure E:=
  (Measure.pi fun i=>gaussianReal 0 (v i).toNNReal).map (basisAssemble b)

instance gaussianProduct_probability {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ):
    IsProbabilityMeasure (gaussianProduct b v):=by
  unfold gaussianProduct
  exact (Measure.isProbabilityMeasure_map_iff (basisAssemble_continuous b).measurable.aemeasurable).mpr inferInstance

lemma gaussian_product_char {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(hv:∀i,0≤v i)(L:E→L[ℝ]ℝ):
    charFunDual (gaussianProduct b v) L=
      Complex.exp (-((∑i,v i*(L (b i))^2:ℝ):ℂ)/2):=by
  unfold gaussianProduct
  rw [charFunDual_apply,integral_map (by exact (basisAssemble_continuous b).measurable.aemeasurable) (by fun_prop)]
  have he:∀z:Fin d→ℝ,Complex.exp ((L (basisAssemble b z):ℂ)*Complex.I)=
      ∏i,Complex.exp ((z i*(L (b i)):ℝ)*Complex.I):=by
    intro z
    unfold basisAssemble
    simp only [map_sum,map_smul,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
    rw [Complex.exp_sum]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (fun i z=>Complex.exp ((z*(L (b i)):ℝ)*Complex.I))]
  have hfactor:∀i:Fin d,(∫z:ℝ,Complex.exp ((z*(L (b i)):ℝ)*Complex.I) ∂gaussianReal 0 (v i).toNNReal)=
      Complex.exp (-((v i*(L (b i))^2:ℝ):ℂ)/2):=by
    intro i
    have h:=charFun_gaussianReal (μ:=0) (v:=(v i).toNNReal) (L (b i))
    rw [charFun_apply] at h
    simp [Real.coe_toNNReal _ (hv i),mul_comm] at h
    simpa [Complex.ofReal_mul,Complex.ofReal_pow,mul_comm,neg_div] using h
  simp_rw [hfactor,←Complex.exp_sum]
  congr 1
  simp [Complex.ofReal_sum,Finset.sum_div,Finset.sum_neg_distrib,neg_div]

/-- The finite covariance Gaussian agrees exactly with a product
of independent one-dimensional Gaussians in any orthonormal
diagonal basis, by actual characteristic function uniqueness. -/
theorem gaussianFinite_product {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(hv:∀i,0≤v i):
    gaussianFinite Finset.univ v b=gaussianProduct b v:=by
  apply Measure.ext_of_charFunDual
  funext L
  rw [gaussian_product_char b v hv L,charFunDual_eq_charFun_map_one,gaussianFinite_projection _ _ _ (fun i _=>hv i),charFun_gaussianReal]
  simp [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _=>mul_nonneg (hv i) (sq_nonneg _)),neg_div]

/-- Genuine coordinate rectangle probabilities, including any
zero-variance coordinates and arbitrary measurable intervals. -/
theorem gaussianProduct_rectangle {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(s:Fin d→Set ℝ)
    (hs:∀i,MeasurableSet (s i)):
    gaussianProduct b v {x|∀i,basisCoord b i x∈s i}=∏i,gaussianReal 0 (v i).toNNReal (s i):=by
  have hM:MeasurableSet {x:E|∀i,basisCoord b i x∈s i}:=by
    have he:{x:E|∀i,basisCoord b i x∈s i}=⋂i,(basisCoord b i)⁻¹' s i:=by ext x;simp
    rw [he]
    exact MeasurableSet.iInter fun i=>(hs i).preimage (basisCoord b i).continuous.measurable
  unfold gaussianProduct
  rw [Measure.map_apply (basisAssemble_continuous b).measurable hM]
  have he:(basisAssemble b)⁻¹' {x:E|∀i,basisCoord b i x∈s i}=Set.pi Set.univ s:=by
    ext z
    simp [basisCoord_assemble,Set.mem_pi]
  rw [he,Measure.pi_pi]

end
end R339.CSWZ

end

/-! ## R339.CSWZFiniteEntropy -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

def shannon {I:Type*}(S:Finset I)(w:I→ℝ):ℝ:=∑x∈S,Real.negMulLog (w x)
def pushWeight {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(y:J):ℝ:=
  ∑x∈S.filter (fun x=>f x=y),w x

lemma pushWeight_nonneg {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)
    (hw:∀x∈S,0≤w x)(y:J):0≤pushWeight S w f y:=
  Finset.sum_nonneg fun x hx=>hw x (Finset.mem_filter.mp hx).1
lemma pushWeight_sum {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J):
    ∑y∈S.image f,pushWeight S w f y=∑x∈S,w x:=Finset.sum_fiberwise_of_maps_to (fun x hx=>Finset.mem_image_of_mem _ hx) w
lemma pushWeight_eq_zero_fiber {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)
    (hw:∀x∈S,0≤w x){y:J}(h:pushWeight S w f y=0):
    ∀x∈S.filter (fun x=>f x=y),w x=0:=by
  intro x hx
  apply le_antisymm _ (hw x (Finset.mem_filter.mp hx).1)
  have H:=Finset.single_le_sum (f:=w) (fun a ha=>hw a (Finset.mem_filter.mp ha).1) hx
  exact H.trans_eq h

lemma shannon_nonneg {I:Type*}(S:Finset I)(w:I→ℝ)(hw:∀x∈S,0≤w x)(hs:∑x∈S,w x=1):0≤ shannon S w:=by
  unfold shannon
  apply Finset.sum_nonneg
  intro x hx
  have H:w x≤1:=(Finset.single_le_sum hw hx).trans_eq hs
  exact Real.negMulLog_nonneg (hw x hx) H

lemma shannon_uniform {I:Type*}(S:Finset I)(hS:S.Nonempty):
    shannon S (fun _=>1/(S.card:ℝ))=Real.log S.card:=by
  have hC:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  unfold shannon
  rw [Finset.sum_const,nsmul_eq_mul,Real.negMulLog_eq_neg]
  dsimp
  rw [Real.log_div (by norm_num: (1:ℝ)≠0) hC.ne',Real.log_one,zero_sub]
  field_simp

theorem shannon_support_bound {I:Type*}(S:Finset I)(hS:S.Nonempty)(w:I→ℝ)
    (hw:∀x∈S,0≤w x)(hs:∑x∈S,w x=1):
    shannon S w≤Real.log S.card:=by
  have hC:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  have H:=Real.concaveOn_negMulLog.le_map_sum (t:=S) (w:=fun _=>1/(S.card:ℝ))
    (fun _ _=>by positivity) (by simp [nsmul_eq_mul,hC.ne']) (fun x hx=>hw x hx)
  have hSum:(∑x∈S,(1/(S.card:ℝ))*w x)=1/(S.card:ℝ):=by rw [←Finset.mul_sum,hs,mul_one]
  have hH: (1/(S.card:ℝ))*shannon S w≤Real.negMulLog (1/(S.card:ℝ)):=by
    unfold shannon
    rw [Finset.mul_sum]
    simpa only [smul_eq_mul,hSum] using H
  have hB:Real.negMulLog (1/(S.card:ℝ))=1/(S.card:ℝ)*Real.log S.card:=by
    rw [Real.negMulLog_eq_neg]
    dsimp
    rw [Real.log_div (by norm_num: (1:ℝ)≠0) hC.ne',Real.log_one,zero_sub]
    ring
  exact le_of_mul_le_mul_left (hH.trans_eq hB) (by positivity)

lemma finite_entropy_fiber {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)
    (hw:∀x∈S,0≤w x)(y:J):
    shannon (S.filter fun x=>f x=y) w=
      Real.negMulLog (pushWeight S w f y)+pushWeight S w f y*
        shannon (S.filter fun x=>f x=y) (fun x=>w x/pushWeight S w f y):=by
  let T:=S.filter fun x=>f x=y
  let c:=pushWeight S w f y
  have hc:0≤c:=pushWeight_nonneg S w f hw y
  by_cases h:c=0
  · have hZero:∀x∈T,w x=0:=pushWeight_eq_zero_fiber S w f hw h
    change shannon T w=Real.negMulLog c+c*shannon T (fun x=>w x/c)
    rw [h]
    simp only [zero_mul,Real.negMulLog_zero,add_zero]
    unfold shannon
    exact Finset.sum_eq_zero fun x hx=>by simp [hZero x hx]
  · have hc':0<c:=lt_of_le_of_ne hc (Ne.symm h)
    have hSum:∑x∈T,w x/c=1:=by rw [←Finset.sum_div];change c/c=1;exact div_self h
    have hEq:∀x∈T,Real.negMulLog (w x)=(w x/c)*Real.negMulLog c+c*Real.negMulLog (w x/c):=by
      intro x hx
      rw [←Real.negMulLog_mul c (w x/c)]
      congr 1
      field_simp
    change ∑x∈T,Real.negMulLog (w x)=Real.negMulLog c+c*(∑x∈T,Real.negMulLog (w x/c))
    rw [Finset.sum_congr rfl hEq,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,hSum,one_mul]

/-- Exact Shannon chain rule for finite actual pushforward weights,
including zero-mass fibers. No entropy monotonicity is assumed. -/
theorem shannon_chain {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(hw:∀x∈S,0≤w x):
    shannon S w=shannon (S.image f) (pushWeight S w f)+
      ∑y∈S.image f,pushWeight S w f y*shannon (S.filter fun x=>f x=y) (fun x=>w x/pushWeight S w f y):=by
  unfold shannon
  rw [←Finset.sum_fiberwise_of_maps_to (fun x hx=>Finset.mem_image_of_mem f hx)]
  simp_rw [show ∀y:J,(∑x∈S.filter (fun x=>f x=y),Real.negMulLog (w x))=Real.negMulLog (pushWeight S w f y)+pushWeight S w f y*∑x∈S.filter (fun x=>f x=y),Real.negMulLog (w x/pushWeight S w f y) from finite_entropy_fiber S w f hw,Finset.sum_add_distrib]

lemma shannon_conditional_nonneg {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(hw:∀x∈S,0≤w x)(y:J):
    0≤pushWeight S w f y*shannon (S.filter fun x=>f x=y) (fun x=>w x/pushWeight S w f y):=by
  let c:=pushWeight S w f y
  have hc:0≤c:=pushWeight_nonneg S w f hw y
  by_cases h:c=0
  · change 0≤c*_
    simp [h]
  · apply mul_nonneg hc
    apply shannon_nonneg
    · intro x hx
      exact div_nonneg (hw x (Finset.mem_filter.mp hx).1) hc
    · rw [←Finset.sum_div]
      exact div_self h

theorem shannon_push_le {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(hw:∀x∈S,0≤w x):
    shannon (S.image f) (pushWeight S w f)≤ shannon S w:=by
  rw [shannon_chain S w f hw]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _=>shannon_conditional_nonneg S w f hw y)

theorem shannon_mixture_concave {I J:Type*}(S:Finset I)(T:Finset J)(w:I→J→ℝ)(p:I→ℝ)
    (hp:∀i∈S,0≤p i)(hSum:∑i∈S,p i=1)(hw:∀i∈S,∀j∈T,0≤w i j):
    (∑i∈S,p i*shannon T (w i))≤ shannon T (fun j=>∑i∈S,p i*w i j):=by
  unfold shannon
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum (t:=S) hp hSum (fun i hi=>hw i hi j hj)
end
end R339.CSWZ

end

/-! ## R339.CSWZEntropyComponents -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000
local instance (priority := 2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
local instance (priority := 2000) {d:ℕ}:DecidableEq (Param d):=Classical.decEq _

lemma pushWeight_comp {I J K:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(g:J→K)(z:K):
    pushWeight (S.image f) (pushWeight S w f) g z=pushWeight S w (g∘f) z:=by
  let T:=S.filter fun x=>g (f x)=z
  have hT:T.image f=(S.image f).filter fun y=>g y=z:=by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
    · intro hy
      obtain ⟨hyI,hyE⟩:=Finset.mem_filter.mp hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hyI
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,hyE⟩)
  unfold pushWeight
  rw [←hT]
  change (∑y∈T.image f,∑x∈S.filter (fun x=>f x=y),w x)=∑x∈T,w x
  rw [←Finset.sum_fiberwise_of_maps_to (fun x hx=>Finset.mem_image_of_mem f hx)]
  apply Finset.sum_congr rfl
  intro y hy
  have hy':y∈(S.image f).filter (fun y=>g y=z):=hT ▸ hy
  have hyE:g y=z:=(Finset.mem_filter.mp hy').2
  have he:S.filter (fun x=>f x=y)=T.filter (fun x=>f x=y):=by
    ext x
    simp only [T,Finset.mem_filter]
    constructor
    · intro h
      exact ⟨⟨h.1,h.2.symm ▸ hyE⟩,h.2⟩
    · exact fun h=>⟨h.1.1,h.2⟩
  rw [he]

def partitionEntropy {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J):ℝ:=
  shannon (S.image f) (pushWeight S w f)

def conditionalFineEntropy {I J K:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(g:J→K)(z:K):ℝ:=
    shannon ((S.image f).filter fun y=>g y=z)
      (fun y=>pushWeight S w f y/pushWeight S w (g∘f) z)

theorem nested_partition_chain {I J K:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(g:J→K)
    (hw:∀x∈S,0≤w x):
    partitionEntropy S w f=partitionEntropy S w (g∘f)+
      ∑z∈S.image (g∘f),pushWeight S w (g∘f) z*conditionalFineEntropy S w f g z:=by
  unfold partitionEntropy conditionalFineEntropy
  have H:=shannon_chain (S.image f) (pushWeight S w f) g (fun y hy=>pushWeight_nonneg S w f hw y)
  have hf:pushWeight (S.image f) (pushWeight S w f) g=pushWeight S w (g∘f):=funext (pushWeight_comp S w f g)
  simp_rw [hf,Finset.image_image] at H
  exact H

-- Literal dyadic cube components and their actual coarse partition.
def gridParentCode {d i j:ℕ}(u:Lattice d):Lattice d:=gridIndex (dyScale i) (gridCenter (dyScale j) u)

lemma gridIndex_parent_comp {d i j:ℕ}(hij:i≤j)(x:Param d):
    gridParentCode (i:=i) (j:=j) (gridIndex (dyScale j) x)=gridIndex (dyScale i) x:=by
  apply gridCenter_injective (dyScale_pos i)
  exact snap_nested hij x

def dyadicEntropy {d:ℕ}(P:Finset (Param d))(w:Param d→ℝ)(j:ℕ):ℝ:=
  partitionEntropy P w (gridIndex (dyScale j))

def dyadicComponentFineEntropy {d:ℕ}(P:Finset (Param d))(w:Param d→ℝ)(i j:ℕ)(u:Lattice d):ℝ:=
  conditionalFineEntropy P w (gridIndex (dyScale j)) (gridParentCode (i:=i) (j:=j)) u

/-- Actual Haar-aligned dyadic partition chain rule, including all
zero-mass cells. This is the exact finite mass version of Hochman's
local-entropy averages, with renormalized children represented by
integer cube addresses. -/
theorem dyadic_entropy_chain {d:ℕ}(P:Finset (Param d))(w:Param d→ℝ)
    (hw:∀p∈P,0≤w p){i j:ℕ}(hij:i≤j):
    dyadicEntropy P w j=dyadicEntropy P w i+
      ∑u∈P.image (gridIndex (dyScale i)),pushWeight P w (gridIndex (dyScale i)) u*dyadicComponentFineEntropy P w i j u:=by
  have he:gridParentCode (d:=d) (i:=i) (j:=j)∘gridIndex (dyScale j)=gridIndex (dyScale i):=funext (gridIndex_parent_comp hij)
  have H:=nested_partition_chain P w (gridIndex (dyScale j)) (gridParentCode (i:=i) (j:=j)) hw
  -- Rewrite the exact pushforward in all component denominators.
  unfold conditionalFineEntropy at H
  simp_rw [he] at H
  unfold dyadicEntropy dyadicComponentFineEntropy conditionalFineEntropy
  simp_rw [he]
  exact H

def scaleEntropyIncrement {d:ℕ}(P:Finset (Param d))(w:Param d→ℝ)(i j:ℕ):ℝ:=
  ∑u∈P.image (gridIndex (dyScale i)),pushWeight P w (gridIndex (dyScale i)) u*dyadicComponentFineEntropy P w i j u

lemma local_entropy_sum {d:ℕ}(P:Finset (Param d))(w:Param d→ℝ)(hw:∀p∈P,0≤w p)(L S:ℕ):
    dyadicEntropy P w (L*S)=dyadicEntropy P w 0+∑s∈Finset.range S,scaleEntropyIncrement P w (L*s) (L*(s+1)):=by
  induction S with
  |zero=>simp
  |succ S ih=>
    rw [Finset.sum_range_succ,←add_assoc,←ih]
    exact dyadic_entropy_chain P w hw (Nat.mul_le_mul_left _ (Nat.le_succ _))

lemma unit_half_entropy_zero {d:ℕ}(P:Finset (Param d))(hP:P.Nonempty)(w:Param d→ℝ)
    (hw:∀p∈P,0≤w p)(hProb:∑p∈P,w p=1)(hCube:∀p∈P,∀i,0≤p i∧p i<1):
    dyadicEntropy P w 0=0:=by
  have he:∀p∈P,gridIndex (dyScale 0) p=0:=by
    intro p hp
    funext i
    change ⌊p i/dyScale 0⌋=0
    have H:dyScale 0=1:=by simp [dyScale]
    rw [H,div_one]
    exact Int.floor_eq_zero_iff.mpr ⟨(hCube p hp i).1,(hCube p hp i).2⟩
  have hIm:P.image (gridIndex (dyScale 0))={0}:=by
    ext u
    constructor
    · intro hu
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hu
      exact Finset.mem_singleton.mpr (he p hp)
    · intro hu
      obtain ⟨p,hp⟩:=hP
      exact Finset.mem_image.mpr ⟨p,hp,(he p hp).trans (Finset.mem_singleton.mp hu).symm⟩
  unfold dyadicEntropy partitionEntropy shannon
  rw [hIm,Finset.sum_singleton]
  have H:pushWeight P w (gridIndex (dyScale 0)) 0=1:=by
    have HH:=pushWeight_sum P w (gridIndex (dyScale 0))
    rwa [hIm,Finset.sum_singleton,hProb] at HH
  simp [H]

/-- Shmerkin Lemma 3.1's normalized entropy identity, actual finite
dyadic components in the half-open unit cube. L,S positive. -/
theorem normalized_local_entropy_average {d:ℕ}(P:Finset (Param d))(hP:P.Nonempty)(w:Param d→ℝ)
    (hw:∀p∈P,0≤w p)(hProb:∑p∈P,w p=1)(hCube:∀p∈P,∀i,0≤p i∧p i<1)
    (L S:ℕ)(hL:0<L)(hS:0<S):
    dyadicEntropy P w (L*S)/((L*S:ℕ):ℝ)/Real.log 2=
      (∑s∈Finset.range S,scaleEntropyIncrement P w (L*s) (L*(s+1))/(L:ℝ)/Real.log 2)/(S:ℝ):=by
  rw [local_entropy_sum P w hw L S,unit_half_entropy_zero P hP w hw hProb hCube,zero_add]
  rw [←Finset.sum_div,←Finset.sum_div]
  push_cast
  ring
end
end R339.CSWZ

end

/-! ## R339.CSWZEntropyIncrement -/

@[expose] public section
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

lemma shannon_lower_small_atoms {I:Type*}(S:Finset I)(w:I→ℝ)(hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1)
    (a:ℝ)(ha:∀i∈S,w i≤Real.exp (-a)):
    a≤ shannon S w:=by
  calc
    _=∑i∈S,a*w i:=by rw [←Finset.mul_sum,hS,mul_one]
    _≤_:=by
      unfold shannon
      apply Finset.sum_le_sum
      intro i hi
      by_cases h0:w i=0
      · simp [h0]
      have hp:0<w i:=lt_of_le_of_ne (hw i hi) (Ne.symm h0)
      have hLog:Real.log (w i)≤-a:=by
        rw [←Real.log_exp (-a)]
        exact Real.log_le_log hp (ha i hi)
      rw [Real.negMulLog_eq_neg]
      dsimp
      nlinarith [mul_le_mul_of_nonneg_right hLog hp.le]

/-- A genuine entropy increment paid by the mass of the coarse
cells in which every fine atom is at most e^(-a) times its coarse
mass. This is the Gaussian block entropy receiver. -/
theorem shannon_increment_good_cells {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)
    (hw:∀i∈S,0≤w i)(G:Finset J)(hG:G⊆S.image f){a:ℝ}(ha:0≤a)
    (hSmall:∀j∈G,∀i∈S,f i=j→w i≤Real.exp (-a)*pushWeight S w f j):
    a*(∑j∈G,pushWeight S w f j)≤ shannon S w-shannon (S.image f) (pushWeight S w f):=by
  rw [shannon_chain S w f hw,add_sub_cancel_left]
  rw [Finset.mul_sum]
  calc
    _≤∑j∈G,pushWeight S w f j*shannon (S.filter fun i=>f i=j) (fun i=>w i/pushWeight S w f j):=by
      apply Finset.sum_le_sum
      intro j hj
      have hc:0≤pushWeight S w f j:=pushWeight_nonneg S w f hw j
      by_cases h0:pushWeight S w f j=0
      · simp [h0]
      have hc':0<pushWeight S w f j:=lt_of_le_of_ne hc (Ne.symm h0)
      rw [mul_comm a]
      apply mul_le_mul_of_nonneg_left _ hc
      refine shannon_lower_small_atoms _ _ (fun i hi=>div_nonneg (hw i (Finset.mem_filter.mp hi).1) hc) ?_ a ?_
      · rw [←Finset.sum_div];change pushWeight S w f j/pushWeight S w f j=1;exact div_self h0
      · intro i hi
        exact (div_le_iff₀ hc').mpr (hSmall j hj i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hG fun j _ _=>shannon_conditional_nonneg S w f hw j

/-- Uniform continuity of finite Shannon entropy with a prescribed
cardinality bound; applies to actual probability weights of any
finite measurable partition. Handles zero atoms without log issues. -/
theorem shannon_uniform_closeness (N:ℕ){ε:ℝ}(hε:0<ε):
    ∃δ:ℝ,0<δ∧∀{I:Type*}(S:Finset I)(hN:S.card≤N)(w v:I→ℝ),
      (∀i∈S,w i∈Icc (0:ℝ) 1)→(∀i∈S,v i∈Icc (0:ℝ) 1)→
      (∀i∈S,|w i-v i|<δ)→|shannon S w-shannon S v|<ε:=by
  have hδ0:0<ε/((N:ℝ)+1):=by positivity
  obtain ⟨δ,hδ,hδprop⟩:=Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn) _ hδ0
  refine ⟨δ,hδ,?_⟩
  intro I S hN w v hw hv hClose
  unfold shannon
  rw [←Finset.sum_sub_distrib]
  calc
    _≤∑i∈S,|Real.negMulLog (w i)-Real.negMulLog (v i)|:=Finset.abs_sum_le_sum_abs ..
    _≤∑_i∈S,ε/((N:ℝ)+1):=Finset.sum_le_sum fun i hi=>by
      have H:=hδprop (w i) (hw i hi) (v i) (hv i hi) (by simpa [Real.dist_eq] using hClose i hi)
      exact (by simpa [Real.dist_eq] using H : |Real.negMulLog (w i)-Real.negMulLog (v i)|<ε/((N:ℝ)+1)).le
    _=((S.card:ℝ))* (ε/((N:ℝ)+1)):=by simp
    _≤(N:ℝ)*(ε/((N:ℝ)+1)):=mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hδ0.le
    _<ε:=by rw [←mul_div_assoc];apply (div_lt_iff₀ (show 0<(N:ℝ)+1 by positivity)).mpr;nlinarith

lemma shannon_conditional_upper {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(hw:∀i∈S,0≤w i)
    (j:J){K:ℕ}(hK:0<K)(hCard:(S.filter fun i=>f i=j).card≤K):
    pushWeight S w f j*shannon (S.filter fun i=>f i=j) (fun i=>w i/pushWeight S w f j)≤
      pushWeight S w f j*Real.log K:=by
  let c:=pushWeight S w f j
  have hc:0≤c:=pushWeight_nonneg S w f hw _
  by_cases h0:c=0
  · simp [←show c=pushWeight S w f j from rfl,h0]
  have hc':0<c:=lt_of_le_of_ne hc (Ne.symm h0)
  have hN:(S.filter fun i=>f i=j).Nonempty:=by
    by_contra hn
    have he: S.filter (fun i=>f i=j)=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    exact h0 (by unfold c pushWeight;rw [he,Finset.sum_empty])
  apply mul_le_mul_of_nonneg_left _ hc
  refine (shannon_support_bound _ hN _ (fun i hi=>div_nonneg (hw i (Finset.mem_filter.mp hi).1) hc) ?_).trans ?_
  · rw [←Finset.sum_div];change c/c=1;exact div_self h0
  · exact Real.log_le_log (by exact_mod_cast hN.card_pos) (by exact_mod_cast hCard)

/-- Finite Shannon entropy of a joint partition exceeds a coarse
partition by at most log K when every coarse atom has at most K
occupied joint subatoms. This is used for rotated/translated
grid comparison. -/
theorem shannon_bounded_refinement {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)
    (hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1){K:ℕ}(hK:0<K)
    (hCard:∀j∈S.image f,(S.filter fun i=>f i=j).card≤K):
    shannon S w-shannon (S.image f) (pushWeight S w f)≤Real.log K:=by
  rw [shannon_chain S w f hw,add_sub_cancel_left]
  calc
    _≤∑j∈S.image f,pushWeight S w f j*Real.log K:=Finset.sum_le_sum fun j hj=>shannon_conditional_upper S w f hw j hK (hCard j hj)
    _=_:=by rw [←Finset.sum_mul,pushWeight_sum,hS,one_mul]
end
end R339.CSWZ

end

/-! ## R339.CSWZMeasurePartition -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory Finset Set
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 3000000

structure FiniteCells (I E:Type*) [MeasurableSpace E] where
  cell:I→Set E
  measurable:∀i,MeasurableSet (cell i)
  disjoint:Pairwise (fun i j=>Disjoint (cell i) (cell j))
  cover:⋃i,cell i=Set.univ

variable {E I J:Type*} [MeasurableSpace E] [Fintype I] [Fintype J]

def cellWeight (μ:Measure E)(P:FiniteCells I E)(i:I):ℝ:=(μ (P.cell i)).toReal
def cellEntropy (μ:Measure E)(P:FiniteCells I E):ℝ:=shannon Finset.univ (cellWeight μ P)

lemma cellWeight_nonneg (μ:Measure E)(P:FiniteCells I E)(i:I):0≤cellWeight μ P i:=ENNReal.toReal_nonneg
lemma cellWeight_le_one (μ:Measure E)[IsProbabilityMeasure μ](P:FiniteCells I E)(i:I):cellWeight μ P i≤1:=by
  unfold cellWeight
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr (by rw [←measure_univ (μ:=μ)];exact measure_mono (subset_univ _))
lemma cellWeight_sum (μ:Measure E)[IsProbabilityMeasure μ](P:FiniteCells I E):
    ∑i,cellWeight μ P i=1:=by
  unfold cellWeight
  rw [←ENNReal.toReal_sum (fun i hi=>measure_ne_top _ _),←measure_biUnion_finset
    (fun i _ j _ hne=>P.disjoint hne) (fun i hi=>P.measurable i)]
  simpa [P.cover]

def refinesCells (P:FiniteCells I E)(Q:FiniteCells J E)(f:I→J):Prop:=
  ∀i,P.cell i⊆Q.cell (f i)

lemma refinesCells_union (P:FiniteCells I E)(Q:FiniteCells J E)(f:I→J)(hR:refinesCells P Q f)(j:J):
    Q.cell j=⋃i∈Finset.univ.filter (fun i=>f i=j),P.cell i:=by
  ext x
  simp only [Set.mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hx
    have hU:x∈⋃i,P.cell i:=by rw [P.cover];trivial
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hU
    have hf:f i=j:=by
      by_contra hn
      exact Set.disjoint_left.mp (Q.disjoint hn) (hR i hi) hx
    exact ⟨i,hf,hi⟩
  · rintro ⟨i,rfl,hi⟩
    exact hR i hi

lemma refinesCells_mass (μ:Measure E)[IsFiniteMeasure μ](P:FiniteCells I E)(Q:FiniteCells J E)(f:I→J)
    (hR:refinesCells P Q f)(j:J):
    pushWeight Finset.univ (cellWeight μ P) f j=cellWeight μ Q j:=by
  unfold pushWeight cellWeight
  rw [←ENNReal.toReal_sum (fun i hi=>measure_ne_top _ _),←measure_biUnion_finset
    (fun i _ j _ hne=>P.disjoint hne) (fun i hi=>P.measurable i),←refinesCells_union P Q f hR j]

lemma refinesCells_empty_outside (μ:Measure E)[IsFiniteMeasure μ](P:FiniteCells I E)(Q:FiniteCells J E)(f:I→J)
    (hR:refinesCells P Q f)(j:J)(hj:j∉Finset.univ.image f):cellWeight μ Q j=0:=by
  rw [←refinesCells_mass μ P Q f hR]
  unfold pushWeight
  have he:Finset.univ.filter (fun i=>f i=j)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
  rw [he,Finset.sum_empty]

lemma refinesCells_entropy (μ:Measure E)[IsFiniteMeasure μ](P:FiniteCells I E)(Q:FiniteCells J E)(f:I→J)
    (hR:refinesCells P Q f):
    shannon (Finset.univ.image f) (pushWeight Finset.univ (cellWeight μ P) f)=cellEntropy μ Q:=by
  unfold cellEntropy shannon
  simp_rw [refinesCells_mass μ P Q f hR]
  exact Finset.sum_subset (Finset.subset_univ _) fun j hj hnot=>by rw [refinesCells_empty_outside μ P Q f hR j hnot,Real.negMulLog_zero]

theorem cell_entropy_refinement_monotone (μ:Measure E)[IsFiniteMeasure μ](P:FiniteCells I E)(Q:FiniteCells J E)(f:I→J)
    (hR:refinesCells P Q f):cellEntropy μ Q≤cellEntropy μ P:=by
  rw [←refinesCells_entropy μ P Q f hR]
  exact shannon_push_le _ _ _ (fun i _=>cellWeight_nonneg μ P i)

theorem cell_entropy_good_increment (μ:Measure E)[IsProbabilityMeasure μ](P:FiniteCells I E)(Q:FiniteCells J E)
    (f:I→J)(hR:refinesCells P Q f)(G:Finset J){a:ℝ}(ha:0≤a)
    (hSmall:∀j∈G,∀i:I,f i=j→cellWeight μ P i≤Real.exp (-a)*cellWeight μ Q j):
    a*(∑j∈G,cellWeight μ Q j)≤cellEntropy μ P-cellEntropy μ Q:=by
  let G':=G∩(Finset.univ.image f)
  have hE:∑j∈G',cellWeight μ Q j=∑j∈G,cellWeight μ Q j:=by
    apply Finset.sum_subset Finset.inter_subset_left
    intro j hj hnot
    apply refinesCells_empty_outside μ P Q f hR
    intro hi
    exact hnot (Finset.mem_inter.mpr ⟨hj,hi⟩)
  have hSum:∑j∈G',pushWeight Finset.univ (cellWeight μ P) f j=∑j∈G',cellWeight μ Q j:=by simp_rw [refinesCells_mass μ P Q f hR]
  rw [←hE,←refinesCells_entropy μ P Q f hR,←hSum]
  exact shannon_increment_good_cells _ _ f (fun i _=>cellWeight_nonneg μ P i) G' Finset.inter_subset_right ha
    (fun j hj i hi he=>by rw [refinesCells_mass μ P Q f hR];exact hSmall j (Finset.mem_inter.mp hj).1 i he)

theorem cell_entropy_bounded_refinement (μ:Measure E)[IsProbabilityMeasure μ](P:FiniteCells I E)(Q:FiniteCells J E)
    (f:I→J)(hR:refinesCells P Q f){K:ℕ}(hK:0<K)
    (hCard:∀j:J,(Finset.univ.filter fun i=>f i=j).card≤K):
    cellEntropy μ P-cellEntropy μ Q≤Real.log K:=by
  rw [←refinesCells_entropy μ P Q f hR]
  exact shannon_bounded_refinement _ _ _ (fun i _=>cellWeight_nonneg μ P i) (cellWeight_sum μ P) hK (fun j hj=>hCard j)

end
end R339.CSWZ

end

/-! ## R339.CSWZGaussianCellBounds -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 3000000

lemma gaussian_density_ratio {v:ℝ≥0}(hv:0<v){x y T h:ℝ}
    (hT:0≤T)(hh:0≤h)(hx:|x|≤T)(hy:|y|≤T)(hxy:|x-y|≤h)(hBudget:T*h≤v):
    gaussianPDFReal 0 v x≤Real.exp 1*gaussianPDFReal 0 v y:=by
  have hv':0<(v:ℝ):=by exact_mod_cast hv
  have hDiff:y^2-x^2≤2*T*h:=by
    have h1:|y-x|≤h:=by rw [abs_sub_comm];exact hxy
    have h2:|y+x|≤2*T:=(abs_add_le _ _).trans (by linarith)
    calc
      _=(y-x)*(y+x):=by ring
      _≤|(y-x)*(y+x)|:=le_abs_self _
      _=|y-x| * |y+x|:=abs_mul _ _
      _≤h*(2*T):=mul_le_mul h1 h2 (abs_nonneg _) hh
      _=_:=by ring
  have hExp:-(x^2)/(2*(v:ℝ))≤1+(-(y^2)/(2*(v:ℝ))):=by
    have H: y^2-x^2≤2*(v:ℝ):=hDiff.trans (by linarith)
    calc
      _≤(2*(v:ℝ)-y^2)/(2*(v:ℝ)):=div_le_div_of_nonneg_right (by linarith) (by positivity)
      _=_:=by field_simp [hv'.ne'];ring
  rw [gaussianPDFReal_def]
  simp only [sub_zero]
  calc
    _≤(Real.sqrt (2*Real.pi*v))⁻¹*Real.exp (1+(-(y^2)/(2*(v:ℝ)))):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _=_:=by rw [Real.exp_add];ring

lemma gaussian_real_measure_integral {v:ℝ≥0}(hv:0<v)(s:Set ℝ):
    (gaussianReal 0 v s).toReal=∫x in s,gaussianPDFReal 0 v x:=by
  rw [gaussianReal_apply_eq_integral 0 hv.ne',ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg _ _)

lemma gauss_integral_Ico_const (a b C:ℝ)(hab:a≤b):
    (∫_:ℝ in Ico a b,C)= (b-a)*C:=by rw [setIntegral_const,Real.volume_real_Ico_of_le hab,smul_eq_mul]

lemma gaussian_interval_density_compare {v:ℝ≥0}(hv:0<v){a b c e T:ℝ}
    (hab:a<b)(hce:c≤e)(hac:a≤c)(heb:e≤b)(hT:0≤T)
    (ha: -T≤a)(hb:b≤T)(hBudget:T*(b-a)≤v):
    (gaussianReal 0 v (Ico c e)).toReal≤
      Real.exp 1*((e-c)/(b-a))*(gaussianReal 0 v (Ico a b)).toReal:=by
  rw [gaussian_real_measure_integral hv,gaussian_real_measure_integral hv]
  let p:=gaussianPDFReal 0 v
  let M:=∫y in Ico a b,p y
  have hP (x:ℝ)(hx:x∈Ico c e):p x≤Real.exp 1*M/(b-a):=by
    have hBound:∀y∈Ico a b,p x≤Real.exp 1*p y:=by
      intro y hy
      refine gaussian_density_ratio hv hT (by linarith) ?_ ?_ ?_ hBudget
      · rw [abs_le];constructor <;> linarith [hx.1,hx.2]
      · rw [abs_le];constructor <;> linarith [hy.1,hy.2]
      · rw [abs_le];constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    have H:=setIntegral_mono_on (integrableOn_const (C:=p x) (by simp [Real.volume_Ico]))
      ((integrable_gaussianPDFReal 0 v).restrict.const_mul (Real.exp 1)) measurableSet_Ico hBound
    rw [gauss_integral_Ico_const a b _ hab.le,integral_const_mul] at H
    exact (le_div_iff₀ (by linarith:0<b-a)).mpr (by linarith [H])
  have H:=setIntegral_mono_on (integrable_gaussianPDFReal 0 v).restrict
    (integrableOn_const (C:=Real.exp 1*M/(b-a)) (by simp [Real.volume_Ico])) measurableSet_Ico hP
  rw [gauss_integral_Ico_const c e _ hce] at H
  change _≤Real.exp 1*((e-c)/(b-a))*M
  calc
    _≤(e-c)*(Real.exp 1*M/(b-a)):=H
    _=_:=by ring

/-- Uniform scalar density bound away from the origin, valid
even as the Gaussian variance goes to zero through positive
values. This permits fixed grids avoiding the origin. -/
lemma gaussian_density_away {v:ℝ≥0}(hv:0<v)(x:ℝ)(hx:x≠0):
    gaussianPDFReal 0 v x≤1/|x|:=by
  have hv':0<(v:ℝ):=by exact_mod_cast hv
  let s:=Real.sqrt (v:ℝ)
  have hs:0< s:=Real.sqrt_pos_of_pos hv'
  have hs2:s^2=(v:ℝ):=Real.sq_sqrt hv'.le
  let t:=|x|/s
  have ht:0<t:=div_pos (abs_pos.mpr hx) hs
  have ht2:t^2/2=x^2/(2*(v:ℝ)):=by unfold t;rw [div_pow,sq_abs,hs2];ring
  have hE:t≤Real.exp (t^2/2):=by
    exact (by nlinarith [sq_nonneg (t-1)] : t≤1+t^2/2).trans (by simpa [add_comm] using Real.add_one_le_exp (t^2/2))
  have hExp:Real.exp (-(x^2)/(2*(v:ℝ)))≤1/t:=by
    rw [show -(x^2)/(2*(v:ℝ))= -(t^2/2) by rw [ht2];ring,Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) ht).mpr hE
  have hS:s≤Real.sqrt (2*Real.pi*v):=Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  rw [gaussianPDFReal_def]
  simp only [sub_zero]
  calc
    _≤ s⁻¹*(1/t):=mul_le_mul ((inv_le_inv₀ (Real.sqrt_pos_of_pos (by positivity)) hs).mpr hS) hExp (by positivity) (by positivity)
    _=_:=by unfold t;field_simp [(abs_pos.mpr hx).ne',hs.ne']

/-- Uniform boundary-strip mass at a nonzero grid boundary,
including a zero-variance Gaussian. -/
theorem gaussian_boundary_strip (v:ℝ≥0){a δ η:ℝ}(hη:0<η)(ha:η≤|a|)(hδ:0≤δ)(hδsmall:δ≤η/2):
    (gaussianReal 0 v (Icc (a-δ) (a+δ))).toReal≤4*δ/η:=by
  have hAway:∀x∈Icc (a-δ) (a+δ),η/2≤|x|:=by
    intro x hx
    have hAX:|a-x|≤δ:=by rw [abs_le];constructor <;> linarith [hx.1,hx.2]
    have HA:|a|≤|a-x|+|x|:=by convert abs_add_le (a-x) x using 1;ring
    linarith
  by_cases hv:v=0
  · rw [hv,gaussianReal_zero_var]
    have hNot: (0:ℝ)∉Icc (a-δ) (a+δ):=by
      intro h;have H:=hAway 0 h;simp at H;linarith
    rw [Measure.dirac_apply' _ measurableSet_Icc]
    simp [hNot]
    positivity
  have hv':0<v:=lt_of_le_of_ne (zero_le) (Ne.symm hv)
  rw [gaussian_real_measure_integral hv']
  have hBound:∀x∈Icc (a-δ) (a+δ),gaussianPDFReal 0 v x≤2/η:=by
    intro x hx
    have hX:0 < |x|:=by linarith [hAway x hx]
    refine (gaussian_density_away hv' x (abs_pos.mp hX)).trans ?_
    rw [one_div,show 2/η=1/(η/2) by ring,one_div]
    exact (inv_le_inv₀ hX (by positivity:0<η/2)).mpr (hAway x hx)
  have H:=setIntegral_mono_on (integrable_gaussianPDFReal 0 v).restrict
    (integrableOn_const (C:=2/η) (by simp [Real.volume_Icc])) measurableSet_Icc hBound
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul] at H
  exact H.trans_eq (by ring)

end
end R339.CSWZ

end

/-! ## R339.CSWZGridPartition -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

def lineGridCell (a h:ℝ)(i:ℕ):Set ℝ:=Ico (a+i*h) (a+(i+1)*h)
lemma lineGridCell_measurable (a h:ℝ)(i:ℕ):MeasurableSet (lineGridCell a h i):=measurableSet_Ico
lemma lineGridCell_disjoint (a:ℝ){h:ℝ}(hh:0<h):Pairwise (fun i j:ℕ=>Disjoint (lineGridCell a h i) (lineGridCell a h j)):=by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  change a+(i:ℝ)*h ≤ x∧x<a+((i:ℝ)+1)*h at hx
  change a+(j:ℝ)*h ≤ x∧x<a+((j:ℝ)+1)*h at hy
  rcases Nat.lt_or_gt_of_ne hne with H|H
  · have H':(i:ℝ)+1 ≤ j:=by exact_mod_cast (Nat.succ_le_of_lt H)
    linarith [mul_le_mul_of_nonneg_right H' hh.le,hx.2,hy.1]
  · have H':(j:ℝ)+1 ≤ i:=by exact_mod_cast (Nat.succ_le_of_lt H)
    linarith [mul_le_mul_of_nonneg_right H' hh.le,hy.2,hx.1]

lemma lineGridCell_subset (a:ℝ){h:ℝ}(hh:0<h){N:ℕ}(i:Fin N):
    lineGridCell a h i ⊆ Ico a (a+N*h):=by
  intro x hx
  change a+(i.val:ℝ)*h ≤ x∧x<a+((i.val:ℝ)+1)*h at hx
  constructor
  · linarith [hx.1,show 0 ≤ (i.val:ℝ)*h by positivity]
  · have H:(i.val:ℝ)+1 ≤ N:=by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    linarith [hx.2,mul_le_mul_of_nonneg_right H hh.le]

lemma lineGridCell_cover (a:ℝ){h:ℝ}(hh:0<h)(N:ℕ):
    (⋃i:Fin N,lineGridCell a h i)=Ico a (a+N*h):=by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
    exact lineGridCell_subset a hh i hi
  · intro hx
    let t:ℝ:=(x-a)/h
    have ht:0 ≤ t:=div_nonneg (sub_nonneg.mpr hx.1) hh.le
    have htN:t<N:=(div_lt_iff₀ hh).mpr (by linarith [hx.2])
    let i:Fin N:=⟨⌊t⌋₊,(Nat.floor_lt ht).mpr htN⟩
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    have h1:((⌊t⌋₊:ℕ):ℝ) ≤ t:=Nat.floor_le ht
    have h2:t<((⌊t⌋₊:ℕ):ℝ)+1:=Nat.lt_floor_add_one t
    change a+((⌊t⌋₊:ℕ):ℝ)*h ≤ x∧x<a+(((⌊t⌋₊:ℕ):ℝ)+1)*h
    exact ⟨by linarith [(le_div_iff₀ hh).mp h1],by linarith [(div_lt_iff₀ hh).mp h2]⟩

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

def rectGridCell {d N:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a h:ℝ)(i:Fin d→Fin N):Set E:=
  {x|∀j,basisCoord b j x∈lineGridCell a h (i j)}
def rectGridBox {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a h:ℝ)(N:ℕ):Set E:=
  {x|∀j,basisCoord b j x∈Ico a (a+N*h)}

lemma rectGridCell_measurable {d N:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a h:ℝ)(i:Fin d→Fin N):
    MeasurableSet (rectGridCell b a h i):=by
  have he:rectGridCell b a h i=⋂j,(basisCoord b j)⁻¹' lineGridCell a h (i j):=by ext x;simp [rectGridCell]
  rw [he]
  exact MeasurableSet.iInter fun j=>(lineGridCell_measurable a h (i j)).preimage (basisCoord b j).continuous.measurable

lemma rectGridCell_cover {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(N:ℕ):
    (⋃i:Fin d→Fin N,rectGridCell b a h i)=rectGridBox b a h N:=by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
    exact fun j=>lineGridCell_subset a hh (i j) (hi j)
  · intro hx
    have H:∀j:Fin d,∃i:Fin N,basisCoord b j x∈lineGridCell a h i:=by
      intro j
      have H:basisCoord b j x∈⋃i:Fin N,lineGridCell a h i:=by rw [lineGridCell_cover a hh];exact hx j
      exact Set.mem_iUnion.mp H
    choose i hi using H
    exact Set.mem_iUnion.mpr ⟨i,hi⟩

def rectGridPartition {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(N:ℕ):
    FiniteCells (Option (Fin d→Fin N)) E where
  cell:=fun
    | some i=>rectGridCell b a h i
    | none=>(rectGridBox b a h N)ᶜ
  measurable:=by
    intro i
    cases i with
    | none=>
      change MeasurableSet (rectGridBox b a h N)ᶜ
      rw [←rectGridCell_cover b a hh]
      exact (MeasurableSet.iUnion (rectGridCell_measurable b a h)).compl
    | some i=>exact rectGridCell_measurable b a h i
  disjoint:=by
    intro i j hij
    cases i with
    | none=>
      cases j with
      | none=>exact (hij rfl).elim
      | some j=>
        apply Set.disjoint_left.mpr
        intro x hx hy
        exact hx (fun k=>lineGridCell_subset a hh (j k) (hy k))
    | some i=>
      cases j with
      | none=>
        apply Set.disjoint_left.mpr
        intro x hx hy
        exact hy (fun k=>lineGridCell_subset a hh (i k) (hx k))
      | some j=>
        apply Set.disjoint_left.mpr
        intro x hx hy
        have hne:i≠j:=fun H=>hij (congrArg some H)
        obtain ⟨k,hk⟩:=Function.ne_iff.mp hne
        exact Set.disjoint_left.mp (lineGridCell_disjoint a hh (fun H=>hk (Fin.ext H))) (hx k) (hy k)
  cover:=by
    ext x
    simp only [Set.mem_univ,iff_true,Set.mem_iUnion]
    by_cases hx:x∈rectGridBox b a h N
    · have H:x∈⋃i:Fin d→Fin N,rectGridCell b a h i:=by rw [rectGridCell_cover b a hh];exact hx
      obtain ⟨i,hi⟩:=Set.mem_iUnion.mp H
      exact ⟨some i,hi⟩
    · exact ⟨none,hx⟩

def lineGridParent {N M:ℕ}(hM:0<M)(i:Fin (N*M)):Fin N:=
  ⟨i.val/M,(Nat.div_lt_iff_lt_mul hM).mpr i.isLt⟩
lemma lineGrid_refine (a:ℝ){h:ℝ}(hh:0<h){N M:ℕ}(hM:0<M)(i:Fin (N*M)):
    lineGridCell a (h/M) i ⊆ lineGridCell a h (lineGridParent hM i):=by
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  have hLeft:((i.val/M:ℕ):ℝ)*(M:ℝ) ≤ i.val:=by exact_mod_cast Nat.div_mul_le_self i.val M
  have hRight:(i.val:ℝ)+1 ≤ (((i.val/M:ℕ):ℝ)+1)*(M:ℝ):=by
    have H:=Nat.mod_lt i.val hM
    have HH:=Nat.mod_add_div i.val M
    have h: i.val+1 ≤ (i.val/M+1)*M:=by
      rw [Nat.add_mul,one_mul,Nat.mul_comm (i.val/M) M]
      omega
    exact_mod_cast h
  intro x hx
  change a+(i.val:ℝ)*(h/M) ≤ x∧x<a+((i.val:ℝ)+1)*(h/M) at hx
  change a+((i.val/M:ℕ):ℝ)*h ≤ x∧x<a+(((i.val/M:ℕ):ℝ)+1)*h
  have HL:=mul_le_mul_of_nonneg_right hLeft (show 0 ≤ h/M by positivity)
  have HR:=mul_le_mul_of_nonneg_right hRight (show 0 ≤ h/M by positivity)
  have he:(M:ℝ)*(h/M)=h:=by field_simp
  rw [mul_assoc,he] at HL
  rw [mul_assoc,he] at HR
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

def rectGridParent {d N M:ℕ}(hM:0<M):Option (Fin d→Fin (N*M))→Option (Fin d→Fin N):=
  Option.map (fun i j=>lineGridParent hM (i j))

lemma rectGridPartition_refinement {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)
    (N M:ℕ)(hM:0<M):
    refinesCells (rectGridPartition b a (h:=h/M) (by positivity) (N*M))
      (rectGridPartition b a hh N) (rectGridParent hM):=by
  intro i
  cases i with
  | none=>
    change (rectGridBox b a (h/M) (N*M))ᶜ ⊆ (rectGridBox b a h N)ᶜ
    have he:((N*M:ℕ):ℝ)*(h/M)=N*h:=by push_cast;field_simp <;> ring
    have he':rectGridBox b a (h/M) (N*M)=rectGridBox b a h N:=by unfold rectGridBox;rw [he]
    rw [he']
  | some i=>
    intro x hx
    exact fun j=>lineGrid_refine a hh hM (i j) (hx j)

end
end R339.CSWZ

end

/-! ## R339.CSWZGaussianGridEntropy -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

lemma gaussianGrid_weight {d N:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(a:ℝ){h:ℝ}
    (hh:0<h)(i:Fin d→Fin N):
    cellWeight (gaussianProduct b v) (rectGridPartition b a hh N) (some i)=
      ∏j,(gaussianReal 0 (v j).toNNReal (lineGridCell a h (i j))).toReal:=by
  unfold cellWeight
  change (gaussianProduct b v (rectGridCell b a h i)).toReal=_
  unfold rectGridCell
  rw [gaussianProduct_rectangle b v _ (fun j=>lineGridCell_measurable a h (i j)),ENNReal.toReal_prod]

lemma gaussianGrid_box_mass {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(a:ℝ){h:ℝ}
    (hh:0<h)(N:ℕ):
    (∑j∈Finset.univ.image (some:(Fin d→Fin N)→Option (Fin d→Fin N)),
      cellWeight (gaussianProduct b v) (rectGridPartition b a hh N) j)=
      (gaussianProduct b v (rectGridBox b a h N)).toReal:=by
  rw [Finset.sum_image (fun i _ j _ he=>Option.some.inj he)]
  unfold cellWeight
  change (∑i:Fin d→Fin N,(gaussianProduct b v (rectGridCell b a h i)).toReal)=_
  rw [←ENNReal.toReal_sum (fun i _=>measure_ne_top _ _),←measure_biUnion_finset]
  · congr 1
    simp only [Finset.mem_univ,Set.iUnion_true,rectGridCell_cover b a hh]
  · intro i hi j hj hne
    exact (rectGridPartition b a hh N).disjoint (fun H=>hne (Option.some.inj H))
  · exact fun i hi=>rectGridCell_measurable b a h i

lemma gaussianGrid_coordinate_ratio {v:ℝ≥0}{a h T:ℝ}(hh:0<h)(hT:0≤T)
    (N M:ℕ)(hM:0<M)(ha: -T≤a)(hb:a+N*h≤T)(hBudget:T*h≤v)(hv:0<v)
    (i:Fin (N*M)):
    (gaussianReal 0 v (lineGridCell a (h/M) i)).toReal ≤
      Real.exp 1/(M:ℝ)*(gaussianReal 0 v (lineGridCell a h (lineGridParent hM i))).toReal:=by
  let j:=lineGridParent hM i
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  let c:=a+(i.val:ℝ)*(h/M)
  let e:=a+((i.val:ℝ)+1)*(h/M)
  let A:=a+(j.val:ℝ)*h
  let B:=a+((j.val:ℝ)+1)*h
  have hAB:A<B:=by dsimp [A,B];nlinarith
  have hce:c<e:=by dsimp [c,e];nlinarith [show 0<h/M by positivity]
  have hSub:Ico c e⊆Ico A B:=lineGrid_refine a hh hM i
  have hAc:A≤c:=(hSub (show c∈Ico c e from ⟨le_rfl,hce⟩)).1
  have heB:e≤B:=by
    have hcB:c<B:=(hSub (show c∈Ico c e from ⟨le_rfl,hce⟩)).2
    exact le_of_not_gt (fun h=> (lt_irrefl B) ((hSub (show B∈Ico c e from ⟨hcB.le,h⟩)).2))
  have hA: -T≤A:=by dsimp [A];linarith [show 0≤(j.val:ℝ)*h by positivity]
  have hB:B≤T:=by
    dsimp [B]
    have H:(j.val:ℝ)+1≤N:=by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [mul_le_mul_of_nonneg_right H hh.le]
  have hD:B-A=h:=by dsimp [A,B];ring
  have hec:e-c=h/M:=by dsimp [c,e];ring
  have H:=gaussian_interval_density_compare hv hAB hce.le hAc heB hT hA hB (by rwa [hD])
  rw [hD,hec] at H
  have hratio:h/(M:ℝ)/h=1/(M:ℝ):=by field_simp <;> ring
  rw [hratio] at H
  change (gaussianReal 0 v (Ico c e)).toReal ≤ Real.exp 1/(M:ℝ)*(gaussianReal 0 v (Ico A B)).toReal
  simpa only [div_eq_mul_inv,one_mul] using H

/-- Actual Gaussian local entropy gain on nested finite grids.
Every active coordinate with sufficiently large variance supplies
log M−1 entropy; the outside cell is charged only its mass.
Inactive and zero-variance coordinates require no regularity. -/
theorem gaussianGrid_entropy_gain {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)
    (hv:∀j,0≤v j)(a:ℝ){h T:ℝ}(hh:0<h)(hT:0≤T)(N M:ℕ)(hM:0<M)(hLog:1≤Real.log M)
    (ha: -T≤a)(hb:a+N*h≤T)(A:Finset (Fin d)){p:ℝ}(hp:0<p)(hBudget:T*h≤p)
    (hActive:∀j∈A,p≤v j):
    (A.card:ℝ)*(Real.log M-1)*(gaussianProduct b v (rectGridBox b a h N)).toReal≤
      cellEntropy (gaussianProduct b v) (rectGridPartition b a (h:=h/M) (by positivity) (N*M))-
      cellEntropy (gaussianProduct b v) (rectGridPartition b a hh N):=by
  let μ:=gaussianProduct b v
  let P:=rectGridPartition b a (h:=h/M) (by positivity) (N*M)
  let Q:=rectGridPartition b a hh N
  let G:=Finset.univ.image (some:(Fin d→Fin N)→Option (Fin d→Fin N))
  let t:ℝ:=(A.card:ℝ)*(Real.log M-1)
  have ht:0≤t:=mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hLog)
  have hRef:refinesCells P Q (rectGridParent hM):=rectGridPartition_refinement b a hh N M hM
  have hSmall:∀j∈G,∀i:Option (Fin d→Fin (N*M)),rectGridParent hM i=j→
      cellWeight μ P i≤Real.exp (-t)*cellWeight μ Q j:=by
    intro j hj i he
    obtain ⟨j',_,rfl⟩:=Finset.mem_image.mp hj
    cases i with
    |none=>simp [rectGridParent] at he
    |some i=>
      have hj':j'=(fun k=>lineGridParent hM (i k)):=(Option.some.inj he).symm
      rw [hj']
      unfold μ P Q
      rw [gaussianGrid_weight,gaussianGrid_weight]
      let r:Fin d→ℝ:=fun k=>(gaussianReal 0 (v k).toNNReal (lineGridCell a (h/M) (i k))).toReal
      let s:Fin d→ℝ:=fun k=>(gaussianReal 0 (v k).toNNReal (lineGridCell a h (lineGridParent hM (i k)))).toReal
      let c:ℝ:=Real.exp 1/(M:ℝ)
      have hc:0<c:=by unfold c;positivity
      have H:∀k:Fin d,r k≤(if k∈A then c else 1)*s k:=by
        intro k
        by_cases hk:k∈A
        · rw [if_pos hk]
          have hv0:0<v k:=hp.trans_le (hActive k hk)
          have hv':0<(v k).toNNReal:=by exact_mod_cast (show 0<(v k).toNNReal.toReal by simpa [Real.coe_toNNReal _ (hv k)] using hv0)
          exact gaussianGrid_coordinate_ratio hh hT N M hM ha hb (by rw [Real.coe_toNNReal _ (hv k)];exact hBudget.trans (hActive k hk)) hv' (i k)
        · rw [if_neg hk,one_mul]
          unfold r s
          exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
            (measure_mono (lineGrid_refine a hh hM (i k)))
      change (∏k,r k)≤Real.exp (-t)*(∏k,s k)
      have hp':(∏k:Fin d,if k∈A then c else 1)=Real.exp (-t):=by
        rw [←Finset.prod_filter,show Finset.univ.filter (fun k=>k∈A)=A from by ext; simp,Finset.prod_const]
        have hec:c=Real.exp (1-Real.log M):=by unfold c;rw [Real.exp_sub,Real.exp_log (show 0<(M:ℝ) by positivity)]
        rw [hec,←Real.exp_nat_mul]
        unfold t
        congr 1
        ring
      calc
        _≤∏k,(if k∈A then c else 1)*s k:=Finset.prod_le_prod₀ (fun k _=>ENNReal.toReal_nonneg) (fun k _=>H k)
        _=_:=by rw [Finset.prod_mul_distrib,hp']
  have H:=cell_entropy_good_increment μ P Q (rectGridParent hM) hRef G ht hSmall
  change t*(∑j∈G,cellWeight μ Q j)≤_ at H
  rw [show (∑j∈G,cellWeight μ Q j)=(μ (rectGridBox b a h N)).toReal from gaussianGrid_box_mass b v a hh N] at H
  exact H

end
end R339.CSWZ

end

/-! ## R339.CSWZSmoothCellTests -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set Metric
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def lowerIntervalBump (a h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2):ContDiffBump (a+h/2) where
  rIn:=h/2-δ
  rOut:=h/2
  rIn_pos:=by linarith
  rIn_lt_rOut:=by linarith

def upperIntervalBump (a h δ:ℝ)(hh:0<h)(hδ:0<δ):ContDiffBump (a+h/2) where
  rIn:=h/2
  rOut:=h/2+δ
  rIn_pos:=by linarith
  rIn_lt_rOut:=by linarith

lemma lowerIntervalBump_zero (a h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2)(x:ℝ)
    (hx:x∉Ico a (a+h)):
    lowerIntervalBump a h δ hδ hδh x=0:=by
  apply ContDiffBump.zero_of_le_dist
  change h/2≤dist x (a+h/2)
  rw [Real.dist_eq,le_abs]
  by_contra! H
  exact hx ⟨by linarith [H.1],by linarith [H.2]⟩
lemma lowerIntervalBump_one (a h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2)(x:ℝ)
    (hx:x∈Icc (a+δ) (a+h-δ)):
    lowerIntervalBump a h δ hδ hδh x=1:=by
  apply ContDiffBump.one_of_mem_closedBall
  change dist x (a+h/2)≤h/2-δ
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

lemma upperIntervalBump_one (a h δ:ℝ)(hh:0<h)(hδ:0<δ)(x:ℝ)(hx:x∈Ico a (a+h)):
    upperIntervalBump a h δ hh hδ x=1:=by
  apply ContDiffBump.one_of_mem_closedBall
  change dist x (a+h/2)≤h/2
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
lemma upperIntervalBump_zero (a h δ:ℝ)(hh:0<h)(hδ:0<δ)(x:ℝ)
    (hx:x∉Ioo (a-δ) (a+h+δ)):
    upperIntervalBump a h δ hh hδ x=0:=by
  apply ContDiffBump.zero_of_le_dist
  change h/2+δ≤dist x (a+h/2)
  rw [Real.dist_eq,le_abs]
  by_contra! H
  exact hx ⟨by linarith [H.1],by linarith [H.2]⟩

abbrev SmoothTestSpace (d:ℕ):=EuclideanSpace ℝ (Fin d)
def productBump {d:ℕ}(c:Fin d→ℝ)(B:∀i,ContDiffBump (c i))(x:SmoothTestSpace d):ℝ:=∏i,B i (x i)
lemma productBump_nonneg {d:ℕ}(c:Fin d→ℝ)(B:∀i,ContDiffBump (c i))(x:SmoothTestSpace d):
    0≤productBump c B x:=Finset.prod_nonneg fun i _=>(B i).nonneg
lemma productBump_le_one {d:ℕ}(c:Fin d→ℝ)(B:∀i,ContDiffBump (c i))(x:SmoothTestSpace d):
    productBump c B x≤1:=
  Finset.prod_le_one₀ (fun i _=>(B i).nonneg) (fun i _=>(B i).le_one)
lemma productBump_smooth {d:ℕ}(c:Fin d→ℝ)(B:∀i,ContDiffBump (c i)):
    ContDiff ℝ 3 (productBump c B):=by
  unfold productBump
  apply contDiff_prod
  intro i hi
  exact (B i).contDiff.comp (by fun_prop : ContDiff ℝ 3 (fun x:SmoothTestSpace d=>x i))

lemma productBump_compact {d:ℕ}(c:Fin d→ℝ)(B:∀i,ContDiffBump (c i)):
    HasCompactSupport (productBump c B):=by
  let R:ℝ:=∑i,(|c i|+(B i).rOut)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:SmoothTestSpace d) R)
  intro x hx
  have hAll:∀i:Fin d,|x i-c i|<(B i).rOut:=by
    intro i
    by_contra! H
    apply hx
    unfold productBump
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((B i).zero_of_le_dist (by simpa [Real.dist_eq] using H))
  rw [Metric.mem_closedBall,dist_zero_right]
  let b:OrthonormalBasis (Fin d) ℝ (SmoothTestSpace d):=EuclideanSpace.basisFun (Fin d) ℝ
  calc
    _≤∑i,|basisCoord b i x|:=basis_norm_le_sum b x
    _≤R:=by
      unfold R
      apply Finset.sum_le_sum
      intro i hi
      have he:basisCoord b i x=x i:=by rw [basisCoord_repr];rfl
      rw [he]
      have H:|x i|≤|x i-c i|+|c i|:=by convert abs_add_le (x i-c i) (c i) using 1;ring
      linarith [hAll i]

lemma smooth_compact_third_bound {d:ℕ}(f:SmoothTestSpace d→ℝ)(hf:ContDiff ℝ 3 f)(hK:HasCompactSupport f):
    ∃M:ℝ,0≤M∧∀x,‖iteratedFDeriv ℝ 3 f x‖≤M:=by
  let g:=iteratedFDeriv ℝ 3 f
  have hg:Continuous g:=hf.continuous_iteratedFDeriv'
  have hgc:HasCompactSupport g:=hK.iteratedFDeriv 3
  have hBdd:=hgc.bddAbove_image hg.norm.continuousOn
  obtain ⟨M,hM⟩:=hBdd
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro x
  by_cases hx:x∈tsupport g
  · exact (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · have he:g x=0:=by
      by_contra H
      exact hx (subset_closure H)
    change ‖g x‖≤_
    rw [he,norm_zero]
    exact le_max_right _ _

/-- Actual bounded C³ rectangle tests, with uniform global bound
for the third derivative. This is a compactness proof for the
finite list of fixed grid tests and does not assume the derivative
bound required by Lindeberg. -/
theorem productBump_third_bound {d:ℕ}(c:Fin d→ℝ)(B:∀i,ContDiffBump (c i)):
    ∃M:ℝ,0≤M∧∀x,‖iteratedFDeriv ℝ 3 (productBump c B) x‖≤M:=
  smooth_compact_third_bound _ (productBump_smooth c B) (productBump_compact c B)

end
end R339.CSWZ

end

/-! ## R339.CSWZSmoothRectApprox -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set Metric
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

def coordRectangle {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h:ℝ):Set E:=
  {x|∀i,basisCoord b i x∈Ico (a i) (a i+h)}

def coordBoundary {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ):Set E:=
  ⋃i:Fin d,((basisCoord b i)⁻¹' Icc (a i-δ) (a i+δ)) ∪
    ((basisCoord b i)⁻¹' Icc (a i+h-δ) (a i+h+δ))

lemma coordRectangle_measurable {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h:ℝ):MeasurableSet (coordRectangle b a h):=by
  have he:coordRectangle b a h=⋂i,(basisCoord b i)⁻¹' Ico (a i) (a i+h):=by ext x;simp [coordRectangle]
  rw [he]
  exact MeasurableSet.iInter fun i=>measurableSet_Ico.preimage (basisCoord b i).continuous.measurable

lemma coordBoundary_measurable {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ):MeasurableSet (coordBoundary b a h δ):=by
  unfold coordBoundary
  exact MeasurableSet.iUnion fun i=>(measurableSet_Icc.preimage (basisCoord b i).continuous.measurable).union
    (measurableSet_Icc.preimage (basisCoord b i).continuous.measurable)

def rectLower {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2):E→ℝ:=
  productBump (fun i=>a i+h/2) (fun i=>lowerIntervalBump (a i) h δ hδ hδh) ∘ b.repr
def rectUpper {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hh:0<h)(hδ:0<δ):E→ℝ:=
  productBump (fun i=>a i+h/2) (fun i=>upperIntervalBump (a i) h δ hh hδ) ∘ b.repr

lemma rectLower_smooth {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2):
    ContDiff ℝ 3 (rectLower b a h δ hδ hδh):=
  (productBump_smooth _ _).comp b.repr.toContinuousLinearEquiv.contDiff
lemma rectUpper_smooth {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hh:0<h)(hδ:0<δ):
    ContDiff ℝ 3 (rectUpper b a h δ hh hδ):=
  (productBump_smooth _ _).comp b.repr.toContinuousLinearEquiv.contDiff

lemma rectLower_bounds {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2)(x:E):
    0≤rectLower b a h δ hδ hδh x ∧ rectLower b a h δ hδ hδh x≤1:=
  ⟨productBump_nonneg _ _ _,productBump_le_one _ _ _⟩
lemma rectUpper_bounds {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hh:0<h)(hδ:0<δ)(x:E):
    0≤rectUpper b a h δ hh hδ x ∧ rectUpper b a h δ hh hδ x≤1:=
  ⟨productBump_nonneg _ _ _,productBump_le_one _ _ _⟩

lemma rectLower_indicator_le {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2)(x:E):
    rectLower b a h δ hδ hδh x≤(coordRectangle b a h).indicator (fun _:E=>1: E→ℝ) x:=by
  by_cases hx:x∈coordRectangle b a h
  · rw [Set.indicator_of_mem hx]
    exact (rectLower_bounds b a h δ hδ hδh x).2
  · rw [Set.indicator_of_notMem hx]
    have hi:∃i:Fin d,basisCoord b i x∉Ico (a i) (a i+h):=by
      by_contra! H
      exact hx H
    obtain ⟨i,hi⟩:=hi
    unfold rectLower productBump
    dsimp only [Function.comp_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (lowerIntervalBump_zero (a i) h δ hδ hδh _ (by rwa [←basisCoord_repr]))]

lemma rectUpper_indicator_ge {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hh:0<h)(hδ:0<δ)(x:E):
    (coordRectangle b a h).indicator (fun _:E=>1: E→ℝ) x≤rectUpper b a h δ hh hδ x:=by
  by_cases hx:x∈coordRectangle b a h
  · rw [Set.indicator_of_mem hx]
    unfold rectUpper productBump
    dsimp only [Function.comp_apply]
    have H:∀i:Fin d,upperIntervalBump (a i) h δ hh hδ (b.repr x i)=1:=by
      intro i
      exact upperIntervalBump_one _ h δ hh hδ _ (by rw [←basisCoord_repr];exact hx i)
    simp [H]
  · rw [Set.indicator_of_notMem hx]
    exact (rectUpper_bounds b a h δ hh hδ x).1

lemma interval_bumps_equal_off {a h δ:ℝ}(hh:0<h)(hδ:0<δ)(hδh:δ<h/2)(x:ℝ)
    (h1:x∉Icc (a-δ) (a+δ))(h2:x∉Icc (a+h-δ) (a+h+δ)):
    upperIntervalBump a h δ hh hδ x=lowerIntervalBump a h δ hδ hδh x:=by
  by_cases hx:x∈Icc (a+δ) (a+h-δ)
  · rw [lowerIntervalBump_one _ _ _ _ _ _ hx,upperIntervalBump_one]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · have hOut:x∉Ioo (a-δ) (a+h+δ):=by
      intro hi
      apply hx
      exact ⟨by by_contra! H;exact h1 ⟨hi.1.le,H.le⟩,by by_contra! H;exact h2 ⟨H.le,hi.2.le⟩⟩
    have hOut':x∉Ico a (a+h):=by intro hi;apply hOut;exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
    rw [lowerIntervalBump_zero _ _ _ _ _ _ hOut',upperIntervalBump_zero _ _ _ _ _ _ hOut]

lemma rectTests_equal_off {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)
    (hh:0<h)(hδ:0<δ)(hδh:δ<h/2)(x:E)(hx:x∉coordBoundary b a h δ):
    rectUpper b a h δ hh hδ x=rectLower b a h δ hδ hδh x:=by
  unfold rectUpper rectLower productBump
  dsimp only [Function.comp_apply]
  apply Finset.prod_congr rfl
  intro i _
  apply interval_bumps_equal_off
  · intro hi
    exact hx (Set.mem_iUnion.mpr ⟨i,Or.inl (by rwa [←basisCoord_repr] at hi)⟩)
  · intro hi
    exact hx (Set.mem_iUnion.mpr ⟨i,Or.inr (by rwa [←basisCoord_repr] at hi)⟩)

/-- Derivative bounds uniform in every actual orthonormal frame.
The tests arise from one fixed coordinate box and the only
frame dependence is composition with a linear isometry. -/
theorem rectTests_uniform_third {d:ℕ}(a:Fin d→ℝ)(h δ:ℝ)(hh:0<h)(hδ:0<δ)(hδh:δ<h/2):
    ∃M:ℝ,0≤M∧∀b:OrthonormalBasis (Fin d) ℝ E,∀x:E,
      ‖iteratedFDeriv ℝ 3 (rectLower b a h δ hδ hδh) x‖≤M ∧
      ‖iteratedFDeriv ℝ 3 (rectUpper b a h δ hh hδ) x‖≤M:=by
  obtain ⟨M1,hM1,H1⟩:=productBump_third_bound (fun i=>a i+h/2) (fun i=>lowerIntervalBump (a i) h δ hδ hδh)
  obtain ⟨M2,hM2,H2⟩:=productBump_third_bound (fun i=>a i+h/2) (fun i=>upperIntervalBump (a i) h δ hh hδ)
  refine ⟨max M1 M2,hM1.trans (le_max_left _ _),?_⟩
  intro b x
  constructor
  · unfold rectLower
    rw [b.repr.norm_iteratedFDeriv_comp_right]
    exact (H1 _).trans (le_max_left _ _)
  · unfold rectUpper
    rw [b.repr.norm_iteratedFDeriv_comp_right]
    exact (H2 _).trans (le_max_right _ _)

end
end R339.CSWZ

end

/-! ## R339.CSWZRectProbability -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

lemma gaussianProduct_coord_set {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(i:Fin d)
    (s:Set ℝ)(hs:MeasurableSet s):
    gaussianProduct b v ((basisCoord b i)⁻¹' s)=gaussianReal 0 (v i).toNNReal s:=by
  let S:=fun j:Fin d=>if j=i then s else Set.univ
  have hS:∀j,MeasurableSet (S j):=by intro j;unfold S;split <;> simp [hs]
  have he:((basisCoord b i)⁻¹' s)={x|∀j,basisCoord b j x∈S j}:=by
    ext x
    constructor
    · intro hx j
      by_cases h:j=i
      · subst j;simpa [S] using hx
      · simp [S,h]
    · intro hx
      simpa [S] using hx i
  rw [he,gaussianProduct_rectangle b v S hS]
  have hProd:∀j:Fin d,gaussianReal 0 (v j).toNNReal (S j)=if j=i then gaussianReal 0 (v i).toNNReal s else 1:=by
    intro j;by_cases h:j=i <;> simp [S,h]
  simp_rw [hProd]
  simp

lemma gaussian_coord_boundary_bound {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(a:Fin d→ℝ)(h δ η:ℝ)
    (hη:0<η)(hδ:0≤δ)(hδsmall:δ≤η/2)(ha:∀i,η≤|a i|)(hb:∀i,η≤|a i+h|):
    (gaussianProduct b v).real (coordBoundary b a h δ)≤8*(d:ℝ)*δ/η:=by
  let ν:=gaussianProduct b v
  unfold coordBoundary
  calc
    _≤∑i:Fin d,ν.real (((basisCoord b i)⁻¹' Icc (a i-δ) (a i+δ)) ∪ ((basisCoord b i)⁻¹' Icc (a i+h-δ) (a i+h+δ))):=measureReal_iUnion_fintype_le _
    _≤∑i:Fin d,(ν.real ((basisCoord b i)⁻¹' Icc (a i-δ) (a i+δ))+ν.real ((basisCoord b i)⁻¹' Icc (a i+h-δ) (a i+h+δ))):=Finset.sum_le_sum fun i _=>measureReal_union_le _ _
    _≤∑_i:Fin d,(4*δ/η+4*δ/η):=by
      apply Finset.sum_le_sum
      intro i hi
      unfold Measure.real ν
      rw [gaussianProduct_coord_set b v i _ measurableSet_Icc,gaussianProduct_coord_set b v i _ measurableSet_Icc]
      exact add_le_add (gaussian_boundary_strip _ hη (ha i) hδ hδsmall) (gaussian_boundary_strip _ hη (hb i) hδ hδsmall)
    _=_:=by simp;ring

lemma integrable_rectLower {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2)
    (μ:Measure E)[IsFiniteMeasure μ]:Integrable (rectLower b a h δ hδ hδh) μ:=by
  refine (integrable_const 1).mono' (rectLower_smooth b a h δ hδ hδh).continuous.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (rectLower_bounds b a h δ hδ hδh x).1]
  exact (rectLower_bounds b a h δ hδ hδh x).2
lemma integrable_rectUpper {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hh:0<h)(hδ:0<δ)
    (μ:Measure E)[IsFiniteMeasure μ]:Integrable (rectUpper b a h δ hh hδ) μ:=by
  refine (integrable_const 1).mono' (rectUpper_smooth b a h δ hh hδ).continuous.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (rectUpper_bounds b a h δ hh hδ x).1]
  exact (rectUpper_bounds b a h δ hh hδ x).2

lemma rectTest_integral_sandwich {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)
    (hh:0<h)(hδ:0<δ)(hδh:δ<h/2)(μ:Measure E)[IsProbabilityMeasure μ]:
    (∫x,rectLower b a h δ hδ hδh x ∂μ)≤μ.real (coordRectangle b a h) ∧
      μ.real (coordRectangle b a h)≤∫x,rectUpper b a h δ hh hδ x ∂μ:=by
  let C:=coordRectangle b a h
  have hC:MeasurableSet C:=coordRectangle_measurable b a h
  have hI:Integrable (C.indicator (fun _:E=>1: E→ℝ)) μ:=(integrable_const 1).indicator hC
  have he:(∫x,C.indicator (fun _:E=>1: E→ℝ) x ∂μ)=μ.real C:=by rw [integral_indicator hC,setIntegral_const,smul_eq_mul,mul_one]
  constructor
  · rw [←he]
    exact integral_mono (integrable_rectLower b a h δ hδ hδh μ) hI (rectLower_indicator_le b a h δ hδ hδh)
  · rw [←he]
    exact integral_mono hI (integrable_rectUpper b a h δ hh hδ μ) (rectUpper_indicator_ge b a h δ hh hδ)

lemma rectTest_integral_difference {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)
    (hh:0<h)(hδ:0<δ)(hδh:δ<h/2)(μ:Measure E)[IsProbabilityMeasure μ]:
    (∫x,rectUpper b a h δ hh hδ x ∂μ)-(∫x,rectLower b a h δ hδ hδh x ∂μ)≤μ.real (coordBoundary b a h δ):=by
  let S:=coordBoundary b a h δ
  have hS:MeasurableSet S:=coordBoundary_measurable b a h δ
  have hI:Integrable (S.indicator (fun _:E=>1: E→ℝ)) μ:=(integrable_const 1).indicator hS
  have he:(∫x,S.indicator (fun _:E=>1: E→ℝ) x ∂μ)=μ.real S:=by rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
  rw [←integral_sub (integrable_rectUpper b a h δ hh hδ μ) (integrable_rectLower b a h δ hδ hδh μ),←he]
  refine integral_mono ((integrable_rectUpper b a h δ hh hδ μ).sub (integrable_rectLower b a h δ hδ hδh μ)) hI ?_
  intro x
  change rectUpper b a h δ hh hδ x-rectLower b a h δ hδ hδh x≤S.indicator (fun _:E=>1: E→ℝ) x
  by_cases hx:x∈S
  · rw [Set.indicator_of_mem hx]
    linarith [(rectUpper_bounds b a h δ hh hδ x).2,(rectLower_bounds b a h δ hδ hδh x).1]
  · rw [Set.indicator_of_notMem hx,rectTests_equal_off b a h δ hh hδ hδh x hx,sub_self]

/-- Actual rectangle-probability comparison. The only analytic
error is the two explicit smooth-test differences from Lindeberg;
the variance-uniform boundary error is rigorously derived. -/
theorem rectProbability_compare {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(a:Fin d→ℝ)(h δ η:ℝ)
    (hh:0<h)(hδ:0<δ)(hδh:δ<h/2)(hη:0<η)(hδsmall:δ≤η/2)(ha:∀i,η≤|a i|)(hb:∀i,η≤|a i+h|)
    (μ:Measure E)[IsProbabilityMeasure μ]{ε:ℝ}
    (hL:|(∫x,rectLower b a h δ hδ hδh x ∂μ)-(∫x,rectLower b a h δ hδ hδh x ∂gaussianProduct b v)|≤ε)
    (hU:|(∫x,rectUpper b a h δ hh hδ x ∂μ)-(∫x,rectUpper b a h δ hh hδ x ∂gaussianProduct b v)|≤ε):
    |μ.real (coordRectangle b a h)-(gaussianProduct b v).real (coordRectangle b a h)|≤ε+8*(d:ℝ)*δ/η:=by
  let ν:=gaussianProduct b v
  have H1:=rectTest_integral_sandwich b a h δ hh hδ hδh μ
  have H2:=rectTest_integral_sandwich b a h δ hh hδ hδh ν
  have H3:=rectTest_integral_difference b a h δ hh hδ hδh ν
  have H4:=gaussian_coord_boundary_bound b v a h δ η hη hδ.le hδsmall ha hb
  rw [abs_le] at hL hU ⊢
  exact ⟨by linarith [H1.1,H1.2,H2.1,H2.2,H3,H4,hL.1,hU.1],
    by linarith [H1.1,H1.2,H2.1,H2.2,H3,H4,hL.2,hU.2]⟩

end
end R339.CSWZ

end

/-! ## R339.CSWZArrayEntropyClose -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

variable {I E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma grid_rect_eq {d N:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a h:ℝ)(i:Fin d→Fin N):
    rectGridCell b a h i=coordRectangle b (fun j=>a+(i j).val*h) h:=by
  ext x
  unfold rectGridCell coordRectangle lineGridCell
  simp only [Set.mem_setOf_eq]
  constructor <;> intro hx j <;> have H:=hx j <;> exact ⟨H.1,by linarith [H.2]⟩

lemma option_partition_outside_diff {J:Type*}[Fintype J](P:FiniteCells (Option J) E)(μ ν:Measure E)
    [IsProbabilityMeasure μ][IsProbabilityMeasure ν]{e:ℝ}
    (h:∀i:J,|cellWeight μ P (some i)-cellWeight ν P (some i)| ≤ e):
    |cellWeight μ P none-cellWeight ν P none| ≤ (Fintype.card J:ℝ)*e:=by
  have hμ:=cellWeight_sum μ P
  have hν:=cellWeight_sum ν P
  rw [Fintype.sum_option] at hμ hν
  have H:cellWeight μ P none-cellWeight ν P none=∑i:J,(cellWeight ν P (some i)-cellWeight μ P (some i)):=by
    rw [Finset.sum_sub_distrib]
    linarith
  rw [H]
  calc
    _ ≤ ∑i:J,|cellWeight ν P (some i)-cellWeight μ P (some i)|:=Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑_i:J,e:=Finset.sum_le_sum fun i _=>by rw [abs_sub_comm];exact h i
    _=_:=by simp

/-- For each fixed finite grid whose boundaries avoid zero, the
entropy of a genuine centered finite-array sum is uniformly
close to that of its own covariance Gaussian once the cubic
array budget is small enough. This is an actual quantitative
CLT-to-discrete-entropy bridge, uniform over all finite atom laws,
including singular covariances and varying orthonormal frames. -/
theorem array_grid_entropy_close {d:ℕ}(hd:Module.finrank ℝ E=d)(a h η:ℝ)(hh:0<h)(hη:0<η)(N:ℕ)
    (hAway:∀i:ℕ,i ≤ N→η ≤ |a+i*h|){ε:ℝ}(hε:0<ε):
    ∃ρ:ℝ,0<ρ∧∀l:List (FiniteArrayItem I E),
      (l.map fun A=>A.radius^3).sum ≤ ρ→
      |cellEntropy (arrayLaw l) (rectGridPartition (covBasis hd l) a hh N)-
        cellEntropy (arrayGaussian l) (rectGridPartition (covBasis hd l) a hh N)|<ε:=by
  let K:=Fintype.card (Option (Fin d→Fin N))
  obtain ⟨ζ,hζ,Hζ⟩:=shannon_uniform_closeness K hε
  let e:=ζ/(4*((K:ℝ)+1))
  have he:0<e:=by unfold e;positivity
  let δ:=min (h/4) (min (η/4) (e*η/(16*((d:ℝ)+1))))
  have hδ:0<δ:=by unfold δ;apply lt_min (by positivity);apply lt_min <;> positivity
  have hδ1:δ<h/2:=(min_le_left _ _ : δ ≤ h/4).trans_lt (by linarith)
  have hδ2:δ ≤ η/2:=(min_le_right _ _ : δ ≤ min (η/4) _).trans ((min_le_left _ _).trans (by linarith))
  have hδ3:δ ≤ e*η/(16*((d:ℝ)+1)):=(min_le_right _ _ : δ ≤ min (η/4) _).trans (min_le_right _ _)
  have hBoundary:8*(d:ℝ)*δ/η ≤ e:=by
    have H:δ* (16*((d:ℝ)+1)) ≤ e*η:=(le_div_iff₀ (by positivity)).mp hδ3
    apply (div_le_iff₀ hη).mpr
    nlinarith [mul_nonneg hδ.le (show 0 ≤ (d:ℝ) by positivity)]
  have hTests:∀i:Fin d→Fin N,∃M:ℝ,0 ≤ M∧∀b:OrthonormalBasis (Fin d) ℝ E,∀x:E,
      ‖iteratedFDeriv ℝ 3 (rectLower b (fun j=>a+(i j).val*h) h δ hδ hδ1) x‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 3 (rectUpper b (fun j=>a+(i j).val*h) h δ hh hδ) x‖ ≤ M:=
    fun i=>rectTests_uniform_third _ h δ hh hδ hδ1
  choose M hM H using hTests
  let B:ℝ:=1+∑i,M i
  have hB:0<B:=by unfold B;linarith [Finset.sum_nonneg (fun i (_:i∈Finset.univ)=>hM i)]
  have hBi:∀i,M i ≤ B:=by
    intro i
    unfold B
    linarith [Finset.single_le_sum (f:=M) (fun j _=>hM j) (Finset.mem_univ i)]
  let C:ℝ:=B/2*(1+(d:ℝ)^4*gaussianCubeConstant)
  have hC:0<C:=by unfold C;exact mul_pos (by positivity) (by nlinarith [gaussianCubeConstant_nonneg,mul_nonneg (show 0≤(d:ℝ)^4 by positivity) gaussianCubeConstant_nonneg])
  let ρ:=e/C
  refine ⟨ρ,by unfold ρ;positivity,?_⟩
  intro l hl
  let b:=covBasis hd l
  let v:=covEigen hd l
  have hv:∀i,0 ≤ v i:=covEigen_nonneg hd l
  have hGaussian:arrayGaussian l=gaussianProduct b v:=(arrayGaussian_spectral hd l).trans (gaussianFinite_product b v hv)
  rw [hGaussian]
  let P:=rectGridPartition b a hh N
  have hSmall:∀i:Fin d→Fin N,|cellWeight (arrayLaw l) P (some i)-cellWeight (arrayGaussian l) P (some i)| ≤ 2*e:=by
    intro i
    let q:Fin d→ℝ:=fun j=>a+(i j).val*h
    have hL:|(∫x,rectLower b q h δ hδ hδ1 x ∂arrayLaw l)-(∫x,rectLower b q h δ hδ hδ1 x ∂arrayGaussian l)| ≤ e:=by
      have hA:=finite_array_gaussian_approx b l (rectLower b q h δ hδ hδ1) (rectLower_smooth b q h δ hδ hδ1)
        (M:=B) (B:=1) (fun x=>((H i b x).1).trans (hBi i))
        (fun x=>by rw [abs_of_nonneg (rectLower_bounds b q h δ hδ hδ1 x).1];exact (rectLower_bounds b q h δ hδ hδ1 x).2) 0
      have hR:C*(l.map fun A=>A.radius^3).sum ≤ e:=by
        refine (mul_le_mul_of_nonneg_left hl hC.le).trans_eq ?_
        unfold ρ;field_simp
      exact (by simpa [zero_add,C] using hA : _ ≤ C*(l.map fun A=>A.radius^3).sum).trans hR
    have hU:|(∫x,rectUpper b q h δ hh hδ x ∂arrayLaw l)-(∫x,rectUpper b q h δ hh hδ x ∂arrayGaussian l)| ≤ e:=by
      have hA:=finite_array_gaussian_approx b l (rectUpper b q h δ hh hδ) (rectUpper_smooth b q h δ hh hδ)
        (M:=B) (B:=1) (fun x=>((H i b x).2).trans (hBi i))
        (fun x=>by rw [abs_of_nonneg (rectUpper_bounds b q h δ hh hδ x).1];exact (rectUpper_bounds b q h δ hh hδ x).2) 0
      have hR:C*(l.map fun A=>A.radius^3).sum ≤ e:=by
        refine (mul_le_mul_of_nonneg_left hl hC.le).trans_eq ?_
        unfold ρ;field_simp
      exact (by simpa [zero_add,C] using hA : _ ≤ C*(l.map fun A=>A.radius^3).sum).trans hR
    rw [hGaussian] at hL hU ⊢
    have ha:∀j,η ≤ |q j|:=fun j=>hAway (i j).val (i j).isLt.le
    have hb:∀j,η ≤ |q j+h|:=by intro j;have H:=hAway ((i j).val+1) (i j).isLt;simpa [q,Nat.cast_add,add_mul,add_assoc] using H
    have Hc:=rectProbability_compare b v q h δ η hh hδ hδ1 hη hδ2 ha hb (arrayLaw l) hL hU
    unfold cellWeight P
    change |(arrayLaw l).real (rectGridCell b a h i)-(gaussianProduct b v).real (rectGridCell b a h i)| ≤ _
    rw [grid_rect_eq b a h i]
    exact Hc.trans (by linarith [hBoundary])
  have hAll:∀i:Option (Fin d→Fin N),|cellWeight (arrayLaw l) P i-cellWeight (arrayGaussian l) P i|<ζ:=by
    intro i
    cases i with
    |some i=>exact (hSmall i).trans_lt (by unfold e;rw [←mul_div_assoc];apply (div_lt_iff₀ (by positivity)).mpr;nlinarith [mul_nonneg (Nat.cast_nonneg K) hζ.le])
    |none=>
      have H:=option_partition_outside_diff P (arrayLaw l) (arrayGaussian l) hSmall
      have hK:Fintype.card (Fin d→Fin N) ≤ K:=by simp [K]
      calc
        _ ≤ _:=H
        _ ≤ (K:ℝ)*(2*e):=mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
        _<ζ:=by unfold e;rw [←mul_div_assoc,←mul_div_assoc];apply (div_lt_iff₀ (by positivity)).mpr;nlinarith [mul_nonneg (Nat.cast_nonneg K) hζ.le]
  change |cellEntropy (arrayLaw l) P-cellEntropy (gaussianProduct b v) P|<ε
  rw [←hGaussian]
  exact Hζ Finset.univ (by simp [K]) (cellWeight (arrayLaw l) P) (cellWeight (arrayGaussian l) P)
    (fun i _=>⟨cellWeight_nonneg _ _ _,cellWeight_le_one _ _ _⟩)
    (fun i _=>⟨cellWeight_nonneg _ _ _,cellWeight_le_one _ _ _⟩) (fun i _=>hAll i)

end
end R339.CSWZ

end

/-! ## R339.CSWZGaussianTail -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

lemma gaussian_real_tail (v:ℝ≥0){T:ℝ}(hT:0<T):
    (gaussianReal 0 v).real {x:ℝ | T≤|x|}≤(v:ℝ)/T^2:=by
  let μ:=gaussianReal 0 v
  let S: Set ℝ:= {x | T≤|x|}
  have hS:MeasurableSet S:=by exact measurableSet_le measurable_const measurable_abs
  have hI:Integrable (fun x:ℝ=>x^2) μ:=by
    have H:MemLp (fun x:ℝ=>x) 2 μ:=memLp_id_gaussianReal 2
    simpa [Real.norm_eq_abs,sq_abs] using H.integrable_norm_pow' (p:=2)
  have h1:μ.real S*T^2≤∫x in S,x^2 ∂μ:=by
    have he:(∫x:ℝ in S,T^2 ∂μ)=μ.real S*T^2:=by rw [setIntegral_const,smul_eq_mul]
    rw [←he]
    exact setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hI.restrict hS
      (fun x hx=>by simpa [sq_abs] using pow_le_pow_left₀ hT.le hx 2)
  have h2:(∫x in S,x^2 ∂μ)≤v:=(setIntegral_le_integral hI (Filter.Eventually.of_forall fun _=>sq_nonneg _)).trans_eq (gaussian_real_center_second v)
  exact (le_div_iff₀ (by positivity)).mpr (h1.trans h2)

variable {E I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

/-- Actual bounded-box Gaussian mass, with common coordinate
variance envelope. No zero-variance exceptions. -/
theorem gaussian_gridBox_mass_lower {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(hv:∀i,0≤v i)
    (V T a h:ℝ)(hT:0<T)(N:ℕ)(ha:a≤ -T)(hb:T<a+N*h)(hV:∀i,v i≤V):
    1-(d:ℝ)*V/T^2≤(gaussianProduct b v).real (rectGridBox b a h N):=by
  let μ:=gaussianProduct b v
  let B:=rectGridBox b a h N
  have hM:MeasurableSet B:=by
    have he:B=⋂i,(basisCoord b i)⁻¹' Ico a (a+N*h):=by ext x;simp [B,rectGridBox]
    rw [he]
    exact MeasurableSet.iInter fun i=>measurableSet_Ico.preimage (basisCoord b i).continuous.measurable
  have hSub:Bᶜ⊆⋃i:Fin d,(basisCoord b i)⁻¹' {z:ℝ|T≤|z|}:=by
    intro x hx
    have H:∃i:Fin d,basisCoord b i x∉Ico a (a+N*h):=by by_contra! H;exact hx H
    obtain ⟨i,hi⟩:=H
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    change T≤|basisCoord b i x|
    by_contra! H
    rw [abs_lt] at H
    exact hi ⟨by linarith [H.1],by linarith [H.2]⟩
  have hTail:μ.real Bᶜ≤(d:ℝ)*V/T^2:=by
    calc
      _≤μ.real (⋃i:Fin d,(basisCoord b i)⁻¹' {z:ℝ|T≤|z|}):=measureReal_mono hSub
      _≤∑i:Fin d,μ.real ((basisCoord b i)⁻¹' {z:ℝ|T≤|z|}):=measureReal_iUnion_fintype_le _
      _≤∑_i:Fin d,V/T^2:=by
        apply Finset.sum_le_sum
        intro i _
        unfold μ Measure.real
        rw [gaussianProduct_coord_set b v i _ (measurableSet_le measurable_const measurable_abs)]
        exact (gaussian_real_tail (v i).toNNReal hT).trans (div_le_div_of_nonneg_right (by simpa [Real.coe_toNNReal _ (hv i)] using hV i) (by positivity))
      _=_:=by simp;ring
  have he:=measureReal_add_measureReal_compl (μ:=μ) hM
  simp only [probReal_univ] at he
  linarith

variable [FiniteDimensional ℝ E]

lemma FiniteArrayItem.variance_inner_bound (A:FiniteArrayItem I E)(x:E)(hx:‖x‖≤1):
    A.var (innerSL ℝ x)≤A.radius^2:=by
  unfold FiniteArrayItem.var
  calc
    _≤∑i∈A.support,A.weights i*A.radius^2:=by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (A.weights_nonneg i hi)
      have H:|inner ℝ x (A.centered i)|≤A.radius:=(abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hx (A.centered_bound i hi) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
      rw [innerSL_apply_apply]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
    _=_:=by rw [←Finset.sum_mul,A.mass_one,one_mul]

lemma covEigen_radius_bound {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E))(i:Fin d):
    covEigen hd l i≤(l.map fun A=>A.radius^2).sum:=by
  have he:arrayCovOp l (covBasis hd l i)=covEigen hd l i • covBasis hd l i:=(arrayCovOp_symm l).apply_eigenvectorBasis hd i
  have hQ:=arrayCovOp_quadratic l (covBasis hd l i)
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,(covBasis hd l).orthonormal.1 i,one_pow,mul_one] at hQ
  rw [hQ]
  have hB:∀(l':List (FiniteArrayItem I E))(x:E),‖x‖≤1→(l'.map fun A=>A.var (innerSL ℝ x)).sum≤(l'.map fun A=>A.radius^2).sum:=by
    intro l' x hx
    induction l' with
    |nil=>simp
    |cons A l' ih=>simp only [List.map_cons,List.sum_cons];exact add_le_add (A.variance_inner_bound x hx) ih
  exact hB l _ (by rw [(covBasis hd l).orthonormal.1 i])

end
end R339.CSWZ

end

/-! ## R339.CSWZCovarianceRank -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {E I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def basisHeadSpan {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ):Submodule ℝ E:=
  Submodule.span ℝ ((Finset.univ.filter (fun i:Fin d=>i.val<r)).image b:Set E)

lemma basisHeadSpan_dim {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ):
    Module.finrank ℝ (basisHeadSpan b r) ≤ r:=by
  unfold basisHeadSpan
  refine (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans ?_)
  let f: {i // i∈Finset.univ.filter (fun i:Fin d=>i.val<r)}→Fin r:=
    fun i=>⟨i.1.val,(Finset.mem_filter.mp i.2).2⟩
  have H:Function.Injective f:=by
    intro x y hxy
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun (z:Fin r)=>z.val) hxy
  calc
    _=Fintype.card ↥(Finset.univ.filter (fun i:Fin d=>i.val<r)):=(Fintype.card_coe _).symm
    _≤_:=by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f H

def basisHeadProjection {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ)(x:E):E:=
  b.repr.symm (WithLp.toLp 2 (fun i=>if i.val<r then b.repr x i else 0))

lemma basisHeadProjection_mem {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ)(x:E):
    basisHeadProjection b r x∈basisHeadSpan b r:=by
  unfold basisHeadProjection
  rw [←b.sum_repr_symm]
  apply Submodule.sum_mem
  intro i hi
  by_cases h:i.val<r
  · simp only [PiLp.toLp_apply,h,if_true]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩))
  · simp [PiLp.toLp_apply,h]

lemma basisHeadProjection_tail_sq {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ)(x:E):
    ‖x-basisHeadProjection b r x‖^2=
      ∑i∈Finset.univ.filter (fun i:Fin d=>r ≤ i.val),(basisCoord b i x)^2:=by
  rw [←b.repr.norm_map, map_sub]
  unfold basisHeadProjection
  rw [b.repr.apply_symm_apply,PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  change ‖b.repr x i-(if i.val<r then b.repr x i else 0)‖^2=_
  rw [basisCoord_repr]
  by_cases h:i.val<r
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h,Real.norm_eq_abs,sq_abs]

/-- Rank detection from actual occupied local cells. All points
in a cell group have diameter D and the group has probability
at least w₀. Minimal affine dimension r at tube-width D+e
forces a genuine covariance tail of at least w₀ e² for every
(r−1)-dimensional subspace of E. -/
theorem finite_item_robust_tail {J:Type*}(A:FiniteArrayItem I E)(g:I→J)(r:ℕ)(D e w0:ℝ)
    (hD:0 ≤ D)(he:0 ≤ e)(hw0:0 ≤ w0)
    (hDiam:∀i∈A.support,∀j∈A.support,g i=g j→‖A.values i-A.values j‖ ≤ D)
    (hMass:∀i∈A.support,w0 ≤ ∑j∈A.support.filter (fun j=>g j=g i),A.weights j)
    (hMinimal:∀W:Submodule ℝ E,Module.finrank ℝ W<r→∀c:E,
      ∃i∈A.support,∀z∈W,D+e ≤ ‖A.values i-(c+z)‖)
    {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(k:ℕ)(hk:k<r):
    w0*e^2 ≤ ∑i∈A.support,A.weights i*‖A.centered i-basisHeadProjection b k (A.centered i)‖^2:=by
  let W:=basisHeadSpan b k
  let c:=finiteMean A.support A.weights A.values
  obtain ⟨i,hi,hFar⟩:=hMinimal W ((basisHeadSpan_dim b k).trans_lt hk) c
  let S:=A.support.filter fun j=>g j=g i
  have hLocal:∀j∈S,e ≤ ‖A.centered j-basisHeadProjection b k (A.centered j)‖:=by
    intro j hj
    obtain ⟨hj',hg⟩:=Finset.mem_filter.mp hj
    let z:=basisHeadProjection b k (A.centered j)
    have hZ:z∈W:=basisHeadProjection_mem b k (A.centered j)
    have H:=hFar z hZ
    have hTriangle:‖A.values i-(c+z)‖ ≤ ‖A.values i-A.values j‖+‖A.centered j-z‖:=by
      have heq:A.values i-(c+z)=(A.values i-A.values j)+(A.centered j-z):=by unfold c FiniteArrayItem.centered;abel
      rw [heq]
      exact norm_add_le ..
    linarith [hDiam i hi j hj' hg.symm]
  calc
    _ ≤ (∑j∈S,A.weights j)*e^2:=mul_le_mul_of_nonneg_right (hMass i hi) (sq_nonneg _)
    _=∑j∈S,A.weights j*e^2:=Finset.sum_mul ..
    _ ≤ ∑j∈S,A.weights j*‖A.centered j-basisHeadProjection b k (A.centered j)‖^2:=Finset.sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he (hLocal j hj) 2) (A.weights_nonneg j (Finset.mem_filter.mp hj).1)
    _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _=>mul_nonneg (A.weights_nonneg j hj) (sq_nonneg _))

lemma covEigen_exact_sum {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E))(i:Fin d):
    covEigen hd l i=(l.map fun A=>A.var (basisCoord (covBasis hd l) i)).sum:=by
  have he:arrayCovOp l (covBasis hd l i)=covEigen hd l i • covBasis hd l i:=(arrayCovOp_symm l).apply_eigenvectorBasis hd i
  have H:=arrayCovOp_quadratic l (covBasis hd l i)
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,(covBasis hd l).orthonormal.1 i,one_pow,mul_one] at H
  exact H

lemma item_variance_tail_sum {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ)(A:FiniteArrayItem I E):
    ∑i∈Finset.univ.filter (fun i:Fin d=>r ≤ i.val),A.var (basisCoord b i)=
      ∑j∈A.support,A.weights j*‖A.centered j-basisHeadProjection b r (A.centered j)‖^2:=by
  unfold FiniteArrayItem.var
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.mul_sum,basisHeadProjection_tail_sq b r (A.centered j)]

lemma arrayEigen_tail_identity {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E))(r:ℕ):
    ∑i∈Finset.univ.filter (fun i:Fin d=>r ≤ i.val),covEigen hd l i=
      (l.map fun A=>∑j∈A.support,A.weights j*‖A.centered j-basisHeadProjection (covBasis hd l) r (A.centered j)‖^2).sum:=by
  simp_rw [covEigen_exact_sum hd l]
  let b:=covBasis hd l
  have H:∀l':List (FiniteArrayItem I E),
      (∑i∈Finset.univ.filter (fun i:Fin d=>r ≤ i.val),(l'.map fun A=>A.var (basisCoord b i)).sum)=
      (l'.map fun A=>∑j∈A.support,A.weights j*‖A.centered j-basisHeadProjection b r (A.centered j)‖^2).sum:=by
    intro l'
    induction l' with
    |nil=>simp
    |cons A l' ih=>
      simp only [List.map_cons,List.sum_cons]
      rw [Finset.sum_add_distrib,item_variance_tail_sum,ih]
  exact H l

/-- Actual covariance-rank aggregation without any common
orientation assumption for individual input components. Every
component may have its own minimal affine plane; the common
top-r covariance rank follows from a tail budget. -/
theorem array_rank_from_tail {d:ℕ}(hd:Module.finrank ℝ E=d)(l:List (FiniteArrayItem I E))
    (r:Fin d)(p:ℝ)(hp:0 ≤ p)
    (hTail:(d:ℝ)*p ≤ (l.map fun A=>∑j∈A.support,A.weights j*‖A.centered j-basisHeadProjection (covBasis hd l) r.val (A.centered j)‖^2).sum):
    p ≤ covEigen hd l r:=by
  have hMono:Antitone (covEigen hd l):=(arrayCovOp_symm l).eigenvalues_antitone hd
  rw [←arrayEigen_tail_identity hd l r.val] at hTail
  have hUp:(∑i∈Finset.univ.filter (fun i:Fin d=>r.val ≤ i.val),covEigen hd l i) ≤ (d:ℝ)*covEigen hd l r:=by
    calc
      _ ≤ ∑i∈Finset.univ.filter (fun i:Fin d=>r.val ≤ i.val),covEigen hd l r:=Finset.sum_le_sum fun i hi=>hMono (Finset.mem_filter.mp hi).2
      _ ≤ _:=by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Finset.univ.filter (fun i:Fin d=>r.val ≤ i.val)).card ≤ d from by simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun i:Fin d=>r.val ≤ i.val)))) (covEigen_nonneg hd l r)
  have hd0:0<(d:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt r.isLt)
  exact le_of_mul_le_mul_left (hTail.trans hUp) hd0
end
end R339.CSWZ

end

/-! ## R339.CSWZFiniteLawConvolution -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000

variable {I J K E:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma lintegral_finiteLaw (S:Finset I)(w:I→ℝ)(X:I→E)(f:E→ℝ≥0∞):
    (∫⁻x,f x ∂finiteLaw S w X)=∑i∈S,ENNReal.ofReal (w i)*f (X i):=by
  unfold finiteLaw
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]

lemma finiteLaw_apply_real (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)
    (s:Set E)(hs:MeasurableSet s):
    (finiteLaw S w X).real s=∑i∈S.filter (fun i=>X i∈s),w i:=by
  unfold finiteLaw Measure.real
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply' _ hs,Set.indicator,Pi.one_apply,smul_eq_mul,
    mul_ite,mul_one,mul_zero]
  rw [←Finset.sum_filter,←ENNReal.ofReal_sum_of_nonneg (fun i hi=>hw i (Finset.mem_filter.mp hi).1),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i hi=>hw i (Finset.mem_filter.mp hi).1)]

/-- Genuine coalescence of coincident atoms under a finite
pushforward: no injectivity assumption on the original atom map. -/
lemma finiteLaw_coalesce (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i):
    finiteLaw S w X=finiteLaw (S.image X) (pushWeight S w X) id:=by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_finiteLaw,lintegral_finiteLaw]
  unfold pushWeight
  calc
    _=∑x∈S.image X,∑i∈S.filter (fun i=>X i=x),ENNReal.ofReal (w i)*f (X i):=
      (Finset.sum_fiberwise_of_maps_to (fun i hi=>Finset.mem_image_of_mem X hi) _).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro x hx
      rw [ENNReal.ofReal_sum_of_nonneg (fun i hi=>hw i (Finset.mem_filter.mp hi).1),Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2];rfl

lemma finiteLaw_convolution_prod (S:Finset I)(T:Finset J)(w:I→ℝ)(v:J→ℝ)(X:I→E)(Y:J→E)
    (hw:∀i∈S,0≤w i)(hv:∀j∈T,0≤v j)(hS:∑i∈S,w i=1)(hT:∑j∈T,v j=1):
    finiteLaw S w X∗finiteLaw T v Y=
      finiteLaw (S×ˢT) (fun p=>w p.1*v p.2) (fun p=>X p.1+Y p.2):=by
  haveI:=finiteLaw_probability S w X hw hS
  haveI:=finiteLaw_probability T v Y hv hT
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_conv hf,lintegral_finiteLaw,lintegral_finiteLaw,Finset.sum_product]
  simp_rw [lintegral_finiteLaw,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [ENNReal.ofReal_mul (hw i hi),mul_assoc]

/-- Finite probability distribution on actual points, where
coincident atoms have already been coalesced. -/
structure FinProbability (E:Type*) where
  points:Finset E
  weights:E→ℝ
  nonneg:∀x∈points,0≤weights x
  mass:∑x∈points,weights x=1

def FinProbability.law (P:FinProbability E):Measure E:=finiteLaw P.points P.weights id
instance FinProbability.probability (P:FinProbability E):IsProbabilityMeasure P.law:=
  finiteLaw_probability _ _ _ P.nonneg P.mass

def FinProbability.ofAtoms (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1):FinProbability E where
  points:=S.image X
  weights:=pushWeight S w X
  nonneg:=fun x _=>pushWeight_nonneg S w X hw x
  mass:=by rw [pushWeight_sum,hS]

lemma FinProbability.ofAtoms_law (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1):
    (FinProbability.ofAtoms S w X hw hS).law=finiteLaw S w X:=
  (finiteLaw_coalesce S w X hw).symm

def FinProbability.conv (P Q:FinProbability E):FinProbability E:=
  FinProbability.ofAtoms (P.points×ˢQ.points) (fun p=>P.weights p.1*Q.weights p.2)
    (fun p=>p.1+p.2)
    (fun p hp=>mul_nonneg (P.nonneg _ (Finset.mem_product.mp hp).1) (Q.nonneg _ (Finset.mem_product.mp hp).2))
    (by rw [Finset.sum_product];simp_rw [←Finset.mul_sum,Q.mass,mul_one];exact P.mass)

lemma FinProbability.conv_law (P Q:FinProbability E):(P.conv Q).law=P.law∗Q.law:=by
  unfold FinProbability.conv
  rw [FinProbability.ofAtoms_law]
  exact (finiteLaw_convolution_prod P.points Q.points P.weights Q.weights id id P.nonneg Q.nonneg P.mass Q.mass).symm

def FinProbability.zero:FinProbability E where
  points:={0}
  weights:=fun _=>1
  nonneg:=fun x hx=>zero_le_one
  mass:=by simp

lemma FinProbability.zero_law:(FinProbability.zero (E:=E)).law=Measure.dirac 0:=by
  unfold FinProbability.zero FinProbability.law
  simp [finiteLaw]

variable [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
def FiniteArrayItem.finite (A:FiniteArrayItem I E):FinProbability E:=
  FinProbability.ofAtoms A.support A.weights A.centered A.weights_nonneg A.mass_one
lemma FiniteArrayItem.finite_law (A:FiniteArrayItem I E):A.finite.law=A.law:=
  FinProbability.ofAtoms_law _ _ _ _ _

def arrayFinite : List (FiniteArrayItem I E)→FinProbability E
  | []=>FinProbability.zero
  | A::L=>A.finite.conv (arrayFinite L)
lemma arrayFinite_law (l:List (FiniteArrayItem I E)):(arrayFinite l).law=arrayLaw l:=by
  induction l with
  |nil=>exact FinProbability.zero_law
  |cons A l ih=>
    change (A.finite.conv (arrayFinite l)).law=A.law∗arrayLaw l
    rw [FinProbability.conv_law,A.finite_law,ih]

end
end R339.CSWZ

end
