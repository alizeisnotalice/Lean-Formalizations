module
public import R587.OriginalScopePhysicalPrerequisites
public import R587.ActualToeplitzSameFieldExponents
public import R587.ActualTracialHilbert
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter UniformSpace Completion CStarMatrix
open scoped ENNReal CStarAlgebra ComplexOrder Topology
attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module Lp.simpleFunc.isBoundedSMul Lp.simpleFunc.normedSpace
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
set_option maxHeartbeats 1000000
attribute [local instance] originalScopeFactTwo
attribute [local instance] originalScopeFactTwoENNReal
attribute [local instance] originalScopeFactTwoENNRealLiteral

-- Shared actual p=2 core.
abbrev Complete2 (τ:ComplexTracialState A):=Completion (Core2 τ)

-- Shared actual norm-square identity.

theorem core2_opnorm_le (τ:ComplexTracialState A)(X:A):‖(show Core2 τ from X)‖≤‖X‖:=by
  have h:star X*X≤ ‖star X*X‖•(1:A):=by
    have H:=(IsSelfAdjoint.star_mul_self X).le_algebraMap_norm_self
    rwa [Algebra.algebraMap_eq_smul_one] at H
  have ht:=τ.realTrace.toPositiveLinearMap.monotone h
  change τ.realTrace (star X*X)≤τ.realTrace (‖star X*X‖•(1:A)) at ht
  rw [τ.realTrace.map_smul,τ.realTrace.normalized,mul_one,CStarRing.norm_star_mul_self] at ht
  change τ.realTrace (star X*X)≤‖X‖*‖X‖ at ht
  rw [←core2_square τ X,←pow_two] at ht
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ht

def opToCore2 (τ:ComplexTracialState A):A→L[ℂ]Core2 τ:=
  (show A→ₗ[ℂ]Core2 τ from
    {toFun:=fun x=>x,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}).mkContinuous 1
      (fun x=>by rw [one_mul];exact core2_opnorm_le τ x)

theorem core2_entry_le (τ:ComplexTracialState A)(hk:0<k)
    (X:CStarMatrix (Fin k) (Fin k) A)(i j:Fin k):
    ‖(show Core2 τ from X i j)‖≤Real.sqrt (k:ℝ)*‖(show Core2 (matrixTracialState τ hk) from X)‖:=by
  have htr:‖(show Core2 (matrixTracialState τ hk) from X)‖^2=
      (k:ℝ)⁻¹*∑i:Fin k,∑j:Fin k,τ.realTrace (star (X j i)*X j i):=by
    rw [core2_square,←(matrixTracialState τ hk).re_eq]
    exact matrixComplexTrace_square_re τ X
  have hnon (i j:Fin k):0≤τ.realTrace (star (X j i)*X j i):=τ.realTrace.nonneg (star_mul_self_nonneg _)
  have hs:τ.realTrace (star (X i j)*X i j)≤∑a:Fin k,∑b:Fin k,τ.realTrace (star (X b a)*X b a):=by
    trans ∑b:Fin k,τ.realTrace (star (X b j)*X b j)
    · exact Finset.single_le_sum (fun b _=>hnon j b) (Finset.mem_univ i)
    · exact Finset.single_le_sum (fun a _=>Finset.sum_nonneg fun b _=>hnon a b) (Finset.mem_univ j)
  rw [←core2_square τ (X i j)] at hs
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hmul:(k:ℝ)*‖(show Core2 (matrixTracialState τ hk) from X)‖^2=
      ∑a:Fin k,∑b:Fin k,τ.realTrace (star (X b a)*X b a):=by
    rw [htr,←mul_assoc,mul_inv_cancel₀ hkR.ne',one_mul]
  rw [←hmul] at hs
  have hr:(Real.sqrt (k:ℝ))^2=(k:ℝ):=Real.sq_sqrt hkR.le
  have he:(Real.sqrt (k:ℝ)*‖(show Core2 (matrixTracialState τ hk) from X)‖)^2=
      (k:ℝ)*‖(show Core2 (matrixTracialState τ hk) from X)‖^2:=by rw [mul_pow,hr]
  rw [←he] at hs
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hs

def core2Entry (τ:ComplexTracialState A)(hk:0<k)(i j:Fin k):
    Core2 (matrixTracialState τ hk)→L[ℂ]Core2 τ:=
  (show Core2 (matrixTracialState τ hk)→ₗ[ℂ]Core2 τ from
    {toFun:=fun X=>(show CStarMatrix (Fin k) (Fin k) A from X) i j,
     map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}).mkContinuous (Real.sqrt (k:ℝ))
      (fun X=>core2_entry_le τ hk X i j)

def completed2Entry (τ:ComplexTracialState A)(hk:0<k)(i j:Fin k):
    Complete2 (matrixTracialState τ hk)→L[ℂ]Complete2 τ:=
  (core2Entry τ hk i j).completion

abbrev TimeCore2 (τ:ComplexTracialState A):=Lp (Core2 τ) (ENNReal.ofReal 2) circleProbability
abbrev TimeComplete2 (τ:ComplexTracialState A):=Completion (TimeCore2 τ)

def mode2Field (τ:ComplexTracialState A)(b:ℤ)(f:TimeCore2 τ)(z:Circle):Complete2 τ:=
  circleMode b z•((f z:Core2 τ):Complete2 τ)

theorem core2Field_integrable (τ:ComplexTracialState A)(f:TimeCore2 τ):
    Integrable (fun z:Circle=>((f z:Core2 τ):Complete2 τ)) circleProbability:=by
  apply memLp_one_iff_integrable.mp
  have hMem0:MemLp (f : Circle → Core2 τ) (ENNReal.ofReal 2) circleProbability:=Lp.memLp f
  have hMem:MemLp (fun z:Circle=>((f z:Core2 τ):Complete2 τ)) (ENNReal.ofReal 2) circleProbability:=by
    simpa only [Function.comp_def,Completion.coe_toComplL] using
      (Completion.toComplL:Core2 τ→L[ℂ]Complete2 τ).comp_memLp f
  exact hMem.mono_exponent (by norm_num)

theorem mode2Field_integrable (τ:ComplexTracialState A)(b:ℤ)(f:TimeCore2 τ):
    Integrable (mode2Field τ b f) circleProbability:=by
  unfold mode2Field
  apply (core2Field_integrable τ f).bdd_smul 1 (circleMode _).continuous.aestronglyMeasurable
  exact Eventually.of_forall fun z=>by rw [circleMode_apply,norm_zpow,Circle.norm_coe,one_zpow]

def mode2IntegralLM (τ:ComplexTracialState A)(b:ℤ):TimeCore2 τ→ₗ[ℂ]Complete2 τ where
  toFun f:=∫z,mode2Field τ b f z ∂circleProbability
  map_add' f g:=by
    rw [←integral_add (mode2Field_integrable τ b f) (mode2Field_integrable τ b g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with z hz
    unfold mode2Field
    change circleMode b z•(((f+g) z:Core2 τ):Complete2 τ)=_
    rw [hz]
    change circleMode b z•((f z+g z:Core2 τ):Complete2 τ)=_
    rw [Completion.coe_add,smul_add]
  map_smul' c f:=by
    simp only [RingHom.id_apply,←integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with z hz
    unfold mode2Field
    rw [hz]
    change circleMode b z•((c•f z:Core2 τ):Complete2 τ)=c•(circleMode b z•((f z:Core2 τ):Complete2 τ))
    rw [Completion.coe_smul,smul_comm]

theorem mode2Integral_bound (τ:ComplexTracialState A)(b:ℤ)(f:TimeCore2 τ):
    ‖mode2IntegralLM τ b f‖≤1*‖f‖:=by
  rw [one_mul]
  change ‖∫z,mode2Field τ b f z ∂circleProbability‖≤_
  have he:∀z:Circle,‖mode2Field τ b f z‖=‖f z‖:=by
    intro z
    rw [mode2Field,norm_smul,circleMode_apply,norm_zpow,Circle.norm_coe,one_zpow,one_mul,Completion.norm_coe]
  have h1:(1:ℝ≥0∞)≤ENNReal.ofReal (2:ℝ):=by norm_num
  let f1:=lpLower circleProbability h1 f
  have hn:‖f1‖=∫z,‖f z‖ ∂circleProbability:=by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    exact (lpLower_coe circleProbability h1 f).mono fun z hz=>congrArg norm hz
  calc
    _≤∫z,‖mode2Field τ b f z‖ ∂circleProbability:=norm_integral_le_integral_norm _
    _=∫z,‖f z‖ ∂circleProbability:=by simp_rw [he]
    _=‖f1‖:=hn.symm
    _≤‖f‖:=by simpa [f1,lpLowerLM] using lpLowerLM_bound circleProbability h1 f

def mode2IntegralCLM (τ:ComplexTracialState A)(b:ℤ):TimeCore2 τ→L[ℂ]Complete2 τ:=
  (mode2IntegralLM τ b).mkContinuous 1 (mode2Integral_bound τ b)

def completedMode2Integral (τ:ComplexTracialState A)(b:ℤ):TimeComplete2 τ→L[ℂ]Complete2 τ:=
  (mode2IntegralCLM τ b).fromCompletion

theorem completedMode2Integral_on_core (τ:ComplexTracialState A)(b:ℤ)(f:TimeCore2 τ):
    completedMode2Integral τ b (f:TimeComplete2 τ)=∫z,mode2Field τ b f z ∂circleProbability:=by
  rw [completedMode2Integral,ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

/-- Exactly the physical L² Fourier integral of the same field, including
unbounded tracial L² data by closure. -/
theorem paperLemma5_1_L2_integral_agreement (τ:ComplexTracialState A)(hk:0<k)(i j:Fin k)
    (f:TimeComplete2 τ):
    completed2Entry τ hk i j (fullToeplitzMap τ hk 2 f)=
      completedMode2Integral τ ((j:ℤ)-(i:ℤ)) f:=by
  let U:TimeComplete2 τ→L[ℂ]Complete2 τ:=
    (completed2Entry τ hk i j).comp (fullToeplitzMap τ hk 2)
  let V:=completedMode2Integral τ ((j:ℤ)-(i:ℤ))
  let e:=fun g:TracialSimpleData τ 2=>(show TimeComplete2 τ from (g:TimeCore2 τ))
  have hd:DenseRange e:=Completion.denseRange_coe.comp
    (Lp.simpleFunc.denseRange ENNReal.ofReal_ne_top) (Completion.continuous_coe _)
  change U f=V f
  refine hd.induction_on (p:=fun f=>U f=V f) f (isClosed_eq U.continuous V.continuous) ?_
  intro g
  change completed2Entry τ hk i j (fullToeplitzMap τ hk 2 (e g))=
    completedMode2Integral τ ((j:ℤ)-(i:ℤ)) (e g)
  let M:Core2 (matrixTracialState τ hk):=measurableToeplitz (tracialSimpleFunc τ 2 g)
  have hM:fullToeplitzMap τ hk 2 (e g)=(M:Complete2 _):=fullToeplitz_simple τ hk 2 g
  rw [hM,completed2Entry,ContinuousLinearMap.completion_apply_coe]
  change _=completedMode2Integral τ ((j:ℤ)-(i:ℤ)) ((g:TimeCore2 τ):TimeComplete2 τ)
  rw [completedMode2Integral_on_core]
  let L:A→L[ℂ]Complete2 τ:=Completion.toComplL.comp (opToCore2 τ)
  have hI:Integrable (fun z:Circle=>circleMode ((j:ℤ)-(i:ℤ)) z•tracialSimpleFunc τ 2 g z) circleProbability:=by
    apply (tracialSimpleFunc_integrable τ 2 g).bdd_smul 1 (circleMode _).continuous.aestronglyMeasurable
    exact Eventually.of_forall fun z=>by rw [circleMode_apply,norm_zpow,Circle.norm_coe,one_zpow]
  change L (∫z,circleMode ((j:ℤ)-(i:ℤ)) z•tracialSimpleFunc τ 2 g z ∂circleProbability)=_
  rw [←L.integral_comp_comm hI]
  apply integral_congr_ae
  filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun g] with z hz
  unfold mode2Field
  rw [map_smul]
  change circleMode ((j:ℤ)-(i:ℤ)) z•((show Core2 τ from tracialSimpleFunc τ 2 g z):Complete2 τ)=_
  change circleMode ((j:ℤ)-(i:ℤ)) z•((Lp.simpleFunc.toSimpleFunc g z:Core2 τ):Complete2 τ)=_
  rw [hz]

end R587
