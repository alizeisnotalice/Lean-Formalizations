module
public import R587.OriginalScopePhysicalPrerequisites
public import R587.ActualNormalTracialBallClosure
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
@[expose] public section
noncomputable section
namespace R587
open Set Filter UniformSpace Completion
open scoped Topology CStarAlgebra ComplexOrder ComplexInnerProductSpace
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
attribute [local instance] originalScopeFactTwo

def actualTracePositive (τ:ComplexTracialState A):A →ₚ[ℂ] ℂ where
  toLinearMap:=τ.complexTrace.toLinearMap
  monotone':=by
    intro a b hab
    have hn:0≤b-a:=sub_nonneg.mpr hab
    have he:τ.complexTrace (b-a)=(τ.realTrace (b-a):ℂ):=
      τ.selfadjoint_eq hn.isSelfAdjoint
    apply sub_nonneg.mp
    change 0≤τ.complexTrace b-τ.complexTrace a
    rw [←map_sub,he,Complex.zero_le_real]
    exact τ.realTrace.nonneg hn

theorem actualTracePositive_apply (τ:ComplexTracialState A)(a:A):actualTracePositive τ a=τ.complexTrace a:=rfl

theorem core2_preGNS_norm (τ:ComplexTracialState A)(a:A):
    ‖(actualTracePositive τ).toPreGNS a‖=‖(show Core2 τ from a)‖:=by
  rw [(actualTracePositive τ).preGNS_norm_def]
  change Real.sqrt ((actualTracePositive τ (star a*a)).re)=‖(show Core2 τ from a)‖
  rw [actualTracePositive_apply,τ.re_eq,←core2_square τ a,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem core2_mul_left_bound (τ:ComplexTracialState A)(a b:A):
    ‖(show Core2 τ from a*b)‖≤‖a‖*‖(show Core2 τ from b)‖:=by
  have H:star (a*b)*(a*b)≤‖a‖^2•(star b*b):=by
    rw [star_mul, mul_assoc, ←mul_assoc (star a) a b,
      ←mul_assoc (star b) (star a*a) b,sq,←CStarRing.norm_star_mul_self]
    exact CStarAlgebra.star_left_conjugate_le_norm_smul b (star a*a)
  have h:=τ.realTrace.monotone H
  rw [τ.realTrace.map_smul,←core2_square τ (a*b),←core2_square τ b,←mul_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h

theorem core2_star_isometry (τ:ComplexTracialState A)(a:A):
    ‖(show Core2 τ from (star a:A))‖=‖(show Core2 τ from a)‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [core2_square τ (star a),core2_square τ a,star_star,τ.realTrace.tracial]

theorem core2_mul_right_bound (τ:ComplexTracialState A)(a b:A):
    ‖(show Core2 τ from a*b)‖≤‖b‖*‖(show Core2 τ from a)‖:=by
  have h:=core2_mul_left_bound τ (star b) (star a)
  rw [←star_mul,core2_star_isometry τ (a*b),core2_star_isometry τ a,norm_star] at h
  exact h

def core2RightMul (τ:ComplexTracialState A)(b:A):Core2 τ→L[ℂ]Core2 τ:=
  (show Core2 τ→ₗ[ℂ]Core2 τ from
    {toFun:=fun a=>(show A from a)*b,
     map_add':=fun a c=>by change ((show A from a)+(show A from c))*b=_;rw [add_mul];rfl,
     map_smul':=fun r a=>by change (r•(show A from a))*b=_;rw [smul_mul_assoc];rfl}).mkContinuous ‖b‖
    (fun a=>core2_mul_right_bound τ (show A from a) b)

theorem actualTraceGNS_faithful (τ:ComplexTracialState A):
    Function.Injective (actualTracePositive τ).gnsStarAlgHom:=by
  let φ:=actualTracePositive τ
  intro a b h
  have he:=congrArg (fun T:φ.GNS→L[ℂ]φ.GNS=>T ((φ.toPreGNS 1:φ.PreGNS):φ.GNS)) h
  have hc:(φ.toPreGNS a:φ.GNS)=(φ.toPreGNS b:φ.GNS):=by
    change φ.gnsStarAlgHom a (φ.toPreGNS 1:φ.GNS)=φ.gnsStarAlgHom b (φ.toPreGNS 1:φ.GNS) at he
    simpa using he
  have hn:=congrArg norm (sub_eq_zero.mpr hc)
  rw [norm_zero,←Completion.coe_sub,Completion.norm_coe,←map_sub,core2_preGNS_norm] at hn
  have H:(show Core2 τ from a-b)=0:=norm_eq_zero.mp hn
  exact sub_eq_zero.mp (show a-b=0 from H)

/-- Exact original C* norm detected on its actual faithful tracial L²
test vectors, using the genuine Mathlib GNS star representation. -/
theorem opnorm_le_of_core2_mul_tests (τ:ComplexTracialState A)(a:A){C:ℝ}(hC:0≤C)
    (h:∀b:A,‖(show Core2 τ from a*b)‖≤C*‖(show Core2 τ from b)‖):‖a‖≤C:=by
  let φ:=actualTracePositive τ
  let T:=φ.gnsStarAlgHom a
  have hB:∀x:φ.GNS,‖T x‖≤C*‖x‖:=by
    intro x
    induction x using Completion.induction_on with
    | hp=>apply isClosed_le <;> fun_prop
    | ih b=>
      let y:=φ.ofPreGNS b
      have hb:b=φ.toPreGNS y:=by simp [y]
      rw [hb]
      change ‖φ.gnsStarAlgHom a (φ.toPreGNS y:φ.GNS)‖≤C*‖(φ.toPreGNS y:φ.GNS)‖
      change ‖φ.gnsNonUnitalStarAlgHom a (φ.toPreGNS y:φ.GNS)‖≤C*‖(φ.toPreGNS y:φ.GNS)‖
      rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
      change ‖(φ.toPreGNS (a*y):φ.GNS)‖≤C*‖(φ.toPreGNS y:φ.GNS)‖
      rw [Completion.norm_coe,Completion.norm_coe,core2_preGNS_norm,core2_preGNS_norm]
      exact h y
  have hn:‖T‖≤C:=ContinuousLinearMap.opNorm_le_bound T hC hB
  rwa [show ‖T‖=‖a‖ from NonUnitalStarAlgHom.norm_map φ.gnsStarAlgHom.toNonUnitalStarAlgHom (actualTraceGNS_faithful τ) a] at hn

/-- Uniform C* norm balls are sequentially closed relative to actual
algebra-valued tracial L² limits, even before using VN completeness. -/
theorem actual_opnorm_le_of_core2_tendsto (τ:ComplexTracialState A)
    (a:ℕ→A)(b:A){C:ℝ}(hC:0≤C)(hB:∀n,‖a n‖≤C)
    (hL:Tendsto (fun n=>(show Core2 τ from a n)) atTop (𝓝 (show Core2 τ from b))):‖b‖≤C:=by
  apply opnorm_le_of_core2_mul_tests τ b hC
  intro y
  have ht: Tendsto (fun n=>(show Core2 τ from a n*y)) atTop (𝓝 (show Core2 τ from b*y)):=
    ((core2RightMul τ y).continuous.tendsto _).comp hL
  apply le_of_tendsto ht.norm
  exact Eventually.of_forall fun n=>(core2_mul_left_bound τ (a n) y).trans (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))

end R587
