module
public import R587.OriginalScopePhysicalPrerequisites
public import R587.ActualTimeLpRealization
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter UniformSpace Completion
open scoped ENNReal CStarAlgebra ComplexOrder Topology
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
attribute [local instance] originalScopeFactTwo
attribute [local instance] originalScopeFactTwoENNReal
attribute [local instance] originalScopeFactTwoENNRealLiteral
abbrev ActualTime2 (τ:ComplexTracialState A):=Lp (Complete2 τ) (ENNReal.ofReal 2) circleProbability

def actualTimeRealization2 (τ:ComplexTracialState A):TimeComplete2 τ→L[ℂ]ActualTime2 τ:=
  realizeTimeCompletion circleProbability (ENNReal.ofReal 2)

theorem actualTimeRealization2_on_core (τ:ComplexTracialState A)(f:TimeCore2 τ):
    (actualTimeRealization2 τ (f:TimeComplete2 τ):Circle → Complete2 τ)=ᵐ[circleProbability]
      fun z=>((f z:Core2 τ):Complete2 τ):=by
  rw [actualTimeRealization2,realizeTimeCompletion_on_coe]
  exact timeCompletionEmbedding_coe circleProbability _ f

def physicalMode2 (τ:ComplexTracialState A)(b:ℤ)(f:ActualTime2 τ)(z:Circle):Complete2 τ:=
  circleMode b z•f z

theorem physicalMode2_integrable (τ:ComplexTracialState A)(b:ℤ)(f:ActualTime2 τ):
    Integrable (physicalMode2 τ b f) circleProbability:=by
  have h:Integrable (f:Circle → Complete2 τ) circleProbability:=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
  unfold physicalMode2
  apply h.bdd_smul 1 (circleMode _).continuous.aestronglyMeasurable
  exact Eventually.of_forall fun z=>by rw [circleMode_apply,norm_zpow,Circle.norm_coe,one_zpow]

def physicalMode2LM (τ:ComplexTracialState A)(b:ℤ):ActualTime2 τ→ₗ[ℂ]Complete2 τ where
  toFun f:=∫z,physicalMode2 τ b f z ∂circleProbability
  map_add' f g:=by
    rw [←integral_add (physicalMode2_integrable τ b f) (physicalMode2_integrable τ b g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with z hz
    unfold physicalMode2
    rw [hz]
    change circleMode b z•(f z+g z)=_
    rw [smul_add]
  map_smul' c f:=by
    simp only [RingHom.id_apply,←integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with z hz
    unfold physicalMode2
    rw [hz]
    change circleMode b z•(c•f z)=_
    rw [smul_comm]

theorem physicalMode2_bound (τ:ComplexTracialState A)(b:ℤ)(f:ActualTime2 τ):
    ‖physicalMode2LM τ b f‖≤1*‖f‖:=by
  rw [one_mul]
  change ‖∫z,physicalMode2 τ b f z ∂circleProbability‖≤_
  have he:∀z:Circle,‖physicalMode2 τ b f z‖=‖f z‖:=by
    intro z
    rw [physicalMode2,norm_smul,circleMode_apply,norm_zpow,Circle.norm_coe,one_zpow,one_mul]
  have h1:(1:ℝ≥0∞)≤ENNReal.ofReal (2:ℝ):=by norm_num
  let f1:=lpLower circleProbability h1 f
  have hn:‖f1‖=∫z,‖f z‖ ∂circleProbability:=by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    exact (lpLower_coe circleProbability h1 f).mono fun z hz=>congrArg norm hz
  calc
    _≤∫z,‖physicalMode2 τ b f z‖ ∂circleProbability:=norm_integral_le_integral_norm _
    _=∫z,‖f z‖ ∂circleProbability:=by simp_rw [he]
    _=‖f1‖:=hn.symm
    _≤‖f‖:=by simpa [f1,lpLowerLM] using lpLowerLM_bound circleProbability h1 f

def physicalMode2CLM (τ:ComplexTracialState A)(b:ℤ):ActualTime2 τ→L[ℂ]Complete2 τ:=
  (physicalMode2LM τ b).mkContinuous 1 (physicalMode2_bound τ b)

theorem completedMode2Integral_physical (τ:ComplexTracialState A)(b:ℤ)(f:TimeComplete2 τ):
    completedMode2Integral τ b f=∫z,circleMode b z•actualTimeRealization2 τ f z ∂circleProbability:=by
  let U:=completedMode2Integral τ b
  let V:TimeComplete2 τ→L[ℂ]Complete2 τ:=
    (physicalMode2CLM τ b).comp (actualTimeRealization2 τ)
  change U f=V f
  induction f using Completion.induction_on with
  | hp=>exact isClosed_eq U.continuous V.continuous
  | ih f=>
    change completedMode2Integral τ b (f:TimeComplete2 τ)=∫z,circleMode b z•actualTimeRealization2 τ (f:TimeComplete2 τ) z ∂circleProbability
    rw [completedMode2Integral_on_core]
    apply integral_congr_ae
    filter_upwards [actualTimeRealization2_on_core τ f] with z hz
    unfold mode2Field
    rw [hz]

/-- Actual physical L² entries for every completed input, not just
norm-Bochner operator fields or a dense simple restriction. -/
theorem actual_full_L2_field_entries (τ:ComplexTracialState A)(hk:0<k)(i j:Fin k)
    (f:TimeComplete2 τ):
    completed2Entry τ hk i j (fullToeplitzMap τ hk 2 f)=
      ∫z,circleMode ((j:ℤ)-(i:ℤ)) z•actualTimeRealization2 τ f z ∂circleProbability:=by
  rw [paperLemma5_1_L2_integral_agreement,completedMode2Integral_physical]

end R587
