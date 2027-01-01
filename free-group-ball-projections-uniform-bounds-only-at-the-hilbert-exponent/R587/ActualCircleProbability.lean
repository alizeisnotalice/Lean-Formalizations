module
public import R587.OriginalScopeProbabilityVocabulary
public import R587.PublicPaperVocabulary
public import R587.ActualBlaschkeCoefficients
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Complex
open scoped ENNReal

-- R587.circleProbability is defined in the literal public mathematical vocabulary.

-- Shared elementary normalization of the original circle measure.
theorem circleProbability_integral (f:C(Circle,ℂ)):
    ∫z,f z ∂circleProbability= (2*Real.pi)⁻¹ • (∫ θ in (0:ℝ)..2*Real.pi,f (Circle.exp θ)):=by
  unfold circleProbability
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_map Circle.exp.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    ←intervalIntegral.integral_of_le (by positivity:0≤2*Real.pi)]

theorem circleProbability_real_integral (f:C(Circle,ℝ)):
    ∫z,f z ∂circleProbability= (2*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi,f (Circle.exp θ)):=by
  unfold circleProbability
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_map Circle.exp.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    ←intervalIntegral.integral_of_le (by positivity:0≤2*Real.pi)]
  rfl

-- R587.circleMode is defined in the literal public mathematical vocabulary.

theorem circleMode_apply (n:ℤ)(z:Circle):circleMode n z=(z:ℂ)^n:=Circle.coe_zpow z n

theorem circleMode_zero:circleMode 0=1:=by ext z;simp [circleMode_apply]

theorem circleMode_add (a b:ℤ):circleMode (a+b)=circleMode a*circleMode b:=by
  ext z
  simp only [circleMode_apply,ContinuousMap.mul_apply,zpow_add₀ z.coe_ne_zero]

theorem circleMode_neg (a:ℤ):circleMode (-a)=star (circleMode a):=by
  ext z
  change (((z^(-a):Circle):ℂ))=star (((z^a:Circle):ℂ))
  rw [zpow_neg,Circle.coe_inv_eq_conj,Complex.star_def]

theorem circleMode_integral (n:ℤ):
    ∫z,circleMode n z ∂circleProbability=if n=0 then 1 else 0:=by
  by_cases hn:n=0
  · subst n;simp [circleMode_zero]
  rw [if_neg hn,circleProbability_integral]
  have hc:((n:ℂ)*Complex.I)≠0:=mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
  have he:∀θ:ℝ,circleMode n (Circle.exp θ)=Complex.exp (((n:ℂ)*Complex.I)*θ):=by
    intro θ
    rw [circleMode_apply,Circle.coe_exp,←Complex.exp_intCast_mul]
    congr 1
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  have he':Complex.exp ((n:ℂ)*Complex.I*(↑(2*Real.pi):ℂ))=1:=by
    rw [show (n:ℂ)*Complex.I*(↑(2*Real.pi):ℂ)=(n:ℂ)*(2*Real.pi*Complex.I) by push_cast;ring,
      Complex.exp_intCast_mul,Complex.exp_two_pi_mul_I,one_zpow]
  rw [he',Complex.ofReal_zero,mul_zero,Complex.exp_zero,sub_self,zero_div,smul_zero]

def circleModeSpan:Submodule ℂ C(Circle,ℂ):=Submodule.span ℂ (range circleMode)

theorem circleModeSpan_dense: (circleModeSpan).topologicalClosure=⊤:=by
  let S:StarSubalgebra ℂ C(Circle,ℂ):=StarAlgebra.adjoin ℂ (range circleMode)
  have hSep:S.SeparatesPoints:=by
    intro x y hxy
    refine ⟨_,⟨circleMode 1,StarAlgebra.subset_adjoin ℂ _ ⟨1,rfl⟩,rfl⟩,?_⟩
    dsimp only
    simpa [circleMode_apply] using (fun he=>hxy (Circle.coe_inj.mp he))
  have hcl:=ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hSep
  have hSpan:S.toSubalgebra.toSubmodule=circleModeSpan:=by
    unfold S circleModeSpan
    rw [StarAlgebra.adjoin_eq_span]
    congr 1
    apply le_antisymm
    · intro f hf
      induction hf using Submonoid.closure_induction with
      | mem z hz=>
        rcases hz with h|h
        · exact h
        · obtain ⟨n,hn⟩:star z∈range circleMode:=by simpa using h
          exact ⟨-n,by rw [circleMode_neg,hn,star_star]⟩
      | one=>exact ⟨0,circleMode_zero⟩
      | mul f g hf hg ihf ihg=>
        obtain ⟨a,rfl⟩:=ihf
        obtain ⟨b,rfl⟩:=ihg
        exact ⟨a+b,circleMode_add a b⟩
    · exact Set.subset_union_left.trans Submonoid.subset_closure
  rw [←hSpan]
  exact congrArg (fun A:StarSubalgebra ℂ C(Circle,ℂ)=>A.toSubalgebra.toSubmodule) hcl

def circleTraceCLM : C(Circle,ℂ)→L[ℂ]ℂ:=
  LinearMap.mkContinuous
    { toFun:=fun f=>∫z,f z ∂circleProbability
      map_add':=fun f g=>integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul':=fun c f=>integral_smul c f } 1
    (fun f=>by
      rw [one_mul]
      calc
        ‖∫z,f z ∂circleProbability‖≤∫z,‖f z‖ ∂circleProbability:=norm_integral_le_integral_norm _
        _≤∫ _z:Circle,‖f‖ ∂circleProbability:=integral_mono
          (f.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) (ContinuousMap.norm_coe_le_norm _)
        _=‖f‖:=by simp)

theorem circleTraceCLM_apply (f:C(Circle,ℂ)):
    circleTraceCLM f=∫ z,f z ∂circleProbability:=rfl

end R587
