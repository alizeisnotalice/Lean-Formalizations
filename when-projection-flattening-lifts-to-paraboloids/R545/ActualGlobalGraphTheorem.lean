module
public import R545.ActualNearGradient
public import R545.ActualLargeGradientMoment

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

def actualEvenFlattening {d:ℕ}(μ:Measure (EVec d)):Prop:=
  ∀ε:ℝ,0<ε → ∃p:ℕ,0 < p ∧ Even p ∧ ∃Q:ℝ,0 ≤ Q ∧ ∀R:ℝ,1 ≤ R → ballFourierMoment μ p R ≤ Q*R^ε

/-- Literal Thm5.1: actual graph lift of arbitrary Borel probability,
enlarged-ball affine concentration condition without any support bound,
true uniform finite-type jets and top-order uniform continuity. -/
theorem actual_global_finite_type_graph {d k:ℕ}(hd:0 < d)(hk:2 ≤ k)
    (μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {c r₀:ℝ}(hc:1 ≤ c)(hr₀:0 < r₀)(φ:ℝ → ℝ)(hφ:ancModulus φ)(hANC:supportedEuclideanANC μ c r₀ φ)
    (g:EVec d → ℝ)(hg:ContDiff ℝ k g)
    {B m:ℝ}(hB:0 ≤ B)(hm:0 < m)
    (hDer:∀j:ℕ,2 ≤ j → j ≤ k → ∀x,‖iteratedFDeriv ℝ j g x‖≤B)
    (hTop:UniformContinuous (iteratedFDeriv ℝ k g))(hJet:uniformGraphJet (k:=k) g hd m):
    actualEvenFlattening (μ.map (graphMap g)):=by
  intro ε hε
  obtain ⟨ell,ρ,C₀,hell,hρ,hC₀,hP⟩:=actual_local_perturbation (d:=d) c φ hφ
  let C:=max 1 C₀
  have hC:1 ≤ C:=le_max_left _ _
  have hpert:∀(e:EVec d),‖e‖=1 → ∀(b:ℝ)(E:EVec d → ℝ),LipschitzWith ell E → 
      ∀(z:EVec d)(r t:ℝ),0 < r → r ≤ r₀ → 0 < t → t < 1 → 
      μ (perturbTube (affinePerturbed e b E) z r (t*r))≤ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)):=by
    intro e he b E hE z r t hr hrr ht htl
    exact (hP μ r₀ hANC e he b E hE z r t hr hrr ht htl).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _))) _)
  let a:ℝ:=(d+1:ℝ)/ρ
  have ha:0 < a:=by dsimp[a];positivity
  let η:=ε/(1+a)
  have hη:0<η:=by dsimp[η];positivity
  obtain ⟨p,hp,hEven,Qnear,hQnear,hNear⟩:=actual_nearGradient_moment hd hk μ hc hr₀ φ hφ hANC g hg hB hm hDer hTop hJet hη
  have hg2:ContDiff ℝ 2 g:=hg.of_le (by exact_mod_cast hk)
  obtain ⟨Qfar,hQfar,hFar⟩:=actual_large_gradient_moment μ hρ hC hr₀ hpert g hg2 hB (hDer 2 (by norm_num) hk)
  let Q:ℝ:=(2:ℝ)^p*(Qnear+Qfar)
  refine ⟨p,by omega,hEven,Q,by dsimp[Q];positivity,fun R hR=>?_⟩
  have hRp:0 < R:=lt_of_lt_of_le zero_lt_one hR
  let L:=R^a
  have hL:1 ≤ L:=Real.one_le_rpow hR ha.le
  let A:Set (EVec d):={x|‖fderiv ℝ g x‖≤L}
  have hA:MeasurableSet A:=measurableSet_le (hg.continuous_fderiv (by exact_mod_cast (show k≠0 by omega))).norm.measurable measurable_const
  let ν:=μ.restrict Aᶜ
  let σ₁:=(μ.restrict A).map (graphMap g)
  let σ₂:=ν.map (graphMap g)
  let σ:=μ.map (graphMap g)
  have hF:Measurable (graphMap g):=(graphMap_contDiff g hg).continuous.measurable
  have hSplit:σ=σ₁+σ₂:=by
    unfold σ σ₁ σ₂ ν
    rw[←Measure.map_add _ _ hF,Measure.restrict_add_restrict_compl hA]
  have h1:ballFourierMoment σ₁ p R ≤ Qnear*R^ε:=by
    refine (hNear L hL R hR).trans_eq ?_
    dsimp[L];rw[←Real.rpow_mul hRp.le,mul_assoc,←Real.rpow_add hRp]
    rw[show a*η+η=ε by dsimp[η];field_simp[show 1+a≠0 by positivity] <;> ring]
  have h2:ballFourierMoment σ₂ p R ≤ Qfar:=by
    apply hFar R hR ν Measure.restrict_le_self _ p hp
    filter_upwards[ae_restrict_mem hA.compl] with x hx
    exact (lt_of_not_ge hx).le
  have h2R:ballFourierMoment σ₂ p R ≤ Qfar*R^ε:=
    h2.trans (by simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hR hε.le) hQfar)
  have hPoint(ξ:EVec (d+1)):‖fourierMeasure σ ξ‖^p≤(2:ℝ)^p*
      (‖fourierMeasure σ₁ ξ‖^p+‖fourierMeasure σ₂ ξ‖^p):=by
    let u:=‖fourierMeasure σ₁ ξ‖
    let v:=‖fourierMeasure σ₂ ξ‖
    have hnorm:‖fourierMeasure σ ξ‖≤u+v:=by rw[hSplit,fourierMeasure_add];exact norm_add_le _ _
    have hmax:u+v ≤ 2*max u v:=by linarith[le_max_left u v,le_max_right u v]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hmax) _).trans ?_
    rw[mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total u v with H|H
    · rw[max_eq_right H];exact le_add_of_nonneg_left (by positivity)
    · rw[max_eq_left H];exact le_add_of_nonneg_right (by positivity)
  let ω:Measure (EVec (d+1)):=volume.restrict (closedBall 0 R)
  letI:IsFiniteMeasure ω:=⟨by dsimp only[ω];rw[Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
  change (∫ξ,‖fourierMeasure σ ξ‖^p∂ω)≤_
  calc
    _≤∫ξ,(2:ℝ)^p*(‖fourierMeasure σ₁ ξ‖^p+‖fourierMeasure σ₂ ξ‖^p)∂ω:=
      integral_mono (fourierMoment_integrable _ _ _) (((fourierMoment_integrable ω σ₁ p).add
        (fourierMoment_integrable ω σ₂ p)).const_mul _) hPoint
    _=(2:ℝ)^p*(ballFourierMoment σ₁ p R+ballFourierMoment σ₂ p R):=by
      rw[integral_const_mul,integral_add (fourierMoment_integrable ω σ₁ p) (fourierMoment_integrable ω σ₂ p)];rfl
    _≤(2:ℝ)^p*(Qnear*R^ε+Qfar*R^ε):=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2R) (by positivity)
    _=Q*R^ε:=by dsimp[Q];ring

end
end R545.Actual
