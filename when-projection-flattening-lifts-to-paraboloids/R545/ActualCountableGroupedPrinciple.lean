module
public import R545.ActualCountableGroupedMoment
public import R543.ActualGroupedPrinciple

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000
universe ℓ

/-- Genuine countably summable positive group at a physical scale.
The index type may vary with the scale, and all of the original
determinant, coefficient and error hypotheses are preserved. -/
structure ActualCountableGroupAt {d:ℕ}(μ:Measure (EVec d))(b:ℕ)(u a B D C c:ℝ) where
  G:Measure (EVec d)
  E:Measure (EVec d)
  Gfinite:IsFiniteMeasure G
  Efinite:IsFiniteMeasure E
  split:measurePower μ b=G+E
  errorMass:E.real univ≤C*u^a
  index:Type ℓ
  countable:Countable index
  coeff:index→ℝ
  nonneg:∀i,0≤coeff i
  summable:Summable coeff
  coeffBound:(∑'i,coeff i)≤C*u^(-B)
  ν:index→Measure (EVec d)
  prob:∀i,IsProbabilityMeasure (ν i)
  A:index→(EVec d →L[ℝ] EVec d)
  v:index→EVec d
  normBound:∀i,‖A i‖≤C
  detBound:∀i,c*u^D≤|LinearMap.det (A i).toLinearMap|
  domination:G≤countablePositiveSum coeff (fun i=>affineMeasure (ν i) (v i) (A i))

theorem actual_countable_grouped_one_scale {d:ℕ}(μ G E:Measure (EVec d))
    [IsFiniteMeasure μ][IsFiniteMeasure G][IsFiniteMeasure E](hMass:μ univ≤1)
    {b h M:ℕ}(hs:measurePower μ b=G+E)(hh:0<h)(hord:h≤M)
    {ι:Type*}[Countable ι](c:ι→ℝ)(ν:ι→Measure (EVec d))[∀i,IsFiniteMeasure (ν i)]
    (hc:∀i,0≤c i)(hC:Summable c)(hν:∀i,ν i univ≤1)
    (hDom:G≤countablePositiveSum c ν)
    {e L Q R:ℝ}(he:0≤e)(hE:E.real univ≤e)(hL:(∑'i,c i)≤L)
    (hQ:0≤Q)(hR:0<R)
    (hMoment:∀i,(∫ξ,‖fourierMeasure (ν i) ξ‖^(2*h) ∂positiveFrequency d R)≤Q):
    ballFourierMoment μ (2*b*M) R≤
      (2:ℝ)^(2*M)*(L^(2*h)*Q+((8:ℝ)^d*ballVolumeConstant d)*R^d*e^(2*M)) := by
  let ω:=positiveFrequency d R
  letI:IsFiniteMeasure ω:=positiveFrequency_finite hR
  letI:IsFiniteMeasure (countablePositiveSum c ν):=countablePositiveSum_finite c ν hc hC hν
  have hPower:(measurePower μ b) univ≤1:=by rw [measurePower_univ];exact pow_le_one₀ bot_le hMass
  have hUpper:=actual_group_split ω (measurePower μ b) G E hs hPower hord e he hE
  have hGood:=positiveFourierMoment_mono hR G (countablePositiveSum c ν) hDom h
  have hJ:=actual_countable_grouped_sum_moment ω c ν hc hC hν (show 0<2*h by omega) hQ hL hMoment
  have hB:=positiveFrequency_moment_lower (measurePower μ b) (2*M) hR
  have heq:ballFourierMoment (measurePower μ b) (2*M) R=ballFourierMoment μ (2*b*M) R:=by
    unfold ballFourierMoment
    simp_rw [fourierMeasure_finitePower,norm_pow,←pow_mul]
    congr 1
    ring_nf
  rw [heq] at hB
  refine hB.trans (hUpper.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (hGood.trans hJ) (mul_le_mul_of_nonneg_right (positiveFrequency_mass_bound d hR) (pow_nonneg he _))


theorem actual_countable_grouped_convolution_at_order {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    (hm:μ univ≤1){b:ℕ}(hb:0<b){a B D C c u₀:ℝ}
    (ha:0<a)(hB:0≤B)(hD:0≤D)(hC:1≤C)(hc:0<c)(hu₀:0<u₀)
    (F:∀u:ℝ,u∈Ioo 0 u₀→ActualCountableGroupAt μ b u a B D C c)
    {ε:ℝ}(hε:0<ε)(hε1:ε<1)
    {h:ℕ}(hh:0<h){Q:ℝ}(hQ:0≤Q)
    (hU:∀u (hu:u∈Ioo 0 u₀) (i:(F u hu).index) r,1≤r→
      ballFourierMoment ((F u hu).ν i) (2*h) r≤Q*r^(ε/2)):
    ∃K:ℝ,0≤K ∧ ∀R≥1,ballFourierMoment μ (2*b*groupCount d h a (groupKappa ε B D h)) R≤K*R^ε := by
  let κ:=groupKappa ε B D h
  let M:=groupCount d h a κ
  let q:=min (1:ℝ) (u₀/2)
  let P:=(8:ℝ)^d*ballVolumeConstant d
  let A:=(2:ℝ)^d*c⁻¹*Q*(4*C)^(ε/2)
  let G₀:=(C*q^(-B))^(2*h)*A*q^(-D)
  let E₀:=P*(C*q^a)^(2*M)
  have hκ:0<κ:=groupKappa_pos hε hB hD h
  have hq:0<q:=lt_min zero_lt_one (by positivity)
  have hq₁:q≤1:=min_le_left _ _
  have hqu:q<u₀:=(min_le_right _ _).trans_lt (by linarith)
  have hP:0≤P:=by unfold P;exact mul_nonneg (by positivity) (ballVolumeConstant_nonneg _)
  have hA:0≤A:=by unfold A;positivity
  have hG₀:0≤G₀:=by unfold G₀;positivity
  have hE₀:0≤E₀:=by unfold E₀;positivity
  have hM:h≤M:=groupCount_ge d h a κ
  refine ⟨(2:ℝ)^(2*M)*(G₀+E₀),by positivity,?_⟩
  intro R hR
  have hRp:0<R:=lt_of_lt_of_le zero_lt_one hR
  let u:=q*R^(-κ)
  have hu:0<u:=mul_pos hq (Real.rpow_pos_of_pos hRp _)
  have huru:u<u₀:=by
    have hRu:R^(-κ)≤1 :=Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
    exact (mul_le_of_le_one_right hq.le hRu).trans_lt hqu
  have huI:u∈Ioo 0 u₀:=⟨hu,huru⟩
  let X:=F u huI
  letI:Countable X.index:=X.countable
  letI:IsFiniteMeasure X.G:=X.Gfinite
  letI:IsFiniteMeasure X.E:=X.Efinite
  letI (i:X.index):IsProbabilityMeasure (X.ν i):=X.prob i
  have hAff (i:X.index):
      (∫ξ,‖fourierMeasure (affineMeasure (X.ν i) (X.v i) (X.A i)) ξ‖^(2*h) ∂positiveFrequency d R)≤A*u^(-D)*R^(ε/2):=
    actual_group_affine_bound (X.ν i) (X.v i) (X.A i) hu hC hc (X.detBound i) (X.normBound i)
      (by positivity) hQ hR h (hU u huI i)
  have hAffMass (i:X.index):affineMeasure (X.ν i) (X.v i) (X.A i) univ≤1 := by
    unfold affineMeasure
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ] <;> exact le_rfl
  have hLocal:=actual_countable_grouped_one_scale μ X.G X.E hm X.split hh hM X.coeff
    (fun i=>affineMeasure (X.ν i) (X.v i) (X.A i)) X.nonneg X.summable hAffMass X.domination
    (show 0≤C*u^a by positivity) X.errorMass X.coeffBound (show 0≤A*u^(-D)*R^(ε/2) by positivity)
    hRp hAff
  change ballFourierMoment μ (2*b*M) R≤_
  refine hLocal.trans ?_
  rw [mul_assoc ((2:ℝ)^(2*M)) (G₀+E₀) (R^ε)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hgood: (C*u^(-B))^(2*h)*(A*u^(-D)*R^(ε/2))≤G₀*R^ε :=by
    change (C*(q*R^(-κ))^(-B))^(2*h)*(A*(q*R^(-κ))^(-D)*R^(ε/2))≤_
    rw [group_good_power hq hRp]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (group_loss_exponent hε hB hD h)) hG₀
  have hbad: P*R^d*(C*u^a)^(2*M)≤E₀*R^ε :=by
    change P*R^d*(C*(q*R^(-κ))^a)^(2*M)≤_
    rw [group_bad_power hq hRp]
    have hexp:(d:ℝ)-κ*a*(2*(M:ℝ))≤ε:=by linarith [group_error_exponent d h ha hκ]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hexp) hE₀
  rw [add_mul]
  exact add_le_add hgood hbad

theorem actual_countable_grouped_convolution_principle {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    (hm:μ univ≤1){b:ℕ}(hb:0<b){a B D C c u₀:ℝ}
    (ha:0<a)(hB:0≤B)(hD:0≤D)(hC:1≤C)(hc:0<c)(hu₀:0<u₀)
    (F:∀u:ℝ,u∈Ioo 0 u₀→ActualCountableGroupAt μ b u a B D C c)
    (hUniform:∀η:ℝ,0<η→∃h:ℕ,0<h ∧ ∃Q:ℝ,0≤Q ∧
      ∀u (hu:u∈Ioo 0 u₀) (i:(F u hu).index) r,1≤r→
        ballFourierMoment ((F u hu).ν i) (2*h) r≤Q*r^η)
    {ε:ℝ}(hε:0<ε)(hε1:ε<1):
    ∃h:ℕ,0<h ∧ (∃Q:ℝ,0≤Q ∧ ∀u (hu:u∈Ioo 0 u₀) (i:(F u hu).index) r,1≤r→
      ballFourierMoment ((F u hu).ν i) (2*h) r≤Q*r^(ε/2)) ∧
    ∃K:ℝ,0≤K ∧ ∀R≥1,ballFourierMoment μ (2*b*groupCount d h a (groupKappa ε B D h)) R≤K*R^ε := by
  obtain ⟨h,hh,Q,hQ,hU⟩:=hUniform (ε/2) (by positivity)
  refine ⟨h,hh,⟨Q,hQ,hU⟩,?_⟩
  exact actual_countable_grouped_convolution_at_order μ hm hb ha hB hD hC hc hu₀ F hε hε1 hh hQ hU


end
end R545.Actual
