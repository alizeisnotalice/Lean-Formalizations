module

public import R543.ActualGroupedPrinciple

@[expose] public section

namespace R545.Actual

open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- Explicit shared coefficient of the already verified positive
grouping argument, now exposed independently of all physical measures. -/
def actualGroupedBound (d h:ℕ)(a B D C c u₀ ε Q:ℝ):ℝ :=
  let κ:=groupKappa ε B D h
  let M:=groupCount d h a κ
  let q:=min (1:ℝ) (u₀/2)
  let P:=(8:ℝ)^d*ballVolumeConstant d
  let A:=(2:ℝ)^d*c⁻¹*Q*(4*C)^(ε/2)
  let G₀:=(C*q^(-B))^(2*h)*A*q^(-D)
  let E₀:=P*(C*q^a)^(2*M)
  (2:ℝ)^(2*M)*(G₀+E₀)

theorem actual_grouped_convolution_explicit {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    (hm:μ univ≤1){b:ℕ}(hb:0<b){a B D C c u₀:ℝ}
    (ha:0<a)(hB:0≤B)(hD:0≤D)(hC:1≤C)(hc:0<c)(hu₀:0<u₀)
    (F:∀u:ℝ,u∈Ioo 0 u₀→ActualGroupAt μ b u a B D C c)
    {ε:ℝ}(hε:0<ε)(hε1:ε<1)
    {h:ℕ}(hh:0<h){Q:ℝ}(hQ:0≤Q)
    (hU:∀u (hu:u∈Ioo 0 u₀) (i:Fin (F u hu).n) r,1≤r→
      ballFourierMoment ((F u hu).ν i) (2*h) r≤Q*r^(ε/2)):
    ∀R≥1,ballFourierMoment μ (2*b*groupCount d h a (groupKappa ε B D h)) R≤
      actualGroupedBound d h a B D C c u₀ ε Q * R^ε := by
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
  intro R hR
  change _≤(2:ℝ)^(2*M)*(G₀+E₀)*R^ε
  have hRp:0<R:=lt_of_lt_of_le zero_lt_one hR
  let u:=q*R^(-κ)
  have hu:0<u:=mul_pos hq (Real.rpow_pos_of_pos hRp _)
  have huru:u<u₀:=by
    have hRu:R^(-κ)≤1 :=Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
    exact (mul_le_of_le_one_right hq.le hRu).trans_lt hqu
  have huI:u∈Ioo 0 u₀:=⟨hu,huru⟩
  let X:=F u huI
  letI:IsFiniteMeasure X.G:=X.Gfinite
  letI:IsFiniteMeasure X.E:=X.Efinite
  letI (i:Fin X.n):IsProbabilityMeasure (X.ν i):=X.prob i
  have hAff (i:Fin X.n):
      (∫ξ,‖fourierMeasure (affineMeasure (X.ν i) (X.v i) (X.A i)) ξ‖^(2*h) ∂positiveFrequency d R)≤A*u^(-D)*R^(ε/2):=
    actual_group_affine_bound (X.ν i) (X.v i) (X.A i) hu hC hc (X.detBound i) (X.normBound i)
      (by positivity) hQ hR h (hU u huI i)
  have hLocal:=actual_grouped_one_scale μ X.G X.E hm X.split hh hM Finset.univ X.coeff
    (fun i=>affineMeasure (X.ν i) (X.v i) (X.A i)) (fun i _=>X.nonneg i) X.domination
    (show 0≤C*u^a by positivity) X.errorMass X.coeffBound (show 0≤A*u^(-D)*R^(ε/2) by positivity)
    hRp (fun i _=>hAff i)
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

end
end R545.Actual
