module

public import Gap.Geometry.FiniteScoreCauchy
public import Gap.Endpoint.CommonScaleVolumeDensity
public import Gap.Moving.EarlyAuxiliaryGradient

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Endpoint YauGap.Heat
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonHeatedCorrection (Q : CommonPhysicalSources hn p pair s ι) (l : ℝ) :=
  stressHeatApply (weighted ρ) (Q.correction l) l

def componentHeatedCorrection (O : CommonObstacle hn p pair s) (l : ℝ) :=
  stressHeatApply (weighted ρ)
    (auxiliaryQuartic (commonAuxiliaryCorrectionCoeff O.ε) l p (O.auxiliary l)) l

theorem common_heatedCorrection_eq_sum (Q : CommonPhysicalSources hn p pair s ι)
    {l : ℝ} (hl : 0 < l) :
    (commonHeatedCorrection Q l) = fun x => ∑ i ∈ Q.indices,Q.c i*componentHeatedCorrection (Q.component i) l x := by
  funext x
  let R i := auxiliaryQuartic (commonAuxiliaryCorrectionCoeff (Q.component i).ε) l p
    ((Q.component i).auxiliary l)
  have hR (i : ι) : Integrable (R i) (weighted ρ) := by
    let O := Q.component i
    have hG := intrinsicAuxiliaryGraph_le_const hn p pair (pow_pos O.ε_pos 2) l O.M
      (commonObstacle_absolute_bounds O)
    exact (obstacleWeight_integrable p pair (O.auxiliary l) 0 O.M hG).const_mul _
  change (∫ y,kernel n l x y*(∑ i ∈ Q.indices,Q.c i*R i y) ∂weighted ρ) = _
  simp_rw [Finset.mul_sum,mul_left_comm (kernel n l x _)]
  rw [integral_finsetSum _ fun i _ =>
    (integrable_stressHeatApply hn hl pair.2.2.1.2.1 (hR i)).const_mul _]
  simp_rw [integral_const_mul]
  rfl

set_option maxHeartbeats 1150000 in
theorem common_auxiliary_score (Q : CommonPhysicalSources hn p pair s ι)
    {l : ℝ} (hl : 0 < l) (hlU : l ≤ Q.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := commonHeatedCorrection Q
    DifferentiableAt ℝ (fun r => H r x) l ∧ 0 ≤ H l x ∧
      0 ≤ deriv (fun r => H r x) l ∧
      ‖gradS (H l) x‖^2 ≤ 4*H l x*deriv (fun r => H r x) l := by
  intro H
  let τ := weighted ρ
  let R i := fun r => auxiliaryQuartic (commonAuxiliaryCorrectionCoeff (Q.component i).ε) r p
    ((Q.component i).auxiliary r)
  let Y i r := componentHeatedCorrection (Q.component i) r
  let q i := |weightedH2Value p (Q.component i).q|
  have hB (i : ι) := commonObstacle_absolute_bounds (Q.component i)
  have hC (i : ι) : 0 ≤ commonAuxiliaryCorrectionCoeff (Q.component i).ε := by
    unfold commonAuxiliaryCorrectionCoeff
    positivity
  have hI (i : ι) : Integrable (R i l) τ := by
    let O := Q.component i
    have hG := intrinsicAuxiliaryGraph_le_const hn p pair (pow_pos O.ε_pos 2) l O.M (hB i)
    exact (obstacleWeight_integrable p pair (O.auxiliary l) 0 O.M hG).const_mul _
  have hScore (i : ι) (hi : i ∈ Q.indices) :=
    auxiliary_only_heat_score hn p pair (pow_pos (Q.component i).ε_pos 2) (hC i)
      (Q.component i).M_nonneg (abs_nonneg _) (hB i) hl (hlU.trans (Q.within_times i hi)) hx
  have hY (i : ι) (hi : i ∈ Q.indices) :
      DifferentiableAt ℝ (fun r => Y i r x) l ∧ 0 ≤ Y i l x ∧
      0 ≤ deriv (fun r => Y i r x) l ∧
      ‖gradS (Y i l) x‖^2 ≤ 4*Y i l x*deriv (fun r => Y i r x) l := by
    have hSc := hScore i hi
    refine ⟨hSc.1.differentiableAt,hSc.2.1,?_,?_⟩
    · exact (div_nonneg (mul_nonneg (by norm_num) hSc.2.1) hl.le).trans hSc.2.2.2
    · exact auxiliary_heat_gradient_derivative hn p pair (pow_pos (Q.component i).ε_pos 2)
        (hC i) (Q.component i).M_nonneg (abs_nonneg _) (hB i)
        hl (hlU.trans (Q.within_times i hi)) hx
  have hNear : (fun r => H r x) =ᶠ[𝓝 l] fun r => ∑ i ∈ Q.indices,Q.c i*Y i r x := by
    filter_upwards [lt_mem_nhds hl] with r hr
    exact congrFun (common_heatedCorrection_eq_sum Q hr) x
  have hD := (HasDerivAt.fun_sum (u := Q.indices) fun i hi =>
    (hY i hi).1.hasDerivAt.const_mul (Q.c i)).congr_of_eventuallyEq hNear
  have hiD (i : ι) := stressHeatApply_hasFDerivAt hn pair hl (hI i) x
  have hSp : HasFDerivAt (H l) (∑ i ∈ Q.indices,Q.c i • fderiv ℝ (Y i l) x) x := by
    change HasFDerivAt (commonHeatedCorrection Q l) (∑ i ∈ Q.indices,Q.c i • fderiv ℝ (Y i l) x) x
    rw [common_heatedCorrection_eq_sum Q hl]
    exact HasFDerivAt.fun_sum fun i hi =>
      ((hiD i).differentiableAt.hasFDerivAt).const_mul (Q.c i)
  have hSum : gradS (H l) x = ∑ i ∈ Q.indices,Q.c i • gradS (Y i l) x := by
    unfold gradS gradient
    rw [hSp.fderiv,map_sum,map_sum]
    simp_rw [map_smul]
  have hV : H l x = ∑ i ∈ Q.indices,Q.c i*Y i l x := hNear.eq_of_nhds
  refine ⟨hD.differentiableAt,?_,?_,?_⟩
  · rw [hV]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (Q.positive i hi).le (hY i hi).2.1
  · rw [hD.deriv]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (Q.positive i hi).le (hY i hi).2.2.1
  · rw [hSum,hV,hD.deriv]
    have h := finite_norm_sq_le_score_product Q.indices Q.c (fun i => 4*Y i l x)
      (fun i => deriv (fun r => Y i r x) l) (fun i => gradS (Y i l) x)
      (fun i hi => (Q.positive i hi).le) (fun i hi => mul_nonneg (by norm_num) (hY i hi).2.1)
      (fun i hi => (hY i hi).2.2.1) (fun i hi => (hY i hi).2.2.2)
    refine h.trans_eq ?_
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

end YauGap.Geometry
