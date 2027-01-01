module

public import Gap.Angular.CommonCentralScalarTrace
public import Gap.Geometry.CommonRankThreeTrace

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
variable {Q : CommonPhysicalSources hn p h s ι}

/-- Rescaling the trace of the positive common law controls the trace of
each genuine quartic constituent, without requiring pointwise smoothness. -/
theorem common_component_weighted_integral_le (hs : 0 < s) {i : ι} (hi : i ∈ Q.indices)
    (μ : Measure (Amb n)) (hμ : μ ≤ weighted ρ) {F : Amb n → ℝ} (hF : Continuous F)
    (hF₀ : ∀ x, 0 ≤ F x) :
    (∫ x,(Q.component i).weight x*F x ∂μ) ≤ (Q.c i)⁻¹*(∫ x,Q.weight x*F x ∂μ) := by
  classical
  let τ := weighted ρ
  let O := Q.component i
  let : IsProbabilityMeasure τ := h.2.2.1.1
  have hτR : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n := h.2.2.1.2.1
  have hc := Q.positive i hi
  obtain ⟨B,hB⟩ := norm_ae_bounded_round hτR hF.continuousOn
  obtain ⟨hW₀,hWm,hWB⟩ := Q.weight_bounded hs.le
  have hW : Integrable Q.weight τ := Integrable.of_bound hWm _
    (hWB.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (hW₀ x)])
  have hO : Integrable O.weight τ :=
    (obstacleWeight_memLp p h O.u O.b O.M (commonObstacle_weight_bounds O hs.le)).integrable (by norm_num)
  have hOI : Integrable (fun x ↦ O.weight x*F x) μ := by
    simpa only [mul_comm (F _)] using (hO.bdd_mul hF.aestronglyMeasurable hB).mono_measure hμ
  have hWI : Integrable (fun x ↦ Q.weight x*F x) μ := by
    simpa only [mul_comm (F _)] using (hW.bdd_mul hF.aestronglyMeasurable hB).mono_measure hμ
  rw [← integral_const_mul]
  refine integral_mono hOI (hWI.const_mul _) fun x ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hF₀ x)
  rw [inv_mul_eq_div,le_div_iff₀ hc,mul_comm (O.weight x)]
  exact commonWeight_component_le Q.indices Q.c (fun j ↦ (Q.component j).b)
    (fun j ↦ weightedH2Value p (Q.component j).u) (fun j hj ↦ (Q.positive j hj).le) hi x

/-- Both actual component traces on one common band, with the precise
dependence on the positive component coefficient and the band height. -/
theorem common_component_traces {c C T t : ℝ} (B : Transport.Range Q c C T)
    (ht : t ∈ Ioc 0 T) (ht₁ : t ≤ 1) {i : ι} (hi : i ∈ Q.indices) :
    let S := centralBand c C s Q.scale t
    let K := Components.traceConstant 1/(Q.c i)
    ((∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η → (∀ x ∉ S, η x = 0) →
      (∫ x,(Q.component i).weight x*η x^2 ∂weighted ρ) ≤ K*C*s*scalarFirstEnergy t η)) ∧
    (∀ Y : SmoothRankThreeFields n, TangentRankThree Y.val →
      (∫ x in S,(Q.component i).weight x*‖Y.val x‖^2 ∂weighted ρ) ≤
        K*C*s*‖rankThreeSobolevJet n t Y‖^2) := by
  let S := centralBand c C s Q.scale t
  let K := Components.traceConstant 1/(Q.c i)
  have hc := Q.positive i hi
  have hC : 0 ≤ C := B.hc.le.trans B.hcc
  have hK : (Q.c i)⁻¹*Components.traceConstant C = K*C := by
    unfold K Components.traceConstant
    ring
  have hsupp := B.time ht
  constructor
  · intro η hη hηS
    have hh := common_component_weighted_integral_le (Q := Q) B.hs hi (weighted ρ) le_rfl
      (hη.continuous.pow 2) (fun _ ↦ sq_nonneg _)
    have hTr := actual_common_central_scalar_trace Q B.hs B.hc B.hcc ht.1 hsupp.1 hsupp.2 hη hηS
    change _ ≤ Components.traceConstant C*s*scalarFirstEnergy t η at hTr
    refine hh.trans ((mul_le_mul_of_nonneg_left hTr (inv_nonneg.mpr hc.le)).trans_eq ?_)
    rw [← mul_assoc,← mul_assoc,hK]
  · intro Y hY
    have hh := common_component_weighted_integral_le (Q := Q) B.hs hi ((weighted ρ).restrict S)
      Measure.restrict_le_self ((smoothRankThree Y).continuous.norm.pow 2) (fun _ ↦ sq_nonneg _)
    have hTr := common_rank_three_trace B ht (h := 1) (by exact ⟨zero_lt_one,le_rfl⟩)
      (by simpa only [one_mul] using ht₁) Y hY
    rw [Real.one_rpow,mul_one,one_mul] at hTr
    refine hh.trans ((mul_le_mul_of_nonneg_left hTr (inv_nonneg.mpr hc.le)).trans_eq ?_)
    rw [← mul_assoc,← mul_assoc,hK]

end YauGap.Geometry
