module

public import Gap.Recovery.WeakPrimitiveAnnularJet
public import Gap.Recovery.WeakBivectorHeatCommutation

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint TensorProduct
open scoped ContDiff Topology ENNReal TensorProduct

variable {n : ℕ}

/-- The true positive-time remainder of the primitive is the heat
operator applied to the first part of the primitive. -/
theorem roundHeatL2Primitive_time_shift (hn : 0 < n) {t q : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q) (f : RoundL2 n) :
    roundHeatL2Primitive hn (add_nonneg ht hq) f-roundHeatL2Primitive hn hq f =
      roundHeatL2At hn q (roundHeatL2Primitive hn ht f) := by
  let P := roundHeatL2At hn
  change (∫ r in 0..(t+q),P r f)-(∫ r in 0..q,P r f) = P q (∫ r in 0..t,P r f)
  have hI (a b : ℝ) : IntervalIntegrable (fun r => P r f) volume a b :=
    (roundHeatL2At_continuous hn f).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 q) (hI q (t+q)),add_sub_cancel_left,
    ← (P q).intervalIntegral_comp_comm (hI 0 t)]
  have hshift := intervalIntegral.integral_comp_add_right (fun r => P r f) (a := 0) (b := t) q
  rw [zero_add] at hshift
  rw [← hshift]
  apply intervalIntegral.integral_congr
  intro r hr
  have hr₀ : 0 ≤ r := (show r ∈ Icc 0 t by rwa [uIcc_of_le ht] at hr).1
  change P (r+q) f = P q (P r f)
  rw [add_comm r q,roundHeatL2At_comp_apply hn hq hr₀]

/-- Graph equality after a heat shift, with the true smooth positive-time
representative of the weak L² value. -/
theorem roundPrimitiveGraphMap_graph_time_shift (hn : 0 < n)
    {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (f : RoundL2 n) :
    let U := roundPrimitiveGraphMap hn ht.le f
    let F := heatApply (kernel n) q (roundH2Value U)
    let hF : ContDiff ℝ ∞ F :=
      round_heatApply_smooth_integrable hn hq ((Lp.memLp (roundH2Value U)).integrable (by norm_num))
    roundPrimitiveGraphMap hn (add_nonneg ht.le hq.le) f-roundPrimitiveGraphMap hn hq.le f =
      smoothRoundH2 (round n) (round_support n) F hF := by
  intro U F hF
  apply roundH2Value_injective hn
  rw [map_sub,(roundPrimitiveGraphMap_spec hn (add_nonneg ht.le hq.le) f).1,
    (roundPrimitiveGraphMap_spec hn hq.le f).1,roundHeatL2Primitive_time_shift hn ht.le hq.le]
  have hU : (Lp.memLp (roundH2Value U)).toLp (roundH2Value U) = roundH2Value U :=
    Lp.ext (Lp.memLp (roundH2Value U)).coeFn_toLp
  have hA₀ : roundHeatL2At hn q ((Lp.memLp (roundH2Value U)).toLp (roundH2Value U)) =ᵐ[round n] F :=
    roundHeatAt_ae_heatApply hn hq (Lp.memLp (roundH2Value U))
  have hValue : roundH2Value U = roundHeatL2Primitive hn ht.le f :=
    (roundPrimitiveGraphMap_spec hn ht.le f).1
  rw [hU,hValue] at hA₀
  have hB : roundH2Value (smoothRoundH2 (round n) (round_support n) F hF) =ᵐ[round n] F :=
    (memLp_roundSupport (round_support n) hF.continuous).coeFn_toLp
  exact Lp.ext (hA₀.trans hB.symm)

end YauGap.Recovery
