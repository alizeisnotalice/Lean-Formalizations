module
public import Gap.Paper.FixedRankSmoothJet
public import Gap.Geometry.LocalJetsMeasurable

@[expose] public noncomputable section
namespace YauGap.Geometry
open MeasureTheory YauGap.Selection
open scoped ContDiff
set_option maxHeartbeats 2200000
variable {n rank:ℕ}{X:Type*}[MeasurableSpace X]
theorem fixedRank_lie_measurable {U : X → Amb n → FixedRank n rank} (hU : Measurable (Function.uncurry U))
    (hd : ∀ r, ContDiff ℝ ∞ (U r)) (K : End n) :
    Measurable (fun q : X × Amb n => fixedRankLieDerivative K (U q.1) q.2) := by
  have hD := measurable_parameter_derivative hU measurable_fst measurable_snd
    (K.continuous.measurable.comp measurable_snd) (fun q => (hd q.1).differentiable (by simp) q.2)
  have he:(fun q:X×Amb n=>fixedRankLieDerivative K (U q.1) q.2)=
      fun q=>fderiv ℝ (U q.1) q.2 (K q.2)+fixedRankSlotCLM K (U q.1 q.2):=
    funext fun q=>fixedRankLieDerivative_decompose K (hd q.1) q.2
  rw [he]
  exact hD.add ((fixedRankSlotCLM K).continuous.measurable.comp hU)

theorem fixedRank_jet_measurable {U : X → Amb n → FixedRank n rank} (hU : Measurable (Function.uncurry U))
    (hd : ∀ r, ContDiff ℝ ∞ (U r)) :
    Measurable (fun q : X × Amb n => fixedRankJet (U q.1) q.2) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => FixedRank n rank)).symm.continuous.measurable.comp
  exact Measurable.of_eval fun i => (measurable_const (a := Real.sqrt (1/(2*(n : ℝ))))).smul
    (fixedRank_lie_measurable hU hd (coordinateKilling i))

theorem fixedRank_full_jet_measurable {U : X → Amb n → FixedRank n rank} (hU : Measurable (Function.uncurry U))
    (hd : ∀ r, ContDiff ℝ ∞ (U r)) :
    Measurable (fun q : X × Amb n => fixedRankFullJet (U q.1) q.2) := by
  apply (WithLp.prod_continuous_toLp 2 (FixedRank n rank) (FixedRankLieJetSpace n rank)).measurable.comp
  exact ((measurable_const (a := Real.sqrt (1:ℝ)⁻¹*1)).smul hU).prodMk
    ((measurable_const (a := (1:ℝ))).smul (fixedRank_jet_measurable hU hd))


end YauGap.Geometry
