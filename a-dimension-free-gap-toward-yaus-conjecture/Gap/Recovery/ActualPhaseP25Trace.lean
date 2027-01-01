module
public import Gap.Recovery.ActualPhaseProjectionDual
public import Gap.Recovery.ActualPhaseSupportEnergy
public import Gap.Recovery.ActualPhaseCenterWeightSupport
public import Gap.Recovery.ActualPhaseP19Trace

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

/-- The actual uniform P19 residual trace on the jointly measurable
marker from P18, in precisely the original normalization ρe²/s. -/
theorem actual_phase_P19_residual_selected (L : NNReal) (j : ℕ) (hj : 2≤j)
    (c : ℕ→ℝ) (hc : ∀ j,0<c j) {K : ℝ} (hK : 0<K) :
    ∃ H≥0,∀ (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
      (p : ∀ k,RoundDensityBounds (I k).ρ) (Nmin : ℕ→ℕ) {J k : ℕ} {T α : ℝ}
      (hJ : j≤J) (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (Iwide : ∀ i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
      (i : ℕ) (hi : i∈P.indices) (t : ℝ) (ht : t∈Ioc 0 T),
      ∀ᵐ x ∂round (I k).dim,positiveHeatPrimitive (I k).dim t
        (fun y=>(I k).ρ y*(S.second.F i (t,y)-P.phaseWeight i t y)^2/r.s k) x≤
        ENNReal.ofReal (H*δ) := by
  obtain ⟨H,hH,hHeat⟩ := selected_retained_marker_heat L j hj c hc hK
  refine ⟨H,hH,?_⟩
  intro I B r p Nmin J k T α hJ P Iwide δ C hδ S i hi t ht
  have hW : S.second.W i t=ᵐ[weighted (I k).ρ] P.sec10w i t := (S.second.fields i hi).2.2.2.2.2.2.1 t
  obtain ⟨w,hw,hInside,hF,hB⟩ := hHeat I r p Nmin hJ P Iwide i hi ht (S.second.W i t) hW hδ
  let U := S.second.domain i t
  have hEq : (fun y=>(I k).ρ y*(S.second.F i (t,y)-P.phaseWeight i t y)^2/r.s k)
     =ᵐ[round (I k).dim] (fun y=>(I k).ρ y*(roundH2Value U y-w.value y)^2/r.s k) := by
    filter_upwards [(S.second.fields i hi).2.2.2.2.2.2.2 t |>.1,hw] with y hy hw'
    change _=(I k).ρ y*(roundH2Value U y-w.value y)^2/r.s k
    have hV : roundH2Value U y=S.second.F i (t,y) := hy
    have hw'' : w.value y=P.phaseWeight i t y := hw'
    rw [hV,hw'']
  filter_upwards [round_support (I k).dim] with x hx
  have he : positiveHeatPrimitive (I k).dim t
    (fun y=>(I k).ρ y*(S.second.F i (t,y)-P.phaseWeight i t y)^2/r.s k) x=
    positiveHeatPrimitive (I k).dim t (fun y=>(I k).ρ y*(roundH2Value U y-w.value y)^2/r.s k) x :=
    by
      unfold positiveHeatPrimitive
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 t))] with l hl
      congr 1
      simp only [heatApply,ite_eq_right hl.1.ne']
      apply integral_congr_ae
      filter_upwards [hEq] with y hy
      rw [hy]
  rw [he]
  exact (hB x hx).2.1

end YauGap.Recovery
