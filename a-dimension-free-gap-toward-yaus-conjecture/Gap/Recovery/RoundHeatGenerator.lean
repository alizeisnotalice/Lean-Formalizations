module

public import Gap.Recovery.RoundJointHeat
public import Gap.Recovery.RoundTraceSmoothing
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Moving YauGap.Limit Selection
open scoped InnerProductSpace ContDiff Topology

theorem roundHeatOperator_symmetric {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    (t : ℝ) (f g : Lp ℝ 2 (round n)) :
    ⟪roundHeatOperator hK t f, g⟫_ℝ = ⟪f, roundHeatOperator hK t g⟫_ℝ := by
  unfold roundHeatOperator
  split_ifs with ht
  · exact roundHeatL2_symmetric hK ht f g
  · rfl

set_option maxHeartbeats 600000 in
theorem roundHeatOperator_weakDerivative {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    (f φ : SmoothSphereTests n) {t : ℝ} (ht : 0 < t) :
    let w := smoothRoundH2 (round n) (round_support n) f.val (SmoothSphereTests.smooth f)
    let v := smoothRoundH2 (round n) (round_support n) φ.val (SmoothSphereTests.smooth φ)
    HasDerivAt (fun r => ⟪roundH2Value v, roundHeatOperator hK r (roundH2Value w)⟫_ℝ)
      (-⟪roundH2D n v, roundHeatOperator hK t (roundH2Value w)⟫_ℝ) t := by
  let hf := SmoothSphereTests.smooth f
  let hφ := SmoothSphereTests.smooth φ
  let w := smoothRoundH2 (round n) (round_support n) f.val hf
  let v := smoothRoundH2 (round n) (round_support n) φ.val hφ
  change HasDerivAt (fun r => ⟪roundH2Value v, roundHeatOperator hK r (roundH2Value w)⟫_ℝ)
    (-⟪roundH2D n v, roundHeatOperator hK t (roundH2Value w)⟫_ℝ) t
  have hEq (r : ℝ) : roundHeatOperator hK r (roundH2Value w) =
      classicalRoundHeatLp f.val hf (fun s => heatApply K s f.val) (hK.2.2.2 f.val hf) r :=
    roundHeatOperator_eq_classical hK hf r
  let u : ℝ → Amb n → ℝ := fun r => heatApply K r f.val
  have hu : SolvesRoundHeat f.val u := hK.2.2.2 f.val hf
  have huLap : ContinuousOn (fun p : ℝ × Amb n => lapS (u p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n}) := hLap f.val hf
  have hLoc := round_heat_local_lap_bound u huLap ht
  have hDeriv : HasDerivAt
      (fun r => ⟪roundH2Value v, classicalRoundHeatLp f.val hf u hu r⟫_ℝ)
      (-⟪roundH2D n v, classicalRoundHeatLp f.val hf u hu t⟫_ℝ) t :=
    classicalRoundHeatLp_weakDerivative (u := u) hn hf hu ht hLoc φ
  have hSame : (fun r => ⟪roundH2Value v, roundHeatOperator hK r (roundH2Value w)⟫_ℝ) =ᶠ[𝓝 t]
      (fun r => ⟪roundH2Value v, classicalRoundHeatLp f.val hf
        (fun s => heatApply K s f.val) (hK.2.2.2 f.val hf) r⟫_ℝ) :=
    Eventually.of_forall fun r => congrArg (fun u => ⟪roundH2Value v, u⟫_ℝ) (hEq r)
  exact (hDeriv.congr_of_eventuallyEq hSame).congr_deriv
    (congrArg (fun u => -⟪roundH2D n v, u⟫_ℝ) (hEq t).symm)

set_option maxHeartbeats 600000 in
/-- The heat operator commutes with the real sphere Laplacian on classical data.
Differentiate the identity for two smooth moments and take the initial limit
in the physical L² topology. -/
theorem roundHeatL2_commutes_smooth {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    {s : ℝ} (hs : 0 < s) (g : SmoothSphereTests n) :
    let v := smoothRoundH2 (round n) (round_support n) g.val (SmoothSphereTests.smooth g)
    ∃ w : RoundDomain n, roundH2Value w = roundHeatL2 hK hs (roundH2Value v) ∧
      roundH2D n w = roundHeatL2 hK hs (roundH2D n v) := by
  let J := (roundH2Value : RoundDomain n →L[ℝ] Lp ℝ 2 (round n))
  let D := roundH2D n
  let P := roundHeatOperator hK
  let hg := SmoothSphereTests.smooth g
  let v := smoothRoundH2 (round n) (round_support n) g.val hg
  let F : Amb n → ℝ := heatApply K s (J v)
  let hF := roundHeatL2_smooth hK hs (J v)
  let q : SmoothSphereTests n := ⟨F, hF⟩
  let w := smoothRoundH2 (round n) (round_support n) F hF
  have hW : J w = roundHeatL2 hK hs (J v) := (roundHeatL2_eq_toLp hK hs (J v)).symm
  have hWs : J w = P s (J v) := by simpa [P, roundHeatOperator, hs] using hW
  refine ⟨w, hW, ?_⟩
  have hDens : DenseRange J := by
    simpa [J, shiftedRoundLoad] using
      denseRange_shiftedRoundLoad (n := n) hn (a := 1) (b := 0) zero_lt_one le_rfl
  have hTests := hDens.comp (smoothRoundH2_denseRange (round_support n)) J.continuous
  let E : Set (Lp ℝ 2 (round n)) := {b | ⟪D w, b⟫_ℝ = ⟪P s (D v), b⟫_ℝ}
  have hClosed : IsClosed E :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  have hAll (b : Lp ℝ 2 (round n)) : b ∈ E := by
    apply closure_minimal _ hClosed (hTests b)
    rintro _ ⟨f, rfl⟩
    let hf := SmoothSphereTests.smooth f
    let z := smoothRoundH2 (round n) (round_support n) f.val hf
    have hEqPos (t : ℝ) (ht : 0 < t) :
        ⟪D w, P t (J z)⟫_ℝ = ⟪P s (D v), P t (J z)⟫_ℝ := by
      have hLeft : HasDerivAt (fun r => ⟪J w, P r (J z)⟫_ℝ)
          (-⟪D w, P t (J z)⟫_ℝ) t :=
        roundHeatOperator_weakDerivative hn hK hLap f q ht
      have hRight₀ : HasDerivAt (fun r => ⟪J v, P r (J z)⟫_ℝ)
          (-⟪D v, P (t+s) (J z)⟫_ℝ) (t+s) :=
        roundHeatOperator_weakDerivative hn hK hLap f g (add_pos ht hs)
      have hRight := hRight₀.comp_add_const t s
      have hShift (r : ℝ) (hr : 0 ≤ r) : P (r+s) (J z) = P s (P r (J z)) := by
        calc
          P (r+s) (J z) = P (s+r) (J z) := congrArg (fun a => P a (J z)) (add_comm r s)
          _ = P s (P r (J z)) :=
            congrArg (fun L : Lp ℝ 2 (round n) →L[ℝ] Lp ℝ 2 (round n) => L (J z))
              (roundHeatOperator_comp hn hK hLap hr hs.le)
      have hLocal : (fun r => ⟪J v, P (r+s) (J z)⟫_ℝ) =ᶠ[𝓝 t]
          fun r => ⟪J w, P r (J z)⟫_ℝ := by
        filter_upwards [Ioi_mem_nhds ht] with r hr
        rw [hShift r hr.le, hWs, roundHeatOperator_symmetric hK s]
      have hDeriv := hLeft.unique (hRight.congr_of_eventuallyEq hLocal.symm)
      have hDeriv' := neg_injective hDeriv
      rw [hShift t ht.le, ← roundHeatOperator_symmetric hK s] at hDeriv'
      exact hDeriv'
    have hC : ContinuousOn (fun t => P t (J z)) (Ici (0 : ℝ)) :=
      roundHeatOperator_continuousOn hn hK (J z)
    have hExtend : EqOn (fun t => ⟪D w, P t (J z)⟫_ℝ)
        (fun t => ⟪P s (D v), P t (J z)⟫_ℝ) (Ici (0 : ℝ)) :=
      Set.EqOn.of_subset_closure (s := Ioi (0 : ℝ)) (fun t ht => hEqPos t ht)
        (continuousOn_const.inner hC) (continuousOn_const.inner hC)
        Ioi_subset_Ici_self (by rw [closure_Ioi])
    have hAtZero := hExtend (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    change ⟪D w, J z⟫_ℝ = ⟪P s (D v), J z⟫_ℝ
    have hP0 : P 0 (J z) = J z := by simp [P, roundHeatOperator]
    change ⟪D w, P 0 (J z)⟫_ℝ = ⟪P s (D v), P 0 (J z)⟫_ℝ at hAtZero
    simpa only [hP0] using hAtZero
  have hZero : ⟪D w - P s (D v), D w - P s (D v)⟫_ℝ = 0 := by
    rw [inner_sub_left, sub_eq_zero]
    exact hAll _
  have hEq := sub_eq_zero.mp (inner_self_eq_zero.mp hZero)
  simpa [P, roundHeatOperator, hs] using hEq

end YauGap.Recovery
