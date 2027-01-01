module

public import Gap.Recovery.Section10.ActualRetainedMarkerHeat
public import Gap.Endpoint.ActualMarkerMultiplier

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology

/-- On the same exact retained physical w, any W representing w
produces F=Pδ w and all three true P:19 heat estimates.
The output C depends only on the previously fixed order,
majorant cutoff and coefficient, not on dimension, δ or frequency. -/
theorem selected_retained_marker_heat_jets
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ C≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (Iwide:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T)
      (W:Lp ℝ 2 (weighted (I k).ρ))(hW:W=ᵐ[weighted (I k).ρ] P.sec10w i t)
      {δ:ℝ}(hδ:0<δ),
      let n:=(I k).dim
      let ρ:=(I k).ρ
      let s:=r.s k
      let F:=(weightedGraphShift (zero_lt_two.trans_le (I k).dim_ge) (p k)
        (I k).pair.1.continuous (mul_pos hδ (r.scale_pos k))).symm W
      let ψ:=P.sec10Psi i t
      ∃ w:PhysicalCutoff n,
        (w.value=ᵐ[round n] P.sec10w i t)∧
        (∀ᵐy∂round n, w.value y≠0→ψ y=1)∧
        (∀ᵐ y∂round n,roundH2Value F y∈Icc 0 1)∧
        ∀x,‖x‖=Real.sqrt n→
          positiveHeatPrimitive n t (fun y=>|w.laplacian y|) x≤ENNReal.ofReal C∧
          positiveHeatPrimitive n t (fun y=>ρ y*(roundH2Value F y-w.value y)^2/s) x≤ENNReal.ofReal (C*δ)∧
          positiveHeatPrimitive n t (fun y=>‖roundH2Gradient F y-w.gradient y‖^2) x≤ENNReal.ofReal C∧
          positiveHeatPrimitive n t (fun y=>‖w.gradient y‖^2) x≤ENNReal.ofReal C∧
          positiveHeatPrimitive n t (fun y=>‖roundH2Gradient F y‖^2) x≤ENNReal.ofReal (4*C)∧
          ∀h∈Ioc 0 1,positiveHeatPrimitive n (h*t)
            (fun y=>ρ y*(ψ y+(roundH2Value F y)^2)/s) x≤
            ENNReal.ofReal (C*(h^Comparison.gainExponent+δ)):=by
  obtain ⟨C₀,hC₀,hBase⟩:=selected_retained_marker_heat_base L j hj c hc hK
  let lev:=c j*(1/4:ℝ)^4
  have hLev:0<lev:=mul_pos (hc j) (by norm_num)
  let C:=C₀+(1/2+C₀)+4*((1/2+C₀)+(2/lev)*massConstant 16)
  have hM:0≤massConstant 16:=by unfold massConstant;positivity
  have hC:0≤C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro I B r p Nmin J k T α hJ P Iwide i hi t ht W hW δ hδ n ρ s F ψ
  let _ : IsProbabilityMeasure (weighted ρ):=(I k).pair.2.2.1.1
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  obtain ⟨w,hw,hSupp,hCost⟩:=hBase I r p Nmin hJ P Iwide i hi ht
  have hw' : w.value =ᵐ[weighted ρ] P.sec10w i t :=
    (Measure.absolutelyContinuous_of_le_smul (p k).weighted_le).ae_le hw
  have hW':W=ᵐ[weighted ρ] w.value:=hW.trans hw'.symm
  have hInside:∀ᵐ y∂round n,w.value y≠0→ψ y=1:=by
    filter_upwards [hw] with y hy hwy
    apply activationEnlargement_one_of_activation_ne_zero hK
    change P.sec10w i t y ≠ 0
    rwa [←hy]
  have hψB:∀ᵐy∂round n,ψ y∈Icc 0 1:=Eventually.of_forall fun y=>activationEnlargement_between K _
  have hSupp':∀ᵐy∂round n,(w.value y≠0∨ψ y≠0)→
      y∈centralBand (1/8) 16 s (P.Q i).scale t∧lev≤(P.Q i).weight y:=by
    filter_upwards [hSupp] with y hy H
    have hJJ:j∈Finset.Icc 2 J:=Finset.mem_Icc.mpr ⟨hj,hJ⟩
    exact H.elim hy (P.sec10Psi_support hJJ hK i hi t y)
  have hLap (x:Amb n)(hx:‖x‖=Real.sqrt n):
      positiveHeatPrimitive n t (fun y=>|w.laplacian y|) x≤ENNReal.ofReal C₀:=
    (positiveHeatPrimitive_mono_source hn hx w.weak.integrable.abs w.derivativeSource_integrable
      (Eventually.of_forall fun y=>le_add_of_nonneg_right (sq_nonneg ‖w.gradient y‖))).trans (hCost x hx)
  have hRes (x:Amb n)(hx:‖x‖=Real.sqrt n):=
    actual_weak_second_marker_residual hn (p k) (I k).pair (r.scale_pos k) hδ ht.1 hC₀
      W hW' w.weak w.nonnegative_le_one hx (hLap x hx)
  obtain ⟨x₀,hx₀⟩:∃x:Amb n,‖x‖=Real.sqrt n:=
    ⟨(Real.sqrt n) • EuclideanSpace.single (0:Fin (n+2)) (1:ℝ),by simp [norm_smul,Real.sqrt_nonneg]⟩
  refine ⟨w,hw,hInside,(hRes x₀ hx₀).1,?_⟩
  intro x hx
  refine ⟨(hLap x hx).trans (ENNReal.ofReal_le_ofReal (by dsimp [C];linarith [mul_nonneg (by positivity:0≤2/lev) hM])),?_,?_,?_,?_,?_⟩
  · exact (hRes x hx).2.1.trans (ENNReal.ofReal_le_ofReal (by
      rw [mul_comm δ];apply mul_le_mul_of_nonneg_right _ hδ.le
      dsimp [C];linarith [mul_nonneg (by positivity:0≤2/lev) hM]))
  · exact (hRes x hx).2.2.trans (ENNReal.ofReal_le_ofReal (by
      dsimp [C];linarith [mul_nonneg (by positivity:0≤2/lev) hM]))
  · exact (positiveHeatPrimitive_mono_source hn hx (w.weak.jet.2.1.integrable_norm_pow (p:=2) (by norm_num)) w.derivativeSource_integrable
      (Eventually.of_forall fun y=>le_add_of_nonneg_left (abs_nonneg (w.laplacian y)))).trans
      ((hCost x hx).trans (ENNReal.ofReal_le_ofReal (by dsimp [C];linarith [mul_nonneg (by positivity:0≤2/lev) hM])))
  · have hOld : positiveHeatPrimitive n t (fun y=>‖w.gradient y‖^2) x≤ENNReal.ofReal C₀ :=
      (positiveHeatPrimitive_mono_source hn hx (w.weak.jet.2.1.integrable_norm_pow (p:=2) (by norm_num)) w.derivativeSource_integrable
        (Eventually.of_forall fun y=>le_add_of_nonneg_left (abs_nonneg (w.laplacian y)))).trans (hCost x hx)
    have hNew:=marker_first_jet_heat_bound hn (Lp.memLp (roundH2Gradient F)) w.weak.jet.2.1 hx hC₀ (show 0≤1/2+C₀ by positivity) hOld (hRes x hx).2.2
    exact hNew.trans (ENNReal.ofReal_le_ofReal (by dsimp [C];linarith [mul_nonneg (by positivity:0≤2/lev) hM]))
  · intro h hh
    have H:=actual_weak_second_marker_fractional hn (p k) (I k).pair (P.Q i) (Iwide i hi)
      ht hh hδ hC₀ hLev W hW' w.weak w.nonnegative_le_one
      (P.sec10Psi_measurable i t).aestronglyMeasurable hψB hSupp' hx (hLap x hx)
    apply H.trans
    apply ENNReal.ofReal_le_ofReal
    have hV:0≤h^Comparison.gainExponent:=Real.rpow_nonneg hh.1.le _
    dsimp [C]
    nlinarith [mul_nonneg (by positivity:0≤2/lev) hM,
      mul_nonneg (mul_nonneg (by positivity:0≤2/lev) hM) hδ.le,
      mul_nonneg hC₀ hV,mul_nonneg hC₀ hδ.le,mul_nonneg hV (show 0≤1/2+C₀ by positivity),
      mul_nonneg (mul_nonneg (by positivity:0≤2/lev) hM) hV]

end YauGap.Recovery
