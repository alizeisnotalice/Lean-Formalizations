module
public import Gap.Recovery.Section10.ActualPhaseP29FiniteCost
public import Gap.Endpoint.TransferWedge
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

set_option maxHeartbeats 1500000 in
theorem phase_finite_wedge_cost_measurable {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
    (h:ℝ)(hh:0<h)(m:ℕ)(i:ℕ)
    (Y:ℝ→Amb (I k).dim→Amb (I k).dim)(hY:Measurable (Function.uncurry Y)):
    ∃ G:ℝ→ℝ≥0∞,Measurable G∧
      ∀t>0,G t=∫⁻x,ENNReal.ofReal (‖bivector (Y t x)
      (gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,
      heatApply (kernel (I k).dim) v (fun z=>(I k).ρ z*phaseOscillating (P:=P) φ i t z) y) x)‖^2)∂round (I k).dim:=by
  let n:=(I k).dim
  let pair:=(I k).pair
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let g:=phaseOscillating (P:=P) φ i
  have hg:Measurable (Function.uncurry g):=phaseOscillating_joint_measurable (P:=P) hφ i
  have hGi(t:ℝ):Integrable (g t) τ:=
    Integrable.of_bound (phaseOscillating_measurable (P:=P) hφ i t).aestronglyMeasurable 1
      (Eventually.of_forall fun x=>phaseOscillating_bound (P:=P) hφB i t x)
  have hG₂(t:ℝ):MemLp (fun y=>(I k).ρ y*g t y) 2 (round n):=
    selected_phase_oscillating_source_memLp (P:=P) hφ hφB i t
  let a:=fun t:ℝ=>shortDyadicFraction h m*t
  let b:=fun t:ℝ=>h*t
  obtain ⟨D,hD,hDe⟩:=phase_annular_gradient_borel hn pair hg hGi hG₂ a b
    (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  let F(z:ℝ×Amb n):=ENNReal.ofReal (‖bivector (Y z.1 z.2) (D z)‖^2)
  have hF:Measurable F:=by
    unfold F
    simp_rw [bivector_norm_sq_gram]
    exact (((hY.norm.pow_const 2).mul (hD.norm.pow_const 2)).sub ((hY.inner hD).pow_const 2)).ennreal_ofReal
  refine ⟨fun t=>∫⁻x,F (t,x)∂round n,hF.lintegral_prod_right',?_⟩
  intro t ht
  apply lintegral_congr
  intro x
  unfold F
  rw [hDe t (mul_pos (shortDyadicFraction_pos hh m) ht)
    (mul_le_mul_of_nonneg_right (shortDyadicFraction_le hh m) ht.le) x]
end YauGap.Recovery
