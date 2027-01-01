module
public import Gap.Recovery.Section10.ActualPhaseP32HeatFields
public import Gap.Recovery.Section10.ActualFrequencyReceiver
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
namespace RecoveryRetainedSelection
variable (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

set_option maxHeartbeats 1300000 in
theorem sec10MarkerHeatLaw_start_marginal {h:ℝ}(hh:0<h)
    {G:ℕ×(ℝ×Amb (I k).dim)→ℝ≥0∞}(hG:Measurable G):
    (∫⁻q,G (P.phasePairStart q)∂P.sec10MarkerHeatLaw h)=
      ∫⁻z,ENNReal.ofReal (P.sec10U z)*G z∂P.sec10AreaLaw:=by
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  rw [P.sec10MarkerHeatLaw_lintegral h (G:=fun q=>G (P.phasePairStart q)) (hG.comp P.phasePairStart_measurable)]
  unfold sec10AreaLaw
  rw [sec10RowAreaLaw_lintegral _ _ _ _ (F:=fun z=>ENNReal.ofReal (P.sec10U z)*G z) (P.sec10U_measurable.ennreal_ofReal.mul hG)]
  unfold recoveryBracket
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr_ae
  filter_upwards [logTime_ae_pos T] with t ht
  apply lintegral_congr_ae
  filter_upwards [(I k).pair.2.2.1.2.1] with y hy
  have hK:Measurable (fun x:Amb n=>ENNReal.ofReal (kernel n (h*t) x y)):=
    (measurable_round_kernel_lintegral n h).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  change (∫⁻x,ENNReal.ofReal (kernel n (h*t) x y)*ENNReal.ofReal (P.sec10U (i,t,y))*G (i,t,y)∂round n)=_
  rw [show (fun x=>ENNReal.ofReal (kernel n (h*t) x y)*ENNReal.ofReal (P.sec10U (i,t,y))*G (i,t,y))=
    (fun x=> (ENNReal.ofReal (P.sec10U (i,t,y))*G (i,t,y))*ENNReal.ofReal (kernel n (h*t) x y)) by ext x; ac_rfl]
  rw [lintegral_const_mul _ hK]
  rw [show (fun x=>ENNReal.ofReal (kernel n (h*t) x y))=(fun x=>ENNReal.ofReal (kernel n (h*t) y x)) by ext x; rw [kernel_symm (h*t) x y]]
  rw [←ofReal_integral_eq_lintegral_ofReal ((isotropic_round_stress hn).integrable (kernel_slice hn (mul_pos hh ht) y).continuous)
    ((round_support n).mono fun x hx=>(kernel_positive hn (mul_pos hh ht) hy hx).le),
    kernel_mass hn (mul_pos hh ht) hy,ENNReal.ofReal_one,mul_one]

theorem phaseActivationField_frequency (h freq:ℝ):
    (∫⁻q,ENNReal.ofReal (P.phaseActivationField freq q)∂P.sec10MarkerHeatLaw h)=
      P.list.physicalFrequencyBracket h freq:=by
  rw [P.sec10MarkerHeatLaw_lintegral h (P.phaseActivationField_measurable freq).ennreal_ofReal]
  unfold recoveryBracket RecoveryGradientList.physicalFrequencyBracket
  have hI:P.list.indices=P.indices:=by rfl
  rw [hI]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro x
  unfold phaseActivationField phasePairStart phasePairDifference cosineDefect
  rw [P.displacementActivation_exact]
  have hu:0≤P.sec10U (i,t,y):=risingCutoff_nonneg _ _ _
  rw [ENNReal.ofReal_mul hu,pow_two]
  unfold sec10U
  simp only [mul_assoc]
end RecoveryRetainedSelection
end YauGap.Recovery
