module
public import Gap.Recovery.Section10.ActualPhaseP32HeatDifference
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseSecondMarkerData
variable (D:ActualPhaseSecondMarkerData P δ C hδ)
set_option maxHeartbeats 1600000 in
theorem phaseInitialError_heat_bound {ψ:ℝ→ℝ}(hψ:Measurable ψ)
    (hψ1:∀v∈Icc (1/2:ℝ) 3,ψ v=1)(hK:0<K)
    {A M:ℝ}(hA:0≤A)(hM:0≤M)(hC:0≤C)
    (hLip:∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,
      |risingCutoff (1/3) (2/3) x-risingCutoff (1/3) (2/3) y| ≤ A*|x-y|)
    (hMass:P.list.mass≤ENNReal.ofReal M){h:ℝ}(hh:0<h):
    (∫⁻q,ENNReal.ofReal (D.phaseInitialError ψ (P.phasePairStart q))∂P.sec10MarkerHeatLaw h)≤
      ENNReal.ofReal (A*(Real.sqrt M*Real.sqrt (δ*C))):=by
  rw [P.sec10MarkerHeatLaw_start_marginal hh (G:=fun q=>ENNReal.ofReal (D.phaseInitialError ψ q))
    (D.phaseInitialError_measurable hψ).ennreal_ofReal]
  let _ : IsProbabilityMeasure (weighted (I k).ρ):=(I k).pair.2.2.1.1
  let μ:=P.sec10AreaLaw
  let a:=P.sec10U
  let e:=D.sec10F-P.sec10W
  have ha:Measurable a:=P.sec10U_measurable
  have he:Measurable e:=D.sec10F_measurable.sub P.sec10W_measurable
  have ha₀:∀x,0≤a x:=fun x=>risingCutoff_nonneg _ _ _
  have hAct:(∫⁻x,ENNReal.ofReal ((a x)^2)∂μ)≤ENNReal.ofReal M:=by
    have heq : (∫⁻x,ENNReal.ofReal ((a x)^2)∂μ)=P.list.mass:=by
      simp_rw [ENNReal.ofReal_pow (ha₀ _)]
      exact P.sec10AreaLaw_mass_activation
    exact heq.le.trans hMass
  have hRes:(∫⁻x,ENNReal.ofReal ((e x)^2)∂μ)≤ENNReal.ofReal (δ*C):=by
    rw [ENNReal.ofReal_mul hδ.le]
    exact D.sec10F_residual
  have hCS:=lintegral_recovery_sqrt_mul_le μ (ha.pow_const 2) (he.pow_const 2)
    (Eventually.of_forall fun x=>sq_nonneg (a x)) (Eventually.of_forall fun x=>sq_nonneg (e x))
    hM (mul_nonneg hδ.le hC) hAct hRes
  have hS : (∫⁻x,ENNReal.ofReal (a x*|e x|)∂μ)≤ENNReal.ofReal (Real.sqrt M*Real.sqrt (δ*C)):=by
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (ha₀ _)] using hCS
  have hMeas:Measurable (fun x=>ENNReal.ofReal (a x*|e x|)):=
    (ha.mul (continuous_abs.measurable.comp he)).ennreal_ofReal
  have hPoint:∀ᵐ q∂μ,a q*D.phaseInitialError ψ q≤A*(a q*|e q|):=by
    have hInd:∀ᵐ q∂μ,q.1∈P.indices:=
      sec10RowAreaLaw_ae P.indices P.list.weight T (weighted (I k).ρ)
        (measurable_fst (Finset.finite_toSet P.indices).measurableSet) (fun i hi=>ae_of_all _ fun t=>ae_of_all _ fun y=>hi)
    filter_upwards [hInd] with q hq
    let u:=a q
    let w:=P.sec10W q
    have hU:u=risingCutoff (1/3) (2/3) w:=rfl
    have hψE:P.list.f q.1 q.2.2=(P.ctx q.1 q.2.1 q.2.2) 0:=by
      change (amplitudeLevel q.1)⁻¹*r.a k q.2.2 = r.a k q.2.2/amplitudeLevel q.1
      rw [div_eq_mul_inv,mul_comm]
    by_cases hu:u=0
    · change u*D.phaseInitialError ψ q≤A*(u*|e q|)
      rw [hu]; simp
    have hw:w≠0:=by
      intro h; apply hu; rw [hU,h];exact risingCutoff_zero (by norm_num) (by norm_num)
    have hSup:=activationWeight_support hK hw
    have hψ1':ψ (P.list.f q.1 q.2.2)=1:=hψ1 _ ⟨by rw [hψE];linarith only [hSup.1.1],by rw [hψE];linarith only [hSup.1.2]⟩
    have hD:=hLip (D.sec10F q) (D.sec10F_between q) w (activationWeight_le_one K _)
    have hEq:D.phaseInitialError ψ q=
      |risingCutoff (1/3) (2/3) (D.sec10F q)-u|:=by
      unfold phaseInitialError displacementMarkerOnArea displacementMarker sec10F
      rw [if_pos hq,if_pos hq,hψ1',mul_one]
    rw [hEq,hU]
    change u*|risingCutoff (1/3) (2/3) (D.sec10F q)-risingCutoff (1/3) (2/3) w|≤A*(u*|D.sec10F q-w|)
    exact (mul_le_mul_of_nonneg_left hD (ha₀ q)).trans_eq (by ring)
  calc
    _≤∫⁻q,ENNReal.ofReal A*ENNReal.ofReal (a q*|e q|)∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [hPoint] with q hq
      rw [←ENNReal.ofReal_mul hA,←ENNReal.ofReal_mul (ha₀ q)]
      exact ENNReal.ofReal_le_ofReal hq
    _≤_:=by
      rw [lintegral_const_mul _ hMeas,ENNReal.ofReal_mul hA]
      exact mul_le_mul_of_nonneg_left hS bot_le
end ActualPhaseSecondMarkerData
end YauGap.Recovery
