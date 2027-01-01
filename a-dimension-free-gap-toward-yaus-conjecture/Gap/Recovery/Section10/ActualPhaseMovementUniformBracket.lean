module

public import Gap.Recovery.Section10.ActualPhaseMovementBracket
public import Gap.Recovery.ActualRecoverySelectedTail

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

set_option maxHeartbeats 1000000 in
/-- Actual global square movement error from the original u τ heat law and
the literal marker-gradient budget. The kernel and both endpoints use the
same original retained row. -/
theorem actual_marker_squared_movement_of_row
    {C₀:ℝ}(hC₀:0≤C₀)
    (hMove:∀i∈P.indices,∀t∈Ioc 0 T,
      Transport.Range (P.Q i) (1/8) 16 T→
      ∀h∈Ioc (0:ℝ) 1,∀{m:Amb (I k).dim→ℝ}{dm:Amb (I k).dim→Amb (I k).dim},
      VolumeHOne m dm→
      (∫ y,∫ x,kernel (I k).dim (h*t) x y*(m x-m y)^2∂round (I k).dim
        ∂P.sec10MarkerStartingLaw i t)≤C₀*h^(49/100:ℝ)*
        ((r.s k)*(∫x,‖dm x‖^2∂round (I k).dim)))
    (hRange:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T):
    ∀ {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀x,φ x∈Icc 0 1)
      {h:ℝ}(hh:h∈Ioc (0:ℝ) 1),
    (∫⁻q,ENNReal.ofReal ((D.displacementMarkerDifference φ q)^2)∂P.sec10MarkerHeatLaw h)≤
      ENNReal.ofReal (C₀*h^(49/100:ℝ))*
      recoveryBracket P.indices P.list.weight T
        (fun i t=>∫⁻x,ENNReal.ofReal (r.s k*‖D.displacementMarkerGradient φ i t x‖^2)∂round (I k).dim):=by
  intro φ hφ hφB h hh
  let n:=(I k).dim
  let s:=r.s k
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let B₀:=C₀*h^(49/100:ℝ)
  have hB₀:0≤B₀:=mul_nonneg hC₀ (Real.rpow_nonneg hh.1.le _)
  let E i t:=∫⁻ x,ENNReal.ofReal (s*‖D.displacementMarkerGradient φ i t x‖^2)∂round n
  have hE(i:ℕ)(hi:i∈P.indices):Measurable (E i):=
    (((D.displacementMarkerGradient_measurable hφ i hi).norm.pow_const 2).const_mul s).ennreal_ofReal.lintegral_prod_right'
  rw [P.sec10MarkerHeatLaw_lintegral h ((D.displacementMarkerDifference_measurable hφ.continuous.measurable).pow_const 2).ennreal_ofReal]
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>ENNReal.ofReal B₀*E i t) ?_).trans_eq
    (recoveryBracket_const_mul _ _ _ hE _)
  intro i hi
  have hTime:∀ᵐt∂logTime T,t∈Ioc 0 T:=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hTime] with t ht
  let u:=fun y=>P.sec10U (i,t,y)
  let m:=D.displacementMarker φ i t
  let dm:=D.displacementMarkerGradient φ i t
  have hmJet:=D.displacementMarker_jet hφ i hi t
  let ν:=P.sec10MarkerStartingLaw i t
  have hνAc:ν≪τ:=withDensity_absolutelyContinuous _ _
  have hν:∀ᵐy∂ν,‖y‖=Real.sqrt n:=hνAc.ae_le (I k).pair.2.2.1.2.1
  have hu:Measurable u:=P.sec10U_measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have huB:∀y,u y≤1:=fun y=>risingCutoff_le_one _ _ _
  have hu₀:∀y,0≤u y:=fun y=>risingCutoff_nonneg _ _ _
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hm:Measurable m:=by
    exact ((risingCutoff_smooth (1/3) (2/3)).continuous.measurable.comp
      ((D.fields i hi).1.comp (measurable_const.prodMk measurable_id))).mul
      (hφ.continuous.measurable.comp (P.list.f_smooth i).continuous.measurable)
  have hmB:∀y,m y∈Icc (0:ℝ) 1:=by
    intro y
    have H:=D.displacementMarkerOnArea_between hφB (i,t,y)
    simpa only [displacementMarkerOnArea,hi,if_true] using H
  have hEq:=actual_weighted_movement_pair hn (mul_pos hh.1 ht.1) τ (I k).pair.2.2.1.2.1 hu huB hm hmB
  have hRow:=hMove i hi t ht (hRange i hi) h hh hmJet
  have hGrad:(∫⁻x,ENNReal.ofReal (s*‖dm x‖^2)∂round n)=
      ENNReal.ofReal (s*(∫x,‖dm x‖^2∂round n)):=by
    rw [←integral_const_mul,ofReal_integral_eq_lintegral_ofReal
      ((hmJet.2.1.integrable_norm_pow (p:=2) (by norm_num)).const_mul s)
      (Eventually.of_forall fun _=>mul_nonneg (r.scale_pos k).le (sq_nonneg _))]
  change (∫⁻y,∫⁻x,ENNReal.ofReal (kernel n (h*t) x y)*ENNReal.ofReal (u y)*
    ENNReal.ofReal ((D.displacementMarkerDifference φ (i,t,y,x))^2)∂round n∂τ)≤_
  simp only [displacementMarkerDifference,displacementMarkerOnArea,hi,if_true]
  rw [hEq,show E i t=(∫⁻x,ENNReal.ofReal (s*‖dm x‖^2)∂round n) from rfl,hGrad,
    ←ENNReal.ofReal_mul hB₀]
  exact ENNReal.ofReal_le_ofReal hRow

end ActualPhaseSecondMarkerData

end YauGap.Recovery
