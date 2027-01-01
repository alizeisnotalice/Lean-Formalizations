module

public import Gap.Recovery.Section10.ActualPhaseMarkerMovement
public import Gap.Recovery.Section10.ActualPhaseMovementMass
public import Gap.Recovery.Section10.ActualMarkerErrorBracket

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}

namespace RecoveryRetainedSelection
variable (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

abbrev PhasePairSample (n : ℕ) := ℕ×(ℝ×(Amb n×Amb n))

/-- Joint literal starting-marker heat law for the final movement error.
The source density is u(y) (one power), the physical endpoint order is
(t,y,x), and the original finite retained log-time weights are kept. -/
def sec10MarkerHeatLaw (h:ℝ):Measure (PhasePairSample (I k).dim):=
  (sec10RowAreaLaw P.indices P.list.weight T ((weighted (I k).ρ).prod (round (I k).dim))).withDensity
    (fun q=>ENNReal.ofReal (kernel (I k).dim (h*q.2.1) q.2.2.2 q.2.2.1)*
      ENNReal.ofReal (P.sec10U (q.1,q.2.1,q.2.2.1)))

theorem sec10MarkerHeatLaw_density_measurable (h:ℝ):
    Measurable (fun q:PhasePairSample (I k).dim=>ENNReal.ofReal
      (kernel (I k).dim (h*q.2.1) q.2.2.2 q.2.2.1)*
      ENNReal.ofReal (P.sec10U (q.1,q.2.1,q.2.2.1))):=
  ((measurable_round_kernel_lintegral (I k).dim h).comp measurable_snd).mul
    (P.sec10U_measurable.comp (measurable_fst.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.fst))).ennreal_ofReal

set_option maxHeartbeats 1200000 in
theorem sec10MarkerHeatLaw_lintegral (h:ℝ)
    {G:PhasePairSample (I k).dim→ℝ≥0∞}(hG:Measurable G):
    (∫⁻q,G q∂P.sec10MarkerHeatLaw h)=
      recoveryBracket P.indices P.list.weight T (fun i t=> ∫⁻y,∫⁻x,
        ENNReal.ofReal (kernel (I k).dim (h*t) x y)*
        ENNReal.ofReal (P.sec10U (i,t,y))*G (i,t,y,x)
        ∂round (I k).dim∂weighted (I k).ρ):=by
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  have hm:=P.sec10MarkerHeatLaw_density_measurable h
  unfold sec10MarkerHeatLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hG,
    sec10RowAreaLaw_lintegral _ _ _ _ (hm.mul hG)]
  unfold recoveryBracket
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply lintegral_congr
  intro t
  have hp:Measurable (fun yx:Amb n×Amb n=>ENNReal.ofReal (kernel n (h*t) yx.2 yx.1)*
        ENNReal.ofReal (P.sec10U (i,t,yx.1))*G (i,t,yx.1,yx.2)):=
    (hm.mul hG).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact lintegral_prod _ hp.aemeasurable

theorem sec10MarkerHeatLaw_mass {h:ℝ}(hh:0<h):
    P.sec10MarkerHeatLaw h univ=
      recoveryBracket P.indices P.list.weight T (fun i t=>(P.sec10MarkerStartingLaw i t) univ):=by
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have he:=P.sec10MarkerHeatLaw_lintegral h (G:=fun _=>1) measurable_const
  simp only [lintegral_const,one_mul,mul_one] at he
  rw [he]
  unfold recoveryBracket
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply lintegral_congr_ae
  filter_upwards [logTime_ae_pos T] with t ht
  unfold sec10MarkerStartingLaw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply lintegral_congr_ae
  filter_upwards [(I k).pair.2.2.1.2.1] with y hy
  have hK:Measurable (fun x:Amb n=>ENNReal.ofReal (kernel n (h*t) x y)):=
    (measurable_round_kernel_lintegral n h).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  change (∫⁻x,ENNReal.ofReal (kernel n (h*t) x y)*ENNReal.ofReal (P.sec10U (i,t,y))∂round n)=_
  rw [show (fun x=>ENNReal.ofReal (kernel n (h*t) x y)*ENNReal.ofReal (P.sec10U (i,t,y)))=(fun x=>ENNReal.ofReal (P.sec10U (i,t,y))*ENNReal.ofReal (kernel n (h*t) x y)) by ext x; exact mul_comm _ _]
  rw [lintegral_const_mul _ hK]
  rw [show (fun x=>ENNReal.ofReal (kernel n (h*t) x y))=(fun x=>ENNReal.ofReal (kernel n (h*t) y x)) by ext x; rw [kernel_symm (h*t) x y]]
  rw [←ofReal_integral_eq_lintegral_ofReal ((isotropic_round_stress hn).integrable (kernel_slice hn (mul_pos hh ht) y).continuous)
    ((round_support n).mono fun x hx=>(kernel_positive hn (mul_pos hh ht) hy hx).le),
    kernel_mass hn (mul_pos hh ht) hy,ENNReal.ofReal_one,mul_one]
  rfl

end RecoveryRetainedSelection

end YauGap.Recovery
