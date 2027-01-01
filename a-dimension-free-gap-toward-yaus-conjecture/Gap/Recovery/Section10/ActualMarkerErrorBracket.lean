module

public import Gap.Recovery.Section10.ActualInitialMarkerReplacement
public import Gap.Recovery.RecoveryBracketCauchy

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology

/-- Single physical weighted area measure on the original index/time/point
triples, with no added sampling or change to the log-time weights. -/
def sec10RowAreaLaw (indices:Finset ℕ)(weight:ℕ→ℝ≥0∞)(T:ℝ)
    {X:Type*}[MeasurableSpace X](μ:Measure X):Measure (ℕ×(ℝ×X)):=
  ∑i∈indices,weight i • Measure.map (fun p=>(i,p)) ((logTime T).prod μ)

theorem sec10RowAreaLaw_lintegral (indices:Finset ℕ)(weight:ℕ→ℝ≥0∞)(T:ℝ)
    {X:Type*}[MeasurableSpace X](μ:Measure X)[SFinite μ]
    {F:ℕ×(ℝ×X)→ℝ≥0∞}(hF:Measurable F):
    (∫⁻ x,F x∂sec10RowAreaLaw indices weight T μ)=
      ∑i∈indices,weight i*(∫⁻t,∫⁻y,F (i,t,y)∂μ∂logTime T):=by
  rw [sec10RowAreaLaw,lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i hi
  have hm:Measurable (fun p:ℝ×X=>(i,p)):=measurable_const.prodMk measurable_id
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hF hm]
  congr 1
  have hFi:Measurable (fun a:ℝ×X=>F (i,a)):=hF.comp hm
  exact lintegral_prod _ hFi.aemeasurable

theorem sec10RowAreaLaw_ae (indices:Finset ℕ)(weight:ℕ→ℝ≥0∞)(T:ℝ)
    {X:Type*}[MeasurableSpace X](μ:Measure X)[SFinite μ]
    {P:ℕ×(ℝ×X)→Prop}(hP:MeasurableSet {x|P x})
    (h:∀i∈indices,∀ᵐt∂logTime T,∀ᵐy∂μ,P (i,t,y)):
    ∀ᵐx∂sec10RowAreaLaw indices weight T μ,P x:=by
  rw [sec10RowAreaLaw,ae_finsetSum_measure_iff]
  intro i hi
  apply Measure.ae_smul_measure _ (weight i)
  have hm:Measurable (fun p:ℝ×X=>(i,p)):=measurable_const.prodMk measurable_id
  rw [ae_map_iff hm.aemeasurable hP]
  exact (Measure.ae_prod_iff_ae_ae (hP.preimage hm)).2 (h i hi)

namespace RecoveryRetainedSelection

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

def sec10AreaLaw : Measure (ℕ×(ℝ×Amb (I k).dim)):=
  sec10RowAreaLaw P.indices P.list.weight T (weighted (I k).ρ)

def sec10U (x:ℕ×(ℝ×Amb (I k).dim)):ℝ:=
  activatedFactor K (P.ctx x.1 x.2.1 x.2.2)

def sec10W (x:ℕ×(ℝ×Amb (I k).dim)):ℝ:=
  P.sec10w x.1 x.2.1 x.2.2

theorem sec10U_measurable : Measurable P.sec10U := by
  apply measurable_from_prod_countable_right
  intro i
  exact (((risingCutoff_smooth (1/3) (2/3)).continuous.comp
    (activationWeight_smooth K).continuous).measurable.comp (P.ctx_measurable i))

theorem sec10W_measurable : Measurable P.sec10W := by
  apply measurable_from_prod_countable_right
  intro i
  exact (activationWeight_smooth K).continuous.measurable.comp (P.ctx_measurable i)

theorem sec10AreaLaw_mass_activation:
    (∫⁻x,ENNReal.ofReal (P.sec10U x)^2∂P.sec10AreaLaw)=P.list.mass:=by
  let _ : IsProbabilityMeasure (weighted (I k).ρ):=(I k).pair.2.2.1.1
  rw [sec10AreaLaw,sec10RowAreaLaw_lintegral _ _ _ _ (P.sec10U_measurable.ennreal_ofReal.pow_const 2),
    P.list_mass]
  rfl

/-- The exact second-marker initial error in the last paragraph after
P32 from the original selected family's mass and P18 residual square.
The geometric rate √δ is obtained from global Cauchy–Schwarz, not a
per-row time-mass bound. No fixed-frequency analytic hypothesis is used. -/
theorem sec10_initial_error_bracket
    {φ:ℝ→ℝ}(hφ:Measurable φ)(hφ1:∀x∈Icc (1/2:ℝ) 3,φ x=1)(hK:0<K):
    ∃ C≥0,∀ (F:ℕ×(ℝ×Amb (I k).dim)→ℝ)(hF:Measurable F)
      (hFB:∀ᵐ x∂P.sec10AreaLaw,F x∈Icc 0 1)
      {M E:ℝ}(hM:0≤M)(hE:0≤E)
      (hMass:P.list.mass≤ENNReal.ofReal M)
      (hRes:(∫⁻x,ENNReal.ofReal ((F x-P.sec10W x)^2)∂P.sec10AreaLaw)≤ENNReal.ofReal E),
      (∫⁻x,ENNReal.ofReal (P.sec10U x*
        |risingCutoff (1/3) (2/3) (F x)*φ (P.list.f x.1 x.2.2)-P.sec10U x|)
        ∂P.sec10AreaLaw)≤ENNReal.ofReal (C*(Real.sqrt M*Real.sqrt E)):=by
  obtain ⟨C,hC,hLip⟩:=P.sec10_marker_replacement hφ1 hK
  refine ⟨C,hC,?_⟩
  intro F hF hFB M E hM hE hMass hRes
  let μ:=P.sec10AreaLaw
  let a:=P.sec10U
  let e:=F-P.sec10W
  have ha:Measurable a:=P.sec10U_measurable
  have he:Measurable e:=hF.sub P.sec10W_measurable
  have ha₀:∀x,0≤a x:=fun x=>risingCutoff_nonneg _ _ _
  have hA:(∫⁻x,ENNReal.ofReal ((a x)^2)∂μ)≤ENNReal.ofReal M:=by
    have heq : (∫⁻x,ENNReal.ofReal ((a x)^2)∂μ)=P.list.mass:=by
      simp_rw [ENNReal.ofReal_pow (ha₀ _)]
      exact P.sec10AreaLaw_mass_activation
    exact heq.le.trans hMass
  have hCS:=lintegral_recovery_sqrt_mul_le μ (ha.pow_const 2) (he.pow_const 2)
    (Eventually.of_forall fun x=>sq_nonneg (a x)) (Eventually.of_forall fun x=>sq_nonneg (e x))
    hM hE hA hRes
  have hS : (∫⁻x,ENNReal.ofReal (a x*|e x|)∂μ)≤ENNReal.ofReal (Real.sqrt M*Real.sqrt E):=by
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (ha₀ _)] using hCS
  have hMeas:Measurable (fun x=>ENNReal.ofReal (a x*|e x|)):=
    (ha.mul (continuous_abs.measurable.comp he)).ennreal_ofReal
  calc
    _ ≤ ∫⁻x,ENNReal.ofReal C*ENNReal.ofReal (a x*|e x|)∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [hFB] with x hx
      have hR:=hLip x.1 x.2.1 x.2.2 hx
      rw [←ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (hR.trans_eq (by change C*a x*|e x|=C*(a x*|e x|);ring))
    _ ≤ ENNReal.ofReal (C*(Real.sqrt M*Real.sqrt E)):=by
      rw [lintegral_const_mul _ hMeas,ENNReal.ofReal_mul hC]
      exact mul_le_mul_of_nonneg_left hS bot_le

end RecoveryRetainedSelection

end YauGap.Recovery
