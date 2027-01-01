module
public import Gap.Recovery.ActualPhaseP31M22Normalize
public import Gap.Recovery.ActualPhaseP31FullCostSelection
public import Gap.Recovery.ActualPhaseCenterWeightSupport
public import Gap.Recovery.Section10.ActualCommonM21AccumulatedRetained
public import Gap.Recovery.Section10.ActualCommonM21ScaleAlgebra

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

theorem P31_real_sum_ofReal {κ:Type*}(A:Finset κ)(m F:κ→ℝ)
    (hm:∀i∈A,0≤m i)(hF:∀i∈A,0≤F i):
    (∑i∈A,ENNReal.ofReal (m i)*ENNReal.ofReal (F i))=ENNReal.ofReal (∑i∈A,m i*F i):=by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i hi=>mul_nonneg (hm i hi) (hF i hi))]
  exact Finset.sum_congr rfl fun i hi=>(ENNReal.ofReal_mul (hm i hi)).symm

theorem P31_base_component_nonneg {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}
    {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s:ℝ}{ι:Type*}
    (Q:CommonPhysicalSources hn p pair s ι):
    0≤∑z∈Q.indices,Q.c z*∫x,componentFisherBase (Q.component z) x∂weighted ρ:=by
  apply Finset.sum_nonneg
  intro z hz
  apply mul_nonneg (Q.positive z hz).le
  apply integral_nonneg_of_ae
  filter_upwards [obstacleRelativeEnergy_nonneg p pair (Q.component z).u (Q.component z).b] with x hx
  exact add_nonneg (obstacleWeight_nonneg _ _ _) hx

structure P31SelectedCosts
    (Bwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256:ℝ) 64 T)
    (Pgrad Pang:ℝ) where
  W₀:ℕ→Amb (I k).dim→ℝ
  hW₀:∀i,Charge (W₀ i)
  hW:∀i,W₀ i=ᵐ[weighted (I k).ρ](P.Q i).weight
  hLaw:∀i,raw ((I k).ρ*W₀ i)=(P.Q i).law
  J₀:∀i(hi:i∈P.indices),ActualP31CommonJet (Bwide i hi) phaseP31CommonProfile
  hUpper:∀i∈P.indices,∀ᵐx∂round (I k).dim,(P.Q i).weight x≤2
  base:(∑i∈P.indices.attach,P.list.weight i.val*ENNReal.ofReal
    (∑z∈(P.Q i.val).indices,(P.Q i.val).c z*∫x,componentFisherBase ((P.Q i.val).component z) x∂weighted (I k).ρ))≤72
  defect:(∑i∈P.indices.attach,P.list.weight i.val*ENNReal.ofReal
    (∑z∈(P.Q i.val).indices,(P.Q i.val).c z*((P.Q i.val).component z).M^2*
      ∫x,chargeDefectDensity (I k).ρ (weightedH2Value (p k) ((P.Q i.val).component z).q) (I k).A x∂round (I k).dim))≤ENNReal.ofReal (r.s k*72)
  gradient:(∑i∈P.indices.attach,P.list.weight i.val*commonScaleGradientBudget (Bwide i.val i.property))≤ENNReal.ofReal Pgrad
  angle:∀η∈Ioc (0:ℝ) 1,
    (∑i∈P.indices,P.list.weight i*mixedTime T η (RoundNormal.angularI (I k).dim (zero_lt_two.trans_le (I k).dim_ge) (I k).ρ (I k).A)
      (W₀ i) (W₀ i) (commonScaleFactor (P.Q i) (phaseP31CommonProfile^2)))≤ENNReal.ofReal (Pang*r.s k)∧
    (∑i∈P.indices,P.list.weight i*mixedTime T η (RoundNormal.angularIHat (I k).dim (zero_lt_two.trans_le (I k).dim_ge) (I k).ρ (I k).A)
      (W₀ i) (W₀ i) (commonScaleFactor (P.Q i) (phaseP31CommonProfile^2)))≤ENNReal.ofReal (Pang*r.s k)

set_option maxHeartbeats 2800000 in
theorem exists_P31_selected_costs
    (Bwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256:ℝ) 64 T)
    (hUpper:∀i∈P.indices,∀ᵐx∂round (I k).dim,(P.Q i).weight x≤2)
    {Pgrad Pang:ℝ}
    (hBase:(∑i∈P.indices,(amplitudeLevel i)^2*(∑z∈(P.Q i).indices,(P.Q i).c z*
      ∫x,componentFisherBase ((P.Q i).component z) x∂weighted (I k).ρ))≤72)
    (hDef:(∑i∈P.indices,(amplitudeLevel i)^2*(∑z∈(P.Q i).indices,(P.Q i).c z*((P.Q i).component z).M^2*
      ∫x,chargeDefectDensity (I k).ρ (weightedH2Value (p k) ((P.Q i).component z).q) (I k).A x∂round (I k).dim))≤r.s k*72)
    (hGrad:(∑i∈P.indices,ENNReal.ofReal (amplitudeLevel i)^2*
      (∫⁻t,∫⁻x in centralBand (1/256:ℝ) 64 (r.s k) (P.Q i).scale t,
        ENNReal.ofReal (commonNormalizedScaleStressEnergy (P.Q i) t x)∂(P.Q i).law∂logTime T))≤ENNReal.ofReal Pgrad)
    (hAngle:∀η∈Ioc (0:ℝ) 1,∀W:{i//i∈P.indices}→Amb (I k).dim→ℝ,
      (∀i,Charge (W i)∧W i=ᵐ[weighted (I k).ρ](P.Q i.val).weight∧raw ((I k).ρ*W i)=(P.Q i.val).law)→
      (∑i∈P.indices.attach,ENNReal.ofReal (amplitudeLevel i.val)^2*
        mixedTime T η (RoundNormal.angularI (I k).dim (zero_lt_two.trans_le (I k).dim_ge) (I k).ρ (I k).A)
          (W i) (W i) (commonScaleFactor (P.Q i.val) (phaseP31CommonProfile^2)))≤ENNReal.ofReal (Pang*r.s k)∧
      (∑i∈P.indices.attach,ENNReal.ofReal (amplitudeLevel i.val)^2*
        mixedTime T η (RoundNormal.angularIHat (I k).dim (zero_lt_two.trans_le (I k).dim_ge) (I k).ρ (I k).A)
          (W i) (W i) (commonScaleFactor (P.Q i.val) (phaseP31CommonProfile^2)))≤ENNReal.ofReal (Pang*r.s k)):
    Nonempty (P31SelectedCosts P Bwide Pgrad Pang):=by
  obtain ⟨W,hW₀,hW,hLaw⟩:=actual_phase_center_common_weights P
  have hP:=phaseP31CommonProfile_requirements
  let JJ (i:ℕ)(hi:i∈P.indices):=Classical.choice (exists_actual_P31_common_jet (Bwide i hi) hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 (hUpper i hi))
  have hm(i:ℕ):P.list.weight i=ENNReal.ofReal (amplitudeLevel i)^2:=rfl
  have hn:0<(I k).dim:=zero_lt_two.trans_le (I k).dim_ge
  refine ⟨⟨W,hW₀,hW,hLaw,JJ,hUpper,?_,?_,?_,?_⟩⟩
  · let F i:=∑z∈(P.Q i).indices,(P.Q i).c z*∫x,componentFisherBase ((P.Q i).component z) x∂weighted (I k).ρ
    simp_rw [hm,←ENNReal.ofReal_pow (amplitudeLevel_pos _).le]
    rw [Finset.sum_attach P.indices (fun i=>ENNReal.ofReal (amplitudeLevel i^2)*ENNReal.ofReal (F i))]
    rw [P31_real_sum_ofReal P.indices (fun i=>amplitudeLevel i^2) F (fun _ _=>sq_nonneg _) (fun i _=>P31_base_component_nonneg (P.Q i))]
    exact (ENNReal.ofReal_le_ofReal hBase).trans_eq (by norm_num)
  · let F i:=∑z∈(P.Q i).indices,(P.Q i).c z*((P.Q i).component z).M^2*
      ∫x,chargeDefectDensity (I k).ρ (weightedH2Value (p k) ((P.Q i).component z).q) (I k).A x∂round (I k).dim
    have hN i:0≤F i:=Finset.sum_nonneg fun z hz=>mul_nonneg
      (mul_nonneg ((P.Q i).positive z hz).le (sq_nonneg _))
      (integral_nonneg_of_ae (chargeDefectDensity_nonneg hn (I k).pair _))
    simp_rw [hm,←ENNReal.ofReal_pow (amplitudeLevel_pos _).le]
    rw [Finset.sum_attach P.indices (fun i=>ENNReal.ofReal (amplitudeLevel i^2)*ENNReal.ofReal (F i))]
    rw [P31_real_sum_ofReal P.indices (fun i=>amplitudeLevel i^2) F (fun _ _=>sq_nonneg _) (fun i _=>hN i)]
    exact ENNReal.ofReal_le_ofReal hDef
  · let F i:=ENNReal.ofReal (amplitudeLevel i)^2*
        (∫⁻t,∫⁻x in centralBand (1/256:ℝ) 64 (r.s k) (P.Q i).scale t,
          ENNReal.ofReal (commonNormalizedScaleStressEnergy (P.Q i) t x)∂(P.Q i).law∂logTime T)
    calc
      _=∑i∈P.indices.attach,F i.val:=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hm,common_scale_gradient_budget_law]
      _=∑i∈P.indices,F i:=Finset.sum_attach _ F
      _≤_:=hGrad
  · intro η hη
    have he:=hAngle η hη (fun i=>W i.val) (fun i=>⟨hW₀ i.val,hW i.val,hLaw i.val⟩)
    constructor
    · let F i:=ENNReal.ofReal (amplitudeLevel i)^2*
          mixedTime T η (RoundNormal.angularI (I k).dim hn (I k).ρ (I k).A)
            (W i) (W i) (commonScaleFactor (P.Q i) (phaseP31CommonProfile^2))
      change (∑i∈P.indices,F i)≤_
      rw [←Finset.sum_attach P.indices F]
      exact he.1
    · let F i:=ENNReal.ofReal (amplitudeLevel i)^2*
          mixedTime T η (RoundNormal.angularIHat (I k).dim hn (I k).ρ (I k).A)
            (W i) (W i) (commonScaleFactor (P.Q i) (phaseP31CommonProfile^2))
      change (∑i∈P.indices,F i)≤_
      rw [←Finset.sum_attach P.indices F]
      exact he.2
end YauGap.Recovery
