module
public import Gap.Recovery.ActualPhaseCenterProjectedReadout
public import Gap.Core.Comparison.CommonLaw

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Comparison InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 3000000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

theorem phase_center_ratio_cancel {a b m G : ℝ} (h : G=0→m=0) :
    a*G*b*(m/G)=a*m*b := by
  by_cases hz : G=0
  · rw [hz,h hz]
    simp
  · field_simp [hz]

theorem phase_center_sample_tensor_eq (N : PhaseNormalSampling A) (x : PhaseSphere n)
    {m G : Amb n→ℝ} (hSupp : ∀ y,‖y‖=Real.sqrt n→G y=0→m y=0)
    (d : Amb n→Amb n) (z : RoundRotationGroup n×Fin (n+2)) :
    phaseCenterSampleWeight N (ρ*G) x z • phaseTensorProduct
          (phaseCenterProjectedDerivative N x m G d z) (phaseCenterSampleProjector N x z)=
      (ρ (phaseCenterSamplePoint x z.1).val*m (phaseCenterSamplePoint x z.1).val*
        N.prob (phaseCenterSamplePoint x z.1) z.2) •
        phaseTensorProduct (lineComplement (phaseCenterSampleNormal N x z)
          (((z.1⁻¹ : RoundRotationGroup n):End n) (d (phaseCenterSamplePoint x z.1).val)))
          (phaseCenterSampleProjector N x z) := by
  let y := phaseCenterSamplePoint x z.1
  let J := phaseCenterSampleProjector N x z
  let v := lineComplement (phaseCenterSampleNormal N x z)
    (((z.1⁻¹ : RoundRotationGroup n):End n) (d y.val))
  change (ρ y.val*G y.val*N.prob y z.2) • phaseTensorProduct
    ((m y.val/G y.val) • v) J=_
  change _ = (ρ y.val*m y.val*N.prob y z.2) • phaseTensorProduct v J
  change _ • phaseTensorInFirst J ((m y.val/G y.val) • v)=_
  rw [map_smul,smul_smul,phase_center_ratio_cancel (hSupp _ y.property)]
  rfl

theorem phase_center_sample_vector_sum (N : PhaseNormalSampling A) (x : PhaseSphere n)
    {m G : Amb n→ℝ} (hSupp : ∀ y,‖y‖=Real.sqrt n→G y=0→m y=0)
    {d : Amb n→Amb n} (hd : ∀ y,‖y‖=Real.sqrt n→⟪d y,y⟫_ℝ=0)
    (g : RoundRotationGroup n) :
    (∑ i,phaseCenterSampleWeight N (ρ*G) x (g,i) •
      phaseCenterProjectedDerivative N x m G d (g,i)) =
        rotateVector g (fun y=>(ρ y*m y) • A y (d y)) x.val := by
  let y := phaseCenterSamplePoint x g
  have hOne (i : Fin (n+2)) :
      phaseCenterSampleWeight N (ρ*G) x (g,i) • phaseCenterProjectedDerivative N x m G d (g,i)=
      ((g⁻¹ : RoundRotationGroup n):End n)
       ((ρ y.val*m y.val) • (N.prob y i • lineComplement (N.normal y i) (d y.val))) := by
    change (ρ y.val*G y.val*N.prob y i) • ((m y.val/G y.val) •
      lineComplement (((g⁻¹ : RoundRotationGroup n):End n) (N.normal y i))
      (((g⁻¹ : RoundRotationGroup n):End n) (d y.val)))=_
    rw [smul_smul,phase_center_ratio_cancel (hSupp _ y.property),← phase_lineComplement_rotation,
      map_smul,map_smul,smul_smul,mul_assoc]
  simp_rw [hOne,← map_sum,← Finset.smul_sum]
  rw [sampled_normal_projection_mean (hd _ y.property) (N.prob y) (N.normal y)
    (N.rep y).2.1 (N.rep y).2.2.2]
  rfl

/-- Literal physical center heat readout for the projected full tensor
and its first vector moment. The same explicit law is used for both,
so replacing the last two slots really leaves the unprojected A df
current. -/
theorem actual_phase_center_exact_heat_readout (hn : 0<n) {t : ℝ} (ht : 0<t)
    (N : PhaseNormalSampling A) (x : PhaseSphere n)
    {m G : Amb n→ℝ} (hm : Measurable m) (hG : Measurable G)
    (hw : Charge (ρ*G))
    (hSupp : ∀ y,‖y‖=Real.sqrt n→G y=0→m y=0)
    {d : Amb n→Amb n} (hd : Measurable d) (hdTan : ∀ y,‖y‖=Real.sqrt n→⟪d y,y⟫_ℝ=0)
    {M B : ℝ} (hM : 0≤M) (hB : 0≤B)
    (hratio : ∀ y,‖y‖=Real.sqrt n→|m y/G y|≤M)
    (hDb : ∀ y,‖y‖=Real.sqrt n→‖d y‖≤B)
    (C : PhasePhysicalCenterLaw hn t N (ρ*G) x) :
    let V := phaseCenterProjectedDerivative N x m G d
    (∫ z,phaseTensorProduct (V z) (C.center.tensor z) ∂C.center.law)=
      rankThreeRotationHeat hn t.toNNReal (phaseProjectedCharge ρ N m d) x.val ∧
    (∫ z,V z ∂C.center.law)=
      vectorRotationHeat hn t.toNNReal (fun y=>(ρ y*m y) • A y (d y)) x.val := by
  let μ := (roundRotationHeatLaw n hn).law t
  let _ : IsProbabilityMeasure μ := (roundRotationHeatLaw n hn).probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ];exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let _ : SFinite μ := inferInstance
  let V := phaseCenterProjectedDerivative N x m G d
  let J := phaseCenterSampleProjector N x
  let f := phaseCenterSampleWeight N (ρ*G) x
  let X := RoundRotationGroup n×Fin (n+2)
  let ν := μ.prod (Measure.count (α:=Fin (n+2)))
  have hV : Measurable V := phaseCenterProjectedDerivative_measurable N x hm hG hd
  have hJ : Measurable J := phaseCenterSampleProjector_measurable N x
  have hf : Measurable f := phaseCenterSampleWeight_measurable N hw.meas x
  have hf₀ (z : X) : 0≤f z := mul_nonneg (hw.pos _ (phaseCenterSamplePoint x z.1).property)
    ((N.rep (phaseCenterSamplePoint x z.1)).1 z.2)
  obtain ⟨U,hU⟩ := hw.bdd
  have hFb (z : X) : f z≤U := by
    let y := phaseCenterSamplePoint x z.1
    have hp := Finset.single_le_sum (f:=N.prob y) (fun i _=>(N.rep y).1 i) (Finset.mem_univ z.2)
    rw [(N.rep y).2.1] at hp
    exact (mul_le_mul ((le_abs_self _).trans (hU _ y.property)) hp ((N.rep y).1 z.2)
      ((abs_nonneg _).trans (hU _ y.property))).trans_eq (mul_one _)
  have hVb (z : X) : ‖V z‖≤M*B := phaseCenterProjectedDerivative_bound N x hM hratio hDb z
  have hTb (z : X) : ‖phaseTensorProduct (V z) (J z)‖≤M*B := by
    rw [phaseTensorProduct_norm]
    change ‖V z‖*‖phaseCenterSampleProjector N x z‖≤_
    rw [phaseCenterSampleProjector_unit,mul_one]
    exact hVb z
  have hT : Measurable (fun z=>phaseTensorProduct (V z) (J z)) :=
    phaseTensorProduct_continuous.measurable.comp (hV.prodMk hJ)
  have hInt₁ : Integrable (fun z=>f z • V z) ν := Integrable.of_bound
    (hf.smul hV).aestronglyMeasurable (U*(M*B)) (ae_of_all _ fun z=>by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hf₀ z)]
      exact mul_le_mul (hFb z) (hVb z) (norm_nonneg _) ((hf₀ z).trans (hFb z)))
  have hInt₂ : Integrable (fun z=>f z • phaseTensorProduct (V z) (J z)) ν := Integrable.of_bound
    (hf.smul hT).aestronglyMeasurable (U*(M*B)) (ae_of_all _ fun z=>by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hf₀ z)]
      exact mul_le_mul (hFb z) (hTb z) (norm_nonneg _) ((hf₀ z).trans (hFb z)))
  dsimp only
  rw [C.projector_eq,C.law_eq]
  change (∫ z,phaseTensorProduct (V z) (J z) ∂ν.withDensity (fun z=>ENNReal.ofReal (f z)))=_ ∧
    (∫ z,V z ∂ν.withDensity (fun z=>ENNReal.ofReal (f z)))=_
  constructor
  · rw [finite_sample_density_integral μ hf hf₀ hInt₂]
    unfold rankThreeRotationHeat
    apply integral_congr_ae
    exact ae_of_all _ fun g=>by
      change (∑ i,f (g,i) • phaseTensorProduct (V (g,i)) (J (g,i)))=
        rotateRankThree g (phaseProjectedCharge ρ N m d) x.val
      rw [phase_projected_charge_rotation]
      apply Finset.sum_congr rfl
      intro i hi
      exact phase_center_sample_tensor_eq N x hSupp d (g,i)
  · rw [finite_sample_density_integral μ hf hf₀ hInt₁]
    unfold vectorRotationHeat
    apply integral_congr_ae
    exact ae_of_all _ fun g=>phase_center_sample_vector_sum N x hSupp hdTan g

end YauGap.Recovery
