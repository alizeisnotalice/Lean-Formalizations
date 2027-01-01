module
public import Gap.Recovery.ActualPhaseDefectScalar
public import Gap.Recovery.ActualDyadicScalarCosts
public import Gap.Recovery.ActualRecoveryIntrinsicGraphCosts
public import Gap.Endpoint.DefectTest

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

def phaseDefectEnergyDensity {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) (χ : ℝ→ℝ)
    (z : PhaseProduct (I k).dim) : ℝ :=
  ⟪(I k).A z.1 (gradS (r.a k) z.1),gradS (r.a k) z.1⟫_ℝ*
    (χ (phaseProductValue S z)*phaseExceptionalValue ε D z)

def phaseDefectEnergyLaw {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) (D : ℕ→Set (ℝ×Amb (I k).dim)) (χ : ℝ→ℝ) :
    Measure (PhaseProduct (I k).dim) :=
  ((weighted (I k).ρ).prod (dyadicLogTime P.indices T)).withDensity
    (fun z=>ENNReal.ofReal (phaseDefectEnergyDensity S ε D χ z))

theorem phaseDefectEnergyDensity_measurable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    (ε : ℝ) {D : ℕ→Set (ℝ×Amb (I k).dim)} (hD : ∀ i,MeasurableSet (D i))
    {χ : ℝ→ℝ} (hχ : Continuous χ) : Measurable (phaseDefectEnergyDensity S ε D χ) := by
  have hG := (contDiff_gradS (r.smooth k).2.1).continuous
  have hA : Continuous (fun x=>⟪(I k).A x (gradS (r.a k) x),gradS (r.a k) x⟫_ℝ) :=
    ((I k).pair.2.1.continuous.clm_apply hG).inner hG
  exact (hA.measurable.comp measurable_fst).mul ((hχ.measurable.comp
    (phaseProductValue_measurable S)).mul (phaseExceptionalValue_measurable hD))

theorem phaseDefectEnergyDensity_nonneg {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    {ε : ℝ} (hε : 0<ε) {D : ℕ→Set (ℝ×Amb (I k).dim)} (hD : ∀ i,MeasurableSet (D i))
    {χ : ℝ→ℝ} (hχ : ∀ x,0≤χ x) :
    ∀ᵐ z ∂(weighted (I k).ρ).prod (dyadicLogTime P.indices T),0≤phaseDefectEnergyDensity S ε D χ z := by
  let _ : IsProbabilityMeasure (weighted (I k).ρ) := (I k).pair.2.2.1.1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (I k).pair.2.2.1.2.2.2.1,
    Measure.quasiMeasurePreserving_fst.ae (I k).pair.2.2.1.2.1] with z hz hSphere
  have hpB := exceptionalHeat_bound (zero_lt_two.trans_le (I k).dim_ge) hε (hD z.2.1) z.2.2 hSphere
  exact mul_nonneg (hz.2.2.1 _) (mul_nonneg (hχ _) hpB.1)

/-- The exact original amplitude-energy mass is finite uniformly under
the common selected overlap. In the density the factor Mᵢ² cancels
the derivative normalization |d(a/Mᵢ)|²_A. -/
theorem phaseDefectEnergyLaw_budget {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    {ε a : ℝ} (hε : 0<ε) (ha : 0<a) {D : ℕ→Set (ℝ×Amb (I k).dim)}
    (hD : ∀ i,MeasurableSet (D i)) {χ : ℝ→ℝ} (hχ : Continuous χ)
    (hχB : ∀ x,χ x∈Icc 0 1) (hχ₀ : ∀ x≤a,χ x=0)
    (hNorm : (graphClipNorm (p k) (I k).pair (r.s k)
      (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4) :
    let ν := dyadicLogTime P.indices T
    let τ := weighted (I k).ρ
    Integrable (phaseDefectEnergyDensity S ε D χ) (τ.prod ν) ∧
    phaseDefectEnergyLaw S ε D χ univ≤ENNReal.ofReal (4*(phaseExteriorOverlapBound/a)) := by
  intro ν τ
  let _ : IsProbabilityMeasure τ := (I k).pair.2.2.1.1
  let H := phaseExteriorOverlapBound/a
  let S₀ : Set (PhaseProduct (I k).dim) := {z|a<phaseProductValue S z}
  have hH : 0≤H := by unfold H phaseExteriorOverlapBound; positivity
  have hAC : τ≪round (I k).dim := withDensity_absolutelyContinuous _ _
  have hOver := hAC.ae_le (phaseProduct_threshold_overlap S ha)
  have hS₀ : MeasurableSet S₀ := measurableSet_lt measurable_const (phaseProductValue_measurable S)
  let g x := ⟪(I k).A x (gradS (r.a k) x),gradS (r.a k) x⟫_ℝ
  let v z := χ (phaseProductValue S z)*phaseExceptionalValue ε D z
  have hgc : Continuous g := ((I k).pair.2.1.continuous.clm_apply
    (contDiff_gradS (r.smooth k).2.1).continuous).inner (contDiff_gradS (r.smooth k).2.1).continuous
  have hg₀ : ∀ᵐ x ∂τ,0≤g x := (I k).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _
  have hvm : Measurable v := (hχ.measurable.comp (phaseProductValue_measurable S)).mul (phaseExceptionalValue_measurable hD)
  have hv : ∀ᵐ z ∂τ.prod ν,0≤v z ∧ v z≤1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (I k).pair.2.2.1.2.1] with z hz
    have hpB := exceptionalHeat_bound (zero_lt_two.trans_le (I k).dim_ge) hε (hD z.2.1) z.2.2 hz
    exact ⟨mul_nonneg (hχB _).1 hpB.1,
      (mul_le_of_le_one_right (hχB _).1 hpB.2).trans (hχB _).2⟩
  have hvS : ∀ᵐ z ∂τ.prod ν,z∉S₀→v z=0 := by
    apply ae_of_all
    intro z hz
    unfold v
    rw [hχ₀ _ (le_of_not_gt hz),zero_mul]
  obtain ⟨hi,hBound⟩ := overlap_stationary_density_cost τ ν S₀ hS₀ hH hOver g hgc.measurable
    ((I k).pair.2.2.1.integrable hgc) hg₀ v hvm zero_le_one hv hvS
  change Integrable (phaseDefectEnergyDensity S ε D χ) (τ.prod ν) at hi
  refine ⟨hi,?_⟩
  have hE : energy τ (I k).A (r.a k)≤4 := by
    have h := hNorm
    let b := smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩
    change (graphClipNorm (p k) (I k).pair (r.s k) b)^2≤4 at h
    rw [graphClipNorm_square (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair (r.scale_pos k).le] at h
    have he : physicalGraphEnergy (p k) (I k).pair b=energy τ (I k).A (r.a k) :=
      smooth_graph_energy (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair ⟨r.a k,(r.smooth k).2.1⟩
    rw [he] at h
    linarith only [h,sq_nonneg ‖weightedH2Value (p k) b‖,mul_nonneg (r.scale_pos k).le (sq_nonneg ‖roundH2Gradient b‖)]
  unfold phaseDefectEnergyLaw
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,← ofReal_integral_eq_lintegral_ofReal hi
    (phaseDefectEnergyDensity_nonneg S hε hD (fun x=>(hχB x).1))]
  apply ENNReal.ofReal_le_ofReal
  have hEg : (∫ x,g x ∂τ)=energy τ (I k).A (r.a k) := intrinsic_grad (I k).pair (r.a k) (r.a k)
  rw [one_mul,hEg] at hBound
  exact hBound.trans ((mul_le_mul_of_nonneg_left hE hH).trans_eq (mul_comm H 4))

/-- Direct conversion of the true derivative test to integration
against the original finite phase-energy measure. -/
theorem phaseDefectEnergyLaw_integral {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    {ε : ℝ} (hε : 0<ε) {D : ℕ→Set (ℝ×Amb (I k).dim)} (hD : ∀ i,MeasurableSet (D i))
    {χ Φ : ℝ→ℝ} (hχ : Continuous χ) (hχ₀ : ∀ x,0≤χ x) :
    (∫ z,deriv Φ (phaseResponseArgument (r:=r) (k:=k) z) ∂phaseDefectEnergyLaw S ε D χ)=
      ∫ z,deriv Φ (phaseResponseArgument (r:=r) (k:=k) z)*phaseDefectEnergyDensity S ε D χ z
        ∂(weighted (I k).ρ).prod (dyadicLogTime P.indices T) := by
  let τ := weighted (I k).ρ
  let _ : IsProbabilityMeasure τ := (I k).pair.2.2.1.1
  unfold phaseDefectEnergyLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (phaseDefectEnergyDensity_measurable S ε hD hχ).ennreal_ofReal
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [phaseDefectEnergyDensity_nonneg S hε hD hχ₀] with z hz
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul,mul_comm]

end YauGap.Recovery
