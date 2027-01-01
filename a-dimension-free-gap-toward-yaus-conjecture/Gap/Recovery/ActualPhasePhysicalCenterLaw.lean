module
public import Gap.Recovery.ActualPhaseProjectedCenterTest

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2500000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

abbrev PhaseSphere (n : ℕ) := {x : Amb n // ‖x‖=Real.sqrt n}

/-- Fix one measurable finite normal sampling for all original points,
so the center laws at all times are made from those same draws. -/
structure PhaseNormalSampling (A : Amb n→End n) where
  prob : PhaseSphere n→Fin (n+2)→ℝ
  normal : PhaseSphere n→Fin (n+2)→Amb n
  meas : ∀ i,Measurable (prob · i) ∧ Measurable (normal · i)
  rep : ∀ a,(∀ i,0≤prob a i) ∧ (∑ i,prob a i)=1 ∧
    (∀ i,‖normal a i‖=1 ∧ ⟪a.val,normal a i⟫_ℝ=0) ∧
    (∑ i,prob a i • rankOne ℝ (normal a i) (normal a i))=complement A a.val

theorem exists_phase_normal_sampling (hn : 0<n) (h : SmoothPair ρ A) :
    Nonempty (PhaseNormalSampling A) := by
  obtain ⟨p,ν,hm,hr⟩ := smoothPair_normal_sampling hn h
  exact ⟨⟨p,ν,hm,hr⟩⟩

def phaseCenterSamplePoint (x : PhaseSphere n) (g : RoundRotationGroup n) : PhaseSphere n :=
  ⟨(g : End n) x.val,by rw [Unitary.norm_map];exact x.property⟩

def phaseCenterSampleNormal (N : PhaseNormalSampling A) (x : PhaseSphere n)
    (z : RoundRotationGroup n×Fin (n+2)) : Amb n :=
  ((z.1⁻¹ : RoundRotationGroup n) : End n) (N.normal (phaseCenterSamplePoint x z.1) z.2)

def phaseCenterSampleWeight (N : PhaseNormalSampling A) (w : Amb n→ℝ)
    (x : PhaseSphere n) (z : RoundRotationGroup n×Fin (n+2)) : ℝ :=
  w (phaseCenterSamplePoint x z.1).val*N.prob (phaseCenterSamplePoint x z.1) z.2

def phaseCenterSampleProjector (N : PhaseNormalSampling A) (x : PhaseSphere n)
    (z : RoundRotationGroup n×Fin (n+2)) : TensorCoordinates n :=
  Geometry.tensorCoordinates (rankOne ℝ (phaseCenterSampleNormal N x z) (phaseCenterSampleNormal N x z))

def phaseOriginalCenterLaw (hn : 0<n) (t : ℝ) (N : PhaseNormalSampling A) (w : Amb n→ℝ) (x : PhaseSphere n) :
    Measure (RoundRotationGroup n×Fin (n+2)) :=
  (((roundRotationHeatLaw n hn).law t).prod Measure.count).withDensity
    (fun z=>ENNReal.ofReal (phaseCenterSampleWeight N w x z))

/-- Refined actual transported law keeps the explicit physical sample
measure and its actual projector; no arbitrary replacement law. -/
structure PhasePhysicalCenterLaw (hn : 0<n) (t : ℝ) (N : PhaseNormalSampling A)
    (w : Amb n→ℝ) (x : PhaseSphere n) where
  center : CenterProjectionLaw hn t w A x.val
  law_eq : center.law=phaseOriginalCenterLaw hn t N w x
  projector_eq : center.tensor=phaseCenterSampleProjector N x

set_option maxHeartbeats 3000000 in
theorem exists_phase_physical_center_law (hn : 0<n) (h : SmoothPair ρ A)
    {t : ℝ} (ht : 0<t) (N₀ : PhaseNormalSampling A)
    {w : Amb n→ℝ} (hw : Measurable w) {M : ℝ} (hM : 0≤M)
    (hW : ∀ x,‖x‖=Real.sqrt n→0≤w x ∧ w x≤M)
    (x₀ : PhaseSphere n) : Nonempty (PhasePhysicalCenterLaw hn t N₀ w x₀) := by
  let p := N₀.prob
  let ν := N₀.normal
  have hMeas := N₀.meas
  have hLaw := N₀.rep
  let x := x₀.val
  have hx : ‖x‖=Real.sqrt n := x₀.property
  let K := RoundRotationGroup n
  let I := Fin (n+2)
  let μ := (roundRotationHeatLaw n hn).law t
  let _ : IsProbabilityMeasure μ := (roundRotationHeatLaw n hn).probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let _ : SFinite μ := inferInstance
  let N : Measure I := Measure.count
  let _ : IsFiniteMeasure N := inferInstanceAs (IsFiniteMeasure (Measure.count (α := I)))
  let _ : SigmaFinite N := IsFiniteMeasure.toSigmaFinite N
  let _ : SFinite N := inferInstance
  let Z := {y : Amb n // ‖y‖ = Real.sqrt n}
  let y (g : K) : Z := ⟨(g : End n) x, by rwa [Unitary.norm_map]⟩
  have hy : Measurable y :=
    ((continuous_subtypeVal.clm_apply continuous_const : Continuous (fun g : K => (g : End n) x))).measurable.subtype_mk
  let v (z : K × I) : Amb n := ((z.1⁻¹ : K) : End n) (ν (y z.1) z.2)
  let J (z : K × I) : TensorCoordinates n := Geometry.tensorCoordinates (rankOne ℝ (v z) (v z))
  let f (z : K × I) : ℝ := w (y z.1).val * p (y z.1) z.2
  let ξ := (μ.prod N).withDensity (fun z => ENNReal.ofReal (f z))
  have hf : Measurable f := measurable_from_prod_countable_left fun i =>
    (hw.comp (measurable_subtypeVal.comp hy)).mul ((hMeas i).1.comp hy)
  have hApp : Continuous (fun z : End n × Amb n => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hInv : Measurable (fun g : K => ((g⁻¹ : K) : End n)) :=
    measurable_subtypeVal.comp (continuous_round_rotation_inv (n := n)).measurable
  have hv : Measurable v := measurable_from_prod_countable_left fun i =>
    hApp.measurable.comp (hInv.prodMk ((hMeas i).2.comp hy))
  have hTc : Continuous (Geometry.tensorCoordinates : End n → TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hInner : Continuous (fun z : Amb n => innerSL ℝ z) :=
    (innerSL ℝ : Amb n →L[ℝ] Amb n →L[ℝ] ℝ).continuous
  have hRank : Continuous (fun z : Amb n => (innerSL ℝ z).smulRight z) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Amb n) (Amb n)).continuous.comp hInner).clm_apply continuous_id
  have hJ : Measurable J := by
    have h' : Measurable (fun z : K × I =>
        Geometry.tensorCoordinates ((innerSL ℝ (v z)).smulRight (v z))) :=
      (hTc.comp hRank).measurable.comp hv
    exact h'
  have hUnit (z : K × I) : ‖J z‖ = 1 := by
    have hν := ((hLaw (y z.1)).2.2.1 z.2).1
    have hv₁ : ‖v z‖ = 1 := by unfold v; rw [Unitary.norm_map,hν]
    have hSq := rank_one_hs_sq (v z) (v z)
    change ‖J z‖^2 = ‖v z‖^2*‖v z‖^2 at hSq
    rw [hv₁,one_pow,one_mul] at hSq
    nlinarith only [hSq,norm_nonneg (J z)]
  have hf₀ (z : K × I) : 0 ≤ f z :=
    mul_nonneg (hW _ (y z.1).property).1 ((hLaw (y z.1)).1 z.2)
  have hfB (z : K × I) : f z ≤ M := by
    have h₁ := Finset.single_le_sum (f := fun i => p (y z.1) i)
      (fun i _ => (hLaw (y z.1)).1 i) (Finset.mem_univ z.2)
    rw [(hLaw (y z.1)).2.1] at h₁
    exact (mul_le_mul (hW _ (y z.1).property).2 h₁ ((hLaw (y z.1)).1 z.2) hM).trans_eq (mul_one _)
  have hFin : IsFiniteMeasure ξ := finite_sample_density_isFiniteMeasure μ hfB
  let _ : IsFiniteMeasure ξ := hFin
  have hfI : Integrable f (μ.prod N) := Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hf₀ z)]; exact hfB z)
  have hMass : ξ.real univ = centerNormalMass hn t w x := by
    have hf₁ : Integrable (fun z => f z • (1 : ℝ)) (μ.prod N) := by simpa using hfI
    have he := finite_sample_density_integral μ hf hf₀ hf₁
    change (∫ z, (1 : ℝ) ∂ξ) = ∫ g, ∑ i, f (g,i) • (1 : ℝ) ∂μ at he
    rw [integral_const,smul_eq_mul,mul_one] at he
    rw [he]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro g
    simp only [smul_eq_mul,mul_one]
    change (∑ i, w (y g).val*p (y g) i) = w ((g : End n) x)
    rw [← Finset.mul_sum,(hLaw (y g)).2.1,mul_one]
  have hJfI : Integrable (fun z => f z • J z) (μ.prod N) :=
    Integrable.of_bound (hf.smul hJ).aestronglyMeasurable M
      (Eventually.of_forall fun z => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hf₀ z),hUnit z,mul_one]
        exact hfB z)
  have hMoment : (∫ z, J z ∂ξ) = centerNormalMoment hn t w (complement A) x := by
    have he := finite_sample_density_integral μ hf hf₀ hJfI
    change (∫ z, J z ∂ξ) = _ at he
    rw [he]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro g
    have hT := rotate_complement_normal_sum g x (p (y g)) (ν (y g)) (hLaw (y g)).2.2.2
    change (∑ i, (w (y g).val * p (y g) i) • J (g,i)) =
      w ((g : End n) x) • Geometry.tensorCoordinates (rotateTensor g (complement A) x)
    rw [hT,map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,smul_smul]
    rfl
  exact ⟨⟨ξ,hFin,J,hJ,Eventually.of_forall hUnit,hMass,hMoment⟩,rfl,rfl⟩


end YauGap.Recovery
