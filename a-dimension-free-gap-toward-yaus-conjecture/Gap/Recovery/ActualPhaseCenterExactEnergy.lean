module
public import Gap.Recovery.ActualPhaseCenterExactHeatReadout
public import Gap.Recovery.BorelNormalHeat

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Comparison Heat Moving Selection InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2500000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

def phaseCenterEnergyDensity (ρ : Amb n→ℝ) (A : Amb n→End n)
    (m G : Amb n→ℝ) (d : Amb n→Amb n) (y : Amb n) : ℝ :=
  ρ y*(m y^2/G y)*⟪A y (d y),d y⟫_ℝ

theorem phaseCenterEnergyDensity_measurable (h : SmoothPair ρ A)
    {m G : Amb n→ℝ} (hm : Measurable m) (hG : Measurable G)
    {d : Amb n→Amb n} (hd : Measurable d) :
    Measurable (phaseCenterEnergyDensity ρ A m G d) := by
  have hP : Measurable (fun x=>(A x (d x),d x)) :=
    ((continuous_fst.clm_apply continuous_snd :
      Continuous (fun q : End n×Amb n=>q.1 q.2)).measurable.comp
      (h.2.1.continuous.measurable.prodMk hd)).prodMk hd
  have hInner : Continuous (fun z : Amb n×Amb n=>⟪z.1,z.2⟫_ℝ) := continuous_fst.inner continuous_snd
  exact (h.1.continuous.measurable.mul ((hm.pow_const 2).div hG)).mul (hInner.measurable.comp hP)

theorem phase_center_sample_energy_sum (N : PhaseNormalSampling A) (x : PhaseSphere n)
    (m G : Amb n→ℝ) {d : Amb n→Amb n} (hd : ∀ y,‖y‖=Real.sqrt n→⟪d y,y⟫_ℝ=0)
    (g : RoundRotationGroup n) :
    (∑ i,phaseCenterSampleWeight N (ρ*G) x (g,i) * ‖phaseCenterProjectedDerivative N x m G d (g,i)‖^2)=
      phaseCenterEnergyDensity ρ A m G d (phaseCenterSamplePoint x g).val := by
  let y := phaseCenterSamplePoint x g
  have he (i : Fin (n+2)) :
      phaseCenterSampleWeight N (ρ*G) x (g,i)*‖phaseCenterProjectedDerivative N x m G d (g,i)‖^2=
        (ρ y.val*(m y.val^2/G y.val))*(N.prob y i*‖lineComplement (N.normal y i) (d y.val)‖^2) := by
    change (ρ y.val*G y.val*N.prob y i)*
      ‖(m y.val/G y.val) • lineComplement
        (((g⁻¹ : RoundRotationGroup n):End n) (N.normal y i))
        (((g⁻¹ : RoundRotationGroup n):End n) (d y.val))‖^2=_
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← phase_lineComplement_rotation,Unitary.norm_map]
    by_cases hz : G y.val=0
    · simp [hz]
    · field_simp [hz]
  simp_rw [he,← Finset.mul_sum]
  rw [sampled_normal_projection_energy (hd _ y.property) (N.prob y) (N.normal y) (N.rep y).2.1
    (fun i=>(N.rep y).2.2.1 i |>.1) (N.rep y).2.2.2]
  rfl

/-- The real transported derivative energy is exactly the scalar heat
of the true projected A-energy weighted by m²/G. -/
theorem actual_phase_center_exact_energy (hn : 0<n) (h : SmoothPair ρ A)
    {t : ℝ} (ht : 0<t) (N : PhaseNormalSampling A) (x : PhaseSphere n)
    {m G : Amb n→ℝ} (hm : Measurable m) (hG : Measurable G) (hw : Charge (ρ*G))
    {d : Amb n→Amb n} (hd : Measurable d) (hdTan : ∀ y,‖y‖=Real.sqrt n→⟪d y,y⟫_ℝ=0)
    {M B : ℝ} (hM : 0≤M) (hB : 0≤B)
    (hratio : ∀ y,‖y‖=Real.sqrt n→|m y/G y|≤M) (hDb : ∀ y,‖y‖=Real.sqrt n→‖d y‖≤B)
    (C : PhasePhysicalCenterLaw hn t N (ρ*G) x) :
    (∫ z,‖phaseCenterProjectedDerivative N x m G d z‖^2 ∂C.center.law)=
      heatApply (kernel n) t (phaseCenterEnergyDensity ρ A m G d) x.val := by
  let μ := (roundRotationHeatLaw n hn).law t
  let _ : IsProbabilityMeasure μ := (roundRotationHeatLaw n hn).probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ];exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let _ : SFinite μ := inferInstance
  let X := RoundRotationGroup n×Fin (n+2)
  let ν := μ.prod (Measure.count (α:=Fin (n+2)))
  let f := phaseCenterSampleWeight N (ρ*G) x
  let V := phaseCenterProjectedDerivative N x m G d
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
  have hV : Measurable V := phaseCenterProjectedDerivative_measurable N x hm hG hd
  have hVb (z : X) : ‖V z‖≤M*B := phaseCenterProjectedDerivative_bound N x hM hratio hDb z
  have hInt : Integrable (fun z=>f z • ‖V z‖^2) ν := Integrable.of_bound
    (hf.smul (hV.norm.pow_const 2)).aestronglyMeasurable (U*(M*B)^2) (ae_of_all _ fun z=>by
      rw [smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hf₀ z) (sq_nonneg _))]
      exact mul_le_mul (hFb z) (pow_le_pow_left₀ (norm_nonneg _) (hVb z) 2)
        (sq_nonneg _) ((hf₀ z).trans (hFb z)))
  rw [C.law_eq]
  change (∫ z,‖V z‖^2 ∂ν.withDensity (fun z=>ENNReal.ofReal (f z)))=_
  rw [finite_sample_density_integral μ hf hf₀ hInt,
    ← scalarRotationHeat_eq_heatApply_borel hn ht (phaseCenterEnergyDensity_measurable h hm hG hd) x.property]
  unfold scalarRotationHeat
  apply integral_congr_ae
  exact ae_of_all _ fun g=>phase_center_sample_energy_sum N x m G hdTan g

end YauGap.Recovery
