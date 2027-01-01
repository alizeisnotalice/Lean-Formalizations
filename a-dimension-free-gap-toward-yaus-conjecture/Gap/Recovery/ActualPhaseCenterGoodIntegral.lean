module
public import Gap.Recovery.ActualPhaseCenterIntegratedPair
public import Gap.Recovery.ActualPhaseMeanContraction

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Comparison Heat Moving Selection InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff NNReal Topology
set_option maxHeartbeats 3000000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

/-- Actual integrated good-center error with the exact normalized mean,
including zero mass, after restriction to measurable good centers. -/
theorem actual_phase_center_good_integrated
    (hn : 0<n) (h : SmoothPair ρ A) {l : ℝ} (hl : 0<l)
    (N : PhaseNormalSampling A)
    {m G : Amb n→ℝ} (hm : Measurable m) (hG : Charge G) (hw : Charge (ρ*G))
    (hSupp : ∀ y,‖y‖=Real.sqrt n→G y=0→m y=0)
    {d : Amb n→Amb n} (hd : Measurable d) (hdTan : ∀ y,‖y‖=Real.sqrt n→⟪d y,y⟫_ℝ=0)
    {M B : ℝ} (hM : 0≤M) (hB : 0≤B)
    (hratio : ∀ y,‖y‖=Real.sqrt n→|m y/G y|≤M)
    (hDb : ∀ y,‖y‖=Real.sqrt n→‖d y‖≤B)
    (hF : MemLp (phaseCenterEnergyDensity ρ A m G d) 2 (round n))
    {D : Set (Amb n)} (hD : MeasurableSet D)
    {a : ℝ} (ha : 0≤a)
    (hGood : ∀ x,‖x‖=Real.sqrt n→x∉D→
      centerNormalMass hn l (ρ*G) x-
      ‖centerNormalMoment hn l (ρ*G) (complement A) x‖^2/
        centerNormalMass hn l (ρ*G) x≤a)
    (Y : SmoothRankThreeFields n) :
    |∫ x in Dᶜ,
      (⟪rankThreeRotationHeat hn l.toNNReal (phaseProjectedCharge ρ N m d) x,Y.val x⟫_ℝ-
      ⟪vectorRotationHeat hn l.toNNReal (fun y=>(ρ y*m y) • A y (d y)) x,
        phaseContractTest (phaseActualCenterMean hn l (ρ*G) A x) (Y.val x)⟫_ℝ) ∂round n|^2≤
      a*(∫ x,‖Y.val x‖^2 ∂round n)*(∫ x,phaseCenterEnergyDensity ρ A m G d x ∂round n) := by
  let T := rankThreeRotationHeat hn l.toNNReal (phaseProjectedCharge ρ N m d)
  let U := vectorRotationHeat hn l.toNNReal (fun y=>(ρ y*m y) • A y (d y))
  let J := phaseActualCenterMean hn l (ρ*G) A
  let EE := heatApply (kernel n) l (phaseCenterEnergyDensity ρ A m G d)
  let q := Dᶜ.indicator (fun x=>⟪T x,Y.val x⟫_ℝ-⟪U x,phaseContractTest (J x) (Y.val x)⟫_ℝ)
  have hY := (smoothRankThree Y).continuous
  have hT : Measurable T := phase_rankThree_heat_borel hn _
    (phaseProjectedCharge_measurable h N hm hd)
  have hU : Measurable U := phaseVectorHeat_borel hn _
    ((h.1.continuous.measurable.mul hm).smul ((continuous_fst.clm_apply continuous_snd : Continuous (fun z : End n×Amb n=>z.1 z.2)).measurable.comp (h.2.1.continuous.measurable.prodMk hd)))
  have hJ : Measurable J := phaseActualCenterMean_measurable hn h hl hw.meas
  have hContract : Measurable (fun x=>phaseContractTest (J x) (Y.val x)) :=
    phaseContractTest_continuous.measurable.comp (hJ.prodMk hY.measurable)
  have hq : Measurable q := ((phase_actual_tensor_pair_measurable hT hY.measurable).sub
    (phase_actual_vector_pair_measurable hU hContract)).indicator hD.compl
  have hv := (memLp_roundSupport (round_support n) hY).norm
  have hEE : ContDiff ℝ ∞ EE := round_heatApply_smooth_integrable hn hl (hF.integrable (by norm_num))
  have hEE0 : ∀ᵐ x ∂round n,0≤EE x := (round_support n).mono fun x hx=>
    round_heat_apply_nonnegative_ae hn hl hx (phaseCenterEnergyDensity_nonneg (m:=m) h hG d)
  have hE : Integrable EE (round n) := round_integrable_of_continuous hEE.continuous
  have hp : ∀ᵐ x ∂round n,q x^2≤‖Y.val x‖^2*EE x*a := by
    filter_upwards [round_support n,hEE0] with x hx he
    by_cases hxD : x∈D
    · have hxDc : x∉Dᶜ := by simpa using hxD
      simp only [q,Set.indicator_of_notMem hxDc,zero_pow (by decide : 2≠0)]
      positivity
    · obtain ⟨V,hV⟩ := hw.bdd
      obtain ⟨C⟩ := exists_phase_physical_center_law hn h hl N hw.meas (M:=max 0 V)
        (le_max_left _ _) (fun y hy=>⟨hw.pos y hy,((le_abs_self _).trans (hV y hy)).trans (le_max_right _ _)⟩)
        (⟨x,hx⟩ : PhaseSphere n)
      have hb := actual_phase_center_good_pair hn h hl N (⟨x,hx⟩ : PhaseSphere n) hm hG.meas hw
        hSupp hd hdTan hM hB hratio hDb C (Y.val x) ha (hGood x hx hxD)
      dsimp only at hb
      rw [sq_abs] at hb
      simp only [q,Set.indicator_of_mem (show x∈Dᶜ from hxD)]
      exact hb
  have he := phase_center_integrated_square ha hq.aestronglyMeasurable hv hE hEE0 hp
  unfold q EE at he
  rw [integral_indicator hD.compl,phaseCenterEnergy_heat_mass hn hl hF] at he
  exact he

end YauGap.Recovery
