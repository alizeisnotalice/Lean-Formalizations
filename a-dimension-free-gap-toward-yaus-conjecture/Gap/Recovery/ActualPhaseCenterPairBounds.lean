module
public import Gap.Recovery.ActualPhaseCenterExactEnergy

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Comparison Heat Moving Selection InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2500000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

def phaseActualCenterMean (hn : 0<n) (t : ℝ) (w : Amb n→ℝ) (A : Amb n→End n) (x : Amb n) :
    TensorCoordinates n :=
  (centerNormalMass hn t w x)⁻¹ • centerNormalMoment hn t w (complement A) x

theorem phaseActualCenterMean_norm {hn : 0<n} {t : ℝ} {N : PhaseNormalSampling A}
    {w : Amb n→ℝ} {x : PhaseSphere n} (C : PhasePhysicalCenterLaw hn t N w x) :
    ‖phaseActualCenterMean hn t w A x.val‖≤1 :=
  actual_center_projection_mean_norm hn C.center

/-- Good-center replacement for actual rotation heat of the full
projected tensor, with the actual unprojected vector heat after
replacement. Zero-mass centers contribute exactly zero. -/
theorem actual_phase_center_good_pair
    (hn : 0<n) (h : SmoothPair ρ A) {t : ℝ} (ht : 0<t)
    (N : PhaseNormalSampling A) (x : PhaseSphere n)
    {m G : Amb n→ℝ} (hm : Measurable m) (hG : Measurable G) (hw : Charge (ρ*G))
    (hSupp : ∀ y,‖y‖=Real.sqrt n→G y=0→m y=0)
    {d : Amb n→Amb n} (hd : Measurable d) (hdTan : ∀ y,‖y‖=Real.sqrt n→⟪d y,y⟫_ℝ=0)
    {M B : ℝ} (hM : 0≤M) (hB : 0≤B)
    (hratio : ∀ y,‖y‖=Real.sqrt n→|m y/G y|≤M) (hDb : ∀ y,‖y‖=Real.sqrt n→‖d y‖≤B)
    (C : PhasePhysicalCenterLaw hn t N (ρ*G) x) (Y : RankThree n)
    {a : ℝ} (ha : 0≤a)
    (hGood : centerNormalMass hn t (ρ*G) x.val -
      ‖centerNormalMoment hn t (ρ*G) (complement A) x.val‖^2 /
      centerNormalMass hn t (ρ*G) x.val ≤ a) :
    let T := rankThreeRotationHeat hn t.toNNReal (phaseProjectedCharge ρ N m d) x.val
    let U := vectorRotationHeat hn t.toNNReal (fun y=>(ρ y*m y) • A y (d y)) x.val
    let J := phaseActualCenterMean hn t (ρ*G) A x.val
    |⟪T,Y⟫_ℝ-⟪U,phaseContractTest J Y⟫_ℝ|^2≤
      ‖Y‖^2*heatApply (kernel n) t (phaseCenterEnergyDensity ρ A m G d) x.val*a := by
  let V := phaseCenterProjectedDerivative N x m G d
  let J := phaseActualCenterMean hn t (ρ*G) A x.val
  let _ : IsFiniteMeasure C.center.law := C.center.finite
  have hV := phaseCenterProjectedDerivative_memLp N x hm hG hd hM hratio hDb C
  obtain ⟨hT,hU⟩ := actual_phase_center_exact_heat_readout hn ht N x hm hG hw hSupp hd hdTan
    hM hB hratio hDb C
  have hE := actual_phase_center_exact_energy hn h ht N x hm hG hw hd hdTan hM hB hratio hDb C
  dsimp only
  rw [← hT,← hU,← hE]
  change |⟪∫ z,phaseTensorProduct (V z) (C.center.tensor z) ∂C.center.law,Y⟫_ℝ-
    ⟪∫ z,V z ∂C.center.law,phaseContractTest J Y⟫_ℝ|^2≤_
  by_cases hp : 0<centerNormalMass hn t (ρ*G) x.val
  · have hV1 := hV.integrable (by norm_num : (1:ℝ≥0∞)≤2)
    have hTb : ∀ᵐ z ∂C.center.law,‖phaseTensorProduct (V z) (C.center.tensor z)‖≤M*B :=
      C.center.unit.mono fun z hz=>by
        rw [phaseTensorProduct_norm,hz,mul_one]
        exact phaseCenterProjectedDerivative_bound N x hM hratio hDb z
    have hTm : AEStronglyMeasurable (fun z=>phaseTensorProduct (V z) (C.center.tensor z)) C.center.law :=
      phaseTensorProduct_continuous.comp_aestronglyMeasurable
        (hV.aestronglyMeasurable.prodMk C.center.measurable.aestronglyMeasurable)
    have hTi : Integrable (fun z=>phaseTensorProduct (V z) (C.center.tensor z)) C.center.law :=
      Integrable.of_bound hTm (M*B) hTb
    have hPi : Integrable (fun z=>⟪phaseTensorProduct (V z) (C.center.tensor z),Y⟫_ℝ) C.center.law :=
      hTi.inner_const _
    have hUi : Integrable (fun z=>⟪V z,phaseContractTest J Y⟫_ℝ) C.center.law := hV1.inner_const _
    have hPair₁ : ⟪∫ z,phaseTensorProduct (V z) (C.center.tensor z) ∂C.center.law,Y⟫_ℝ=
        ∫ z,⟪phaseTensorProduct (V z) (C.center.tensor z),Y⟫_ℝ ∂C.center.law := by
      rw [real_inner_comm,← integral_inner hTi]
      exact integral_congr_ae (ae_of_all _ fun z=>real_inner_comm _ _)
    have hPair₂ : ⟪∫ z,V z ∂C.center.law,phaseContractTest J Y⟫_ℝ=
        ∫ z,⟪V z,phaseContractTest J Y⟫_ℝ ∂C.center.law := by
      rw [real_inner_comm,← integral_inner hV1]
      exact integral_congr_ae (ae_of_all _ fun z=>real_inner_comm _ _)
    rw [hPair₁,hPair₂,← integral_sub hPi hUi]
    have he (z : RoundRotationGroup n×Fin (n+2)) :
        ⟪phaseTensorProduct (V z) (C.center.tensor z),Y⟫_ℝ-
        ⟪V z,phaseContractTest J Y⟫_ℝ=
          ⟪phaseTensorProduct (V z) (C.center.tensor z-J),Y⟫_ℝ := by
      rw [← phaseContractTest_pair]
      change _=⟪phaseTensorInSecond (V z) (C.center.tensor z-J),Y⟫_ℝ
      rw [map_sub,inner_sub_left]
      rfl
    simp_rw [he]
    exact actual_phase_projection_good_center_tensor C.center hp V hV Y ha hGood
  · have hMass : C.center.law.real univ=0 := by
      rw [C.center.mass]
      exact le_antisymm (le_of_not_gt hp) (C.center.mass ▸ ENNReal.toReal_nonneg)
    have hMeasure : C.center.law=0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [Measure.real] at hMass
      have he := congrArg ENNReal.ofReal hMass
      simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_zero] using he
    rw [hMeasure]
    simp

/-- Bad-center absolute pairing bound with the actual scalar heat
energy and actual center mass, for any bounded sampled multiplier. -/
theorem actual_phase_center_bad_pair
    (hn : 0<n) (h : SmoothPair ρ A) {t : ℝ} (ht : 0<t)
    (N : PhaseNormalSampling A) (x : PhaseSphere n)
    {m G : Amb n→ℝ} (hm : Measurable m) (hG : Measurable G) (hw : Charge (ρ*G))
    (hSupp : ∀ y,‖y‖=Real.sqrt n→G y=0→m y=0)
    {d : Amb n→Amb n} (hd : Measurable d) (hdTan : ∀ y,‖y‖=Real.sqrt n→⟪d y,y⟫_ℝ=0)
    {M B : ℝ} (hM : 0≤M) (hB : 0≤B)
    (hratio : ∀ y,‖y‖=Real.sqrt n→|m y/G y|≤M) (hDb : ∀ y,‖y‖=Real.sqrt n→‖d y‖≤B)
    (C : PhasePhysicalCenterLaw hn t N (ρ*G) x) (Y : RankThree n) :
    |⟪rankThreeRotationHeat hn t.toNNReal (phaseProjectedCharge ρ N m d) x.val,Y⟫_ℝ|^2≤
      ‖Y‖^2*centerNormalMass hn t (ρ*G) x.val*
        heatApply (kernel n) t (phaseCenterEnergyDensity ρ A m G d) x.val := by
  let V := phaseCenterProjectedDerivative N x m G d
  let F := fun z=>phaseTensorProduct (V z) (C.center.tensor z)
  let _ : IsFiniteMeasure C.center.law := C.center.finite
  have hV := phaseCenterProjectedDerivative_memLp N x hm hG hd hM hratio hDb C
  obtain ⟨hT,_⟩ := actual_phase_center_exact_heat_readout hn ht N x hm hG hw hSupp hd hdTan
    hM hB hratio hDb C
  have hE := actual_phase_center_exact_energy hn h ht N x hm hG hw hd hdTan hM hB hratio hDb C
  have hFb : ∀ᵐ z ∂C.center.law,‖F z‖≤M*B :=
    C.center.unit.mono fun z hz=>by
      unfold F
      rw [phaseTensorProduct_norm,hz,mul_one]
      exact phaseCenterProjectedDerivative_bound N x hM hratio hDb z
  have hFm : AEStronglyMeasurable F C.center.law :=
    phaseTensorProduct_continuous.comp_aestronglyMeasurable
        (hV.aestronglyMeasurable.prodMk C.center.measurable.aestronglyMeasurable)
  have hF2 : MemLp F 2 C.center.law := MemLp.of_bound hFm (M*B) hFb
  have hOne : MemLp (fun _ : RoundRotationGroup n×Fin (n+2)=>(1:ℝ)) 2 C.center.law := memLp_const _
  have hCS := norm_integral_smul_sq_le hOne hF2
  simp only [one_smul,one_pow,integral_const,smul_eq_mul,mul_one] at hCS
  have hFv : (∫ z,‖F z‖^2 ∂C.center.law)=∫ z,‖V z‖^2 ∂C.center.law := by
    apply integral_congr_ae
    filter_upwards [C.center.unit] with z hz
    unfold F
    rw [phaseTensorProduct_norm,hz,mul_one]
  rw [hFv,C.center.mass,hE] at hCS
  rw [← hT]
  change |⟪∫ z,F z ∂C.center.law,Y⟫_ℝ|^2≤_
  have hp := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (∫ z,F z ∂C.center.law) Y) 2
  rw [mul_pow] at hp
  exact hp.trans ((mul_le_mul_of_nonneg_right hCS (sq_nonneg _)).trans_eq (by ring))

end YauGap.Recovery
