module

public import Gap.Recovery.ActualDetectorRowBudget
public import Gap.Recovery.RecoveryDetectorIntegral

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

abbrev DetectorSample (ι : Type*) := ι × (ℝ × (ℝ × Unit))

/-- The detector's index, physical log time and fractional log-time
variables, prior to sampling the observed point. -/
def detectorLaw (h : ℝ) : Measure (DetectorSample ι) :=
  recoveryBracketAreaLaw L.indices L.weight L.T h (Measure.dirac ())

def detectorArea (β : ι → ℝ → Amb n → ℝ) (p : DetectorSample ι) : ℝ :=
  max 0 (L.s/p.2.1)* (round n).real {x | 0 < β p.1 p.2.1 x}

def detectorGradient (ψ : ι → ℝ → Amb n → ℝ) (p : DetectorSample ι) : ℝ :=
  L.s*(∫ x,‖gradS (ψ p.1 p.2.1) x‖^2 ∂round n)

def detectorOriginal (A : Amb n → End n) (β : ι → ℝ → Amb n → ℝ) (p : DetectorSample ι) : ℝ :=
  L.s⁻¹*(∫ x in {x | 0 < β p.1 p.2.1 x},
    hsSq (correctedTensor L.ρ A L.s (L.f p.1) (L.b p.1) x) ∂round n)

def detectorRemainder (hn : 0 < n) (A : Amb n → End n) (g : ι → ℝ → Amb n → ℝ)
    (p : DetectorSample ι) : ℝ :=
  let q := p.2.2.1*p.2.1
  let U := L.s⁻¹ • recoveryHeatPrimitive hn (fun y => L.ρ y*g p.1 p.2.1 y) q
  let Z := correctedTensor L.ρ A L.s U (g p.1 p.2.1) -
    tensorRotationHeat hn q.toNNReal (normalChargeTensor L.ρ A (g p.1 p.2.1))
  L.s⁻¹*(∫ x,hsSq (Z x) ∂round n)

def detectorLoss (hn : 0 < n) (g ψ : ι → ℝ → Amb n → ℝ)
    (ε : ι → ℝ → Measure (Amb n)) (c γ : ℝ) (p : DetectorSample ι) : ℝ :=
  let q := p.2.2.1*p.2.1
  let μ := L.patch p.1 p.2.1
  let N := heatObservationLaw μ q
  let χ := detectorBufferedCutoff 2 (ψ p.1 p.2.1)
  c*(N.real {x | χ x ≠ 1})+
    c*(N.real {x | γ < ‖L.shortLocalField hn g (p.1,p.2.1,p.2.2.1,x)‖})+
    (ε p.1 p.2.1).real univ + ∫ y,max (-g p.1 p.2.1 y) 0 ∂weighted L.ρ

theorem detectorLaw_mass_integral {h : ℝ} (hh : 0 < h) :
    (∫⁻ p,L.patch p.1 p.2.1 univ ∂L.detectorLaw h) = L.mass := by
  let ν := recoveryAverageLaw h
  let _ : IsProbabilityMeasure ν := recoveryAverageLaw_probability hh
  let _ : SFinite (weighted L.ρ) := by unfold weighted; infer_instance
  have hm : Measurable (fun p : DetectorSample ι => L.patch p.1 p.2.1 univ) :=
    measurable_from_prod_countable_right fun i =>
      (recoveryPatchLaw_mass_measurable (weighted L.ρ) (L.a_measurable i)).comp measurable_fst
  rw [detectorLaw,recoveryBracketAreaLaw_lintegral _ _ _ _ _ hm]
  unfold recoveryBracketArea mass recoveryBracket
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr
  intro t
  simp only [lintegral_const,Measure.dirac_apply_of_mem (mem_univ ()),mul_one]
  change (L.patch i t univ)*ν univ = _
  rw [IsProbabilityMeasure.measure_univ (μ := ν),mul_one]

end RecoveryGradientList

/-- The transported detector after integrating the actual physical
bracket. The displayed inputs are measurable area, derivative and
corrected-tensor budgets (M:25)–(M:27), and the residual cost. -/
theorem actual_detector_bracket_budget :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}, ∀ (hn : 0 < n) {ι : Type*}
      [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
      (L : RecoveryGradientList n ι) {A : Amb n → End n}, SmoothPair L.ρ A →
      ∀ (g ψ β : ι → ℝ → Amb n → ℝ) (ε : ι → ℝ → Measure (Amb n)),
      (∀ i t, ContDiff ℝ ∞ (g i t)) → (∀ i t, ContDiff ℝ ∞ (ψ i t)) →
      (∀ i t, Continuous (β i t)) → (∀ i, ContDiff ℝ ∞ (L.b i)) →
      (∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, t ≤ 1 ∧
        (∀ᵐ x ∂round n, 0 ≤ ψ i t x ∧ ψ i t x ≤ β i t x) ∧
        (∀ x, ‖x‖ = Real.sqrt n → ψ i t x ≠ 0 → L.b i x = g i t x)) →
      (∀ i t, IsFiniteMeasure (ε i t)) →
      ∀ {h γ c : ℝ}, 0 < h → 0 < γ → 0 ≤ c →
      (∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ENNReal.ofReal c • L.patch i t ≤
        (weighted L.ρ).withDensity (fun x => ENNReal.ofReal (max (g i t x) 0)) + ε i t) →
      Measurable (L.detectorArea β) → Measurable (L.detectorGradient ψ) →
      Measurable (L.detectorOriginal A β) → Measurable (L.detectorRemainder hn A g) →
      Measurable (L.detectorLoss hn g ψ ε c γ) →
      ∀ {P Q R S E : ℝ}, 0 ≤ P → 0 ≤ Q → 0 ≤ R → 0 ≤ S → 0 ≤ E →
      (∫⁻ p,ENNReal.ofReal (L.detectorArea β p) ∂L.detectorLaw h) ≤ ENNReal.ofReal P →
      (∫⁻ p,ENNReal.ofReal (L.detectorGradient ψ p) ∂L.detectorLaw h) ≤ ENNReal.ofReal Q →
      (∫⁻ p,ENNReal.ofReal (L.detectorOriginal A β p) ∂L.detectorLaw h) ≤ ENNReal.ofReal R →
      (∫⁻ p,ENNReal.ofReal (L.detectorRemainder hn A g p) ∂L.detectorLaw h) ≤ ENNReal.ofReal S →
      (∫⁻ p,ENNReal.ofReal (L.detectorLoss hn g ψ ε c γ p) ∂L.detectorLaw h) ≤ ENNReal.ofReal E →
      ENNReal.ofReal c*L.mass ≤ ENNReal.ofReal
        (2*K*γ*(Real.sqrt P*Real.sqrt Q)+Real.sqrt P*Real.sqrt (2*(R+S))+E) := by
  obtain ⟨K,hK,hDetector⟩ := actual_detector_row_budget
  refine ⟨K,hK,?_⟩
  intro n hn ι iM iC iS L A hPair g ψ β ε hg hψ hβ hb hSupport hε h γ c hh hγ hc hDom
    hA hD hZ hH hLm P Q R S E hP hQ hR hS hE hAb hDb hZb hHb hLoss
  let ν := L.detectorLaw h
  let V := fun p => 2*(L.detectorOriginal A β p+L.detectorRemainder hn A g p)
  let F := fun p : RecoveryGradientList.DetectorSample ι => c*(L.patch p.1 p.2.1).real univ
  have hF : Measurable (fun p : RecoveryGradientList.DetectorSample ι => (L.patch p.1 p.2.1).real univ) := by
    let _ : SFinite (weighted L.ρ) := by unfold weighted; infer_instance
    exact measurable_from_prod_countable_right fun i =>
      (recoveryPatchLaw_mass_measurable (weighted L.ρ) (L.a_measurable i)).ennreal_toReal.comp measurable_fst
  have hMassEq : (∫⁻ p,ENNReal.ofReal (F p) ∂ν) = ENNReal.ofReal c*L.mass := by
    simp only [F,ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul _ hF.ennreal_ofReal]
    congr 1
    refine Eq.trans ?_ (L.detectorLaw_mass_integral hh)
    apply lintegral_congr
    intro p
    let _ : IsFiniteMeasure (L.patch p.1 p.2.1) := L.patch_finite p.1 p.2.1
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hZ₀ (p : RecoveryGradientList.DetectorSample ι) : 0 ≤ L.detectorOriginal A β p :=
    mul_nonneg (inv_nonneg.mpr L.scale_pos.le) (integral_nonneg fun x =>
      (sq_nonneg _).trans (round_opNorm_sq_le_hsSq _))
  have hH₀ (p : RecoveryGradientList.DetectorSample ι) : 0 ≤ L.detectorRemainder hn A g p :=
    mul_nonneg (inv_nonneg.mpr L.scale_pos.le) (integral_nonneg fun x =>
      (sq_nonneg _).trans (round_opNorm_sq_le_hsSq _))
  have hVm : Measurable V := (hZ.add hH).const_mul 2
  have hV₀ (p : RecoveryGradientList.DetectorSample ι) : 0 ≤ V p :=
    mul_nonneg (by norm_num) (add_nonneg (hZ₀ p) (hH₀ p))
  have hVb : (∫⁻ p,ENNReal.ofReal (V p) ∂ν) ≤ ENNReal.ofReal (2*(R+S)) := by
    simp only [V,ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),ENNReal.ofReal_add (hZ₀ _) (hH₀ _)]
    let z := fun p => ENNReal.ofReal (L.detectorOriginal A β p)
    let v := fun p => ENNReal.ofReal (L.detectorRemainder hn A g p)
    have hm : Measurable (fun p => z p+v p) := hZ.ennreal_ofReal.add hH.ennreal_ofReal
    change (∫⁻ p,ENNReal.ofReal 2*(z p+v p) ∂ν) ≤ _
    rw [lintegral_const_mul _ hm,lintegral_add_left (show Measurable z from hZ.ennreal_ofReal),
      ENNReal.ofReal_add hR hS]
    exact mul_le_mul_of_nonneg_left (add_le_add hZb hHb) bot_le
  have hFC : ∀ᵐ p ∂ν,F p ≤ 2*K*γ*(Real.sqrt (L.detectorArea β p)*Real.sqrt (L.detectorGradient ψ p))+
      Real.sqrt (L.detectorArea β p)*Real.sqrt (V p)+L.detectorLoss hn g ψ ε c γ p := by
    have hm : MeasurableSet {p | F p ≤
        2*K*γ*(Real.sqrt (L.detectorArea β p)*Real.sqrt (L.detectorGradient ψ p))+
        Real.sqrt (L.detectorArea β p)*Real.sqrt (V p)+L.detectorLoss hn g ψ ε c γ p} :=
      measurableSet_le (hF.const_mul c)
        ((((Real.continuous_sqrt.measurable.comp hA).mul
          (Real.continuous_sqrt.measurable.comp hD)).const_mul (2*K*γ)).add
          ((Real.continuous_sqrt.measurable.comp hA).mul (Real.continuous_sqrt.measurable.comp hVm)) |>.add hLm)
    apply recoveryBracketAreaLaw_ae L.indices L.weight L.T h (Measure.dirac ()) hm
    intro i hi
    filter_upwards [logTime_ae_pos L.T,hSupport i hi,hDom i hi] with t ht hData hDomt
    obtain ⟨ht₁,hBounds,hLocal⟩ := hData
    have hα : ∀ᵐ r ∂recoveryAverageLaw h, r ∈ Ioc h (2*h) :=
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
    filter_upwards [hα] with r hr
    apply ae_of_all
    intro u
    let p : RecoveryGradientList.DetectorSample ι := (i,t,r,u)
    let N := heatObservationLaw (L.patch i t) (r*t)
    let U := L.s⁻¹ • recoveryHeatPrimitive hn (fun y => L.ρ y*g i t y) (r*t)
    let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
    let _ : IsFiniteMeasure (ε i t) := hε i t
    have hr₀ := hh.trans hr.1
    have hRow := hDetector hn hPair (L.f_smooth i) (hb i) (hg i t) (hψ i t) (hβ i t)
      hBounds L.scale_pos ht ht₁ hr₀ hγ hc (L.charge i) hLocal
      (L.patch i t) (ε i t) (L.patch_support i t) hDomt
    have hEq : N.real {x | γ < Real.sqrt t*‖gradS (L.f i-U) x‖} =
        N.real {x | γ < ‖L.shortLocalField hn g (i,t,r,x)‖} := by
      unfold Measure.real
      congr 1
      apply measure_congr
      filter_upwards [heatObservationLaw_support (L.patch i t) (r*t)] with x hx
      have hNorm := L.shortLocalField_norm hn g (i := i) (t := t) (r := r) hx hPair.1 (hg i t)
      change ‖L.shortLocalField hn g (i,t,r,x)‖ = Real.sqrt t*‖gradS (L.f i-U) x‖ at hNorm
      change (γ < Real.sqrt t*‖gradS (L.f i-U) x‖) ↔ (γ < ‖L.shortLocalField hn g (i,t,r,x)‖)
      rw [hNorm]
    let B := {x | 0 < β i t x}
    have hArea : L.detectorArea β p = (L.s/t)*(round n).real B := by
      unfold RecoveryGradientList.detectorArea
      change max 0 (L.s/t)*(round n).real B = _
      rw [max_eq_right (div_nonneg L.scale_pos.le ht.le)]
    let J := L.detectorOriginal A β p
    let H := L.detectorRemainder hn A g p
    have hJ := hZ₀ p
    have hH := hH₀ p
    have hSqrt : Real.sqrt J+Real.sqrt H ≤ Real.sqrt (V p) := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      change (Real.sqrt J+Real.sqrt H)^2 ≤ (Real.sqrt (2*(J+H)))^2
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2*(J+H))]
      have hS := sq_nonneg (Real.sqrt J-Real.sqrt H)
      rw [sub_sq,Real.sq_sqrt hJ,Real.sq_sqrt hH] at hS
      rw [add_sq,Real.sq_sqrt hJ,Real.sq_sqrt hH]
      linarith only [hS]
    have hJoin := mul_le_mul_of_nonneg_left hSqrt (Real.sqrt_nonneg (L.detectorArea β p))
    change F p ≤ 2*K*γ*(Real.sqrt (L.detectorArea β p)*Real.sqrt (L.detectorGradient ψ p))+
      Real.sqrt (L.detectorArea β p)*Real.sqrt (V p)+L.detectorLoss hn g ψ ε c γ p
    have hRow' : F p ≤ 2*K*γ*(Real.sqrt (L.detectorArea β p)*Real.sqrt (L.detectorGradient ψ p))+
      Real.sqrt (L.detectorArea β p)*Real.sqrt J+Real.sqrt (L.detectorArea β p)*Real.sqrt H+
      L.detectorLoss hn g ψ ε c γ p := by
      rw [hArea]
      dsimp only at hRow
      simp only [F,p,RecoveryGradientList.detectorLoss,RecoveryGradientList.detectorGradient] 
      change _ ≤ _ + _ + _ + (c*N.real {x | detectorBufferedCutoff 2 (ψ i t) x ≠ 1} +
        c*N.real {x | γ < ‖L.shortLocalField hn g (i,t,r,x)‖} +
          (ε i t).real univ + ∫ y,max (-g i t y) 0 ∂weighted L.ρ)
      rw [← hEq]
      simp only [J,H,p,RecoveryGradientList.detectorOriginal,RecoveryGradientList.detectorRemainder,
        one_div,U,N] at hRow ⊢
      linarith only [hRow]
    rw [mul_add] at hJoin
    linarith only [hRow',hJoin]
  rw [← hMassEq]
  exact lintegral_recovery_detector_le ν hA hD hVm
    (ae_of_all _ fun _ => mul_nonneg (le_max_left _ _) ENNReal.toReal_nonneg)
    (ae_of_all _ fun _ => mul_nonneg L.scale_pos.le (integral_nonneg fun _ => sq_nonneg _))
    (ae_of_all _ hV₀) (ae_of_all _ fun _ => by unfold RecoveryGradientList.detectorLoss; positivity)
    (by positivity) hP hQ (by positivity) hE hAb hDb hVb hLoss hFC

end YauGap.Recovery
