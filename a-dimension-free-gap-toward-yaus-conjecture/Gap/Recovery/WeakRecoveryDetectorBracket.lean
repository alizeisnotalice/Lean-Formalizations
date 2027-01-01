module

public import Gap.Recovery.WeakDetectorRowBudget
public import Gap.Recovery.WeakDetectorFieldNorm
public import Gap.Recovery.WeakRecoveryDetectorLoss

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving RecoveryGradientList
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

def weakDetectorGradient (dψ : ι → ℝ → Amb n → Amb n) (p : DetectorSample ι) : ℝ :=
  L.s*(∫ x,‖dψ p.1 p.2.1 x‖^2 ∂round n)

def weakDetectorRemainder {L : RecoveryGradientList n ι} {hn : 0 < n} {g : ι → ℝ → Amb n → ℝ}
    (J : L.WeakRecoveryJets hn g) (A : Amb n → End n) (p : DetectorSample ι) : ℝ :=
  weakRemainderCost J A p.1 p.2.1 (p.2.2.1*p.2.1)

theorem weakDetectorGradient_measurable {dψ : ι → ℝ → Amb n → Amb n}
    (hψ : ∀ i, Measurable (Function.uncurry (dψ i))) :
    Measurable (L.weakDetectorGradient dψ) := by
  apply measurable_from_prod_countable_right
  intro i
  have h : Measurable (fun t : ℝ => ∫ x,‖dψ i t x‖^2 ∂round n) :=
    ((hψ i).norm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable
  exact (h.const_mul L.s).comp measurable_fst

theorem weakDetectorRemainder_measurable {hn : 0 < n} {g : ι → ℝ → Amb n → ℝ}
    (J : L.WeakRecoveryJets hn g) {A : Amb n → End n}
    (hPair : SmoothPair L.ρ A) (hG : ∀ i, Measurable (Function.uncurry (g i))) :
    Measurable (weakDetectorRemainder J A) := by
  apply measurable_from_prod_countable_right
  intro i
  let T : ℝ × (ℝ × Unit) → ℝ × ℝ := fun p => (p.1,p.2.1*p.1)
  have hT : Measurable T := measurable_fst.prodMk (measurable_snd.fst.mul measurable_fst)
  change Measurable ((Function.uncurry (weakRemainderCost J A i)) ∘ T)
  exact (weakRemainderCost_measurable J hPair hG i).comp hT

end RecoveryGradientList

set_option maxHeartbeats 2000000 in
/-- The transported detector after integrating the actual physical
bracket. The displayed inputs are measurable area, derivative and
corrected-tensor budgets (M:25)–(M:27), and the residual cost. -/
theorem actual_weak_detector_bracket_budget :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}, ∀ (hn : 0 < n) {ι : Type*}
      [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
      (L : RecoveryGradientList n ι) {A : Amb n → End n}, SmoothPair L.ρ A →
      ∀ {g : ι → ℝ → Amb n → ℝ}, ∀ (WJ : L.WeakRecoveryJets hn g)
      (ψ β : ι → ℝ → Amb n → ℝ) (dψ : ι → ℝ → Amb n → Amb n) (ε : ι → ℝ → Measure (Amb n)),
      (∀ i, Measurable (Function.uncurry (g i))) →
      (∀ i, Measurable (Function.uncurry (ψ i))) → (∀ i, Measurable (Function.uncurry (β i))) →
      (∀ i t, ∃ G B : ℝ, ∀ x, ‖x‖ = Real.sqrt n → |g i t x| ≤ G ∧ |L.ρ x*g i t x| ≤ B) →
      (∀ i t, VolumeHOne (ψ i t) (dψ i t)) → (∀ i, ContDiff ℝ ∞ (L.b i)) →
      (∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, t ≤ 1 ∧
        (∀ x, ‖x‖ = Real.sqrt n → 0 ≤ ψ i t x ∧ ψ i t x ≤ β i t x ∧ β i t x ≤ 1) ∧
        (∀ᵐ x ∂round n, ψ i t x ≠ 0 → L.b i x = g i t x)) →
      (∀ i t, IsFiniteMeasure (ε i t)) →
      ∀ {h γ c : ℝ}, 0 < h → 0 < γ → 0 ≤ c →
      (∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ENNReal.ofReal c • L.patch i t ≤
        (weighted L.ρ).withDensity (fun x => ENNReal.ofReal (max (g i t x) 0)) + ε i t) →
      Measurable (L.detectorArea β) → Measurable (L.weakDetectorGradient dψ) →
      Measurable (L.detectorOriginal A β) → Measurable (weakDetectorRemainder WJ A) →
      Measurable (weakDetectorLoss WJ ψ ε c γ) →
      ∀ {P Q R S E : ℝ}, 0 ≤ P → 0 ≤ Q → 0 ≤ R → 0 ≤ S → 0 ≤ E →
      (∫⁻ p,ENNReal.ofReal (L.detectorArea β p) ∂L.detectorLaw h) ≤ ENNReal.ofReal P →
      (∫⁻ p,ENNReal.ofReal (L.weakDetectorGradient dψ p) ∂L.detectorLaw h) ≤ ENNReal.ofReal Q →
      (∫⁻ p,ENNReal.ofReal (L.detectorOriginal A β p) ∂L.detectorLaw h) ≤ ENNReal.ofReal R →
      (∫⁻ p,ENNReal.ofReal (weakDetectorRemainder WJ A p) ∂L.detectorLaw h) ≤ ENNReal.ofReal S →
      (∫⁻ p,ENNReal.ofReal (weakDetectorLoss WJ ψ ε c γ p) ∂L.detectorLaw h) ≤ ENNReal.ofReal E →
      ENNReal.ofReal c*L.mass ≤ ENNReal.ofReal
        (2*K*γ*(Real.sqrt P*Real.sqrt Q)+Real.sqrt P*Real.sqrt (2*(R+S))+E) := by
  obtain ⟨K,hK,hDetector⟩ := weak_detector_row_budget
  refine ⟨K,hK,?_⟩
  intro n hn ι iM iC iS L A hPair g WJ ψ β dψ ε hgm hψm hβm hGB hψ hb hSupport hε h γ c hh hγ hc hDom
    hA hD hZ hH hLm P Q R S E hP hQ hR hS hE hAb hDb hZb hHb hLoss
  let ν := L.detectorLaw h
  let V := fun p => 2*(L.detectorOriginal A β p+weakDetectorRemainder WJ A p)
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
  have hH₀ (p : RecoveryGradientList.DetectorSample ι) : 0 ≤ weakDetectorRemainder WJ A p :=
    mul_nonneg (inv_nonneg.mpr L.scale_pos.le) (integral_nonneg fun x =>
      (sq_nonneg _).trans (round_opNorm_sq_le_hsSq _))
  have hVm : Measurable V := (hZ.add hH).const_mul 2
  have hV₀ (p : RecoveryGradientList.DetectorSample ι) : 0 ≤ V p :=
    mul_nonneg (by norm_num) (add_nonneg (hZ₀ p) (hH₀ p))
  have hVb : (∫⁻ p,ENNReal.ofReal (V p) ∂ν) ≤ ENNReal.ofReal (2*(R+S)) := by
    simp only [V,ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),ENNReal.ofReal_add (hZ₀ _) (hH₀ _)]
    let z := fun p => ENNReal.ofReal (L.detectorOriginal A β p)
    let v := fun p => ENNReal.ofReal (weakDetectorRemainder WJ A p)
    have hm : Measurable (fun p => z p+v p) := hZ.ennreal_ofReal.add hH.ennreal_ofReal
    change (∫⁻ p,ENNReal.ofReal 2*(z p+v p) ∂ν) ≤ _
    rw [lintegral_const_mul _ hm,lintegral_add_left (show Measurable z from hZ.ennreal_ofReal),
      ENNReal.ofReal_add hR hS]
    exact mul_le_mul_of_nonneg_left (add_le_add hZb hHb) bot_le
  have hFC : ∀ᵐ p ∂ν,F p ≤ 2*K*γ*(Real.sqrt (L.detectorArea β p)*Real.sqrt (L.weakDetectorGradient dψ p))+
      Real.sqrt (L.detectorArea β p)*Real.sqrt (V p)+weakDetectorLoss WJ ψ ε c γ p := by
    have hm : MeasurableSet {p | F p ≤
        2*K*γ*(Real.sqrt (L.detectorArea β p)*Real.sqrt (L.weakDetectorGradient dψ p))+
        Real.sqrt (L.detectorArea β p)*Real.sqrt (V p)+weakDetectorLoss WJ ψ ε c γ p} :=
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
    let U := closedRecoveryPrimitive hn (mul_nonneg (hh.trans hr.1).le ht.le) (WJ.source i t)
    let W := smoothRoundH2 (round n) (round_support n) (L.f i) (L.f_smooth i)-L.s⁻¹ • U
    let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
    let _ : IsFiniteMeasure (ε i t) := hε i t
    have hr₀ := hh.trans hr.1
    have hq : 0 < r*t := mul_pos hr₀ ht
    obtain ⟨G,B,hGB₀⟩ := hGB i t
    have hSlice : Measurable (fun x : Amb n => (t,x)) := measurable_const.prodMk measurable_id
    have hg : Measurable (g i t) := (hgm i).comp hSlice
    have hψ₀ : Measurable (ψ i t) := (hψm i).comp hSlice
    have hβ₀ : Measurable (β i t) := (hβm i).comp hSlice
    have hRow := hDetector hn hPair (L.f_smooth i) (hb i) hg hψ₀ hβ₀ (hψ i t)
      hBounds (fun x hx => (hGB₀ x hx).1) (fun x hx => (hGB₀ x hx).2)
      (WJ.source i t) L.scale_pos ht ht₁ hq hγ hc (L.charge i) hLocal
      (L.patch i t) (ε i t) (L.patch_support i t) hDomt
    have hEq : N.real {x | γ < Real.sqrt t*‖roundH2Gradient W x‖} =
        N.real {x | γ < ‖weakShortLocalField WJ (i,t,r,x)‖} := by
      unfold Measure.real
      congr 1
      apply measure_congr
      have hc : N ≪ round n := withDensity_absolutelyContinuous _ _
      filter_upwards [hc.ae_le (weakShortLocalField_norm_ae WJ i hq.le)] with x hx
      change (γ < Real.sqrt t*‖roundH2Gradient W x‖) ↔ (γ < ‖weakShortLocalField WJ (i,t,r,x)‖)
      rw [hx]
    have hRemainder : (L.s⁻¹*(∫ x,hsSq (roundH2Hess U x+normalChargeTensor L.ρ A (g i t) x-
      tensorRotationHeat hn (r*t).toNNReal (normalChargeTensor L.ρ A (g i t)) x) ∂round n)) =
        weakDetectorRemainder WJ A p := by
      unfold weakDetectorRemainder weakRemainderCost
      congr 1
      exact integral_congr_ae ((weakRemainderTensor_ae_repr WJ A i t hq.le).mono
        (fun x hx => congrArg hsSq hx.symm))
    let B := {x | 0 < β i t x}
    have hArea : L.detectorArea β p = (L.s/t)*(round n).real B := by
      unfold RecoveryGradientList.detectorArea
      change max 0 (L.s/t)*(round n).real B = _
      rw [max_eq_right (div_nonneg L.scale_pos.le ht.le)]
    let J := L.detectorOriginal A β p
    let H := weakDetectorRemainder WJ A p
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
    change F p ≤ 2*K*γ*(Real.sqrt (L.detectorArea β p)*Real.sqrt (L.weakDetectorGradient dψ p))+
      Real.sqrt (L.detectorArea β p)*Real.sqrt (V p)+weakDetectorLoss WJ ψ ε c γ p
    have hRow' : F p ≤ 2*K*γ*(Real.sqrt (L.detectorArea β p)*Real.sqrt (L.weakDetectorGradient dψ p))+
      Real.sqrt (L.detectorArea β p)*Real.sqrt J+Real.sqrt (L.detectorArea β p)*Real.sqrt H+
      weakDetectorLoss WJ ψ ε c γ p := by
      rw [hArea]
      dsimp only at hRow
      have hLossEq : weakDetectorLoss WJ ψ ε c γ p =
          c*N.real {x | detectorBufferedCutoff 2 (ψ i t) x ≠ 1} +
          c*N.real {x | γ < ‖weakShortLocalField WJ (i,t,r,x)‖} +
          (ε i t).real univ + ∫ y,max (-g i t y) 0 ∂weighted L.ρ := by
        simp only [weakDetectorLoss,detectorObservedEvent,p,one_mul,N]
        rfl
      rw [hLossEq,← hEq]
      change _ ≤ _ + _ + _ + (c*N.real {x | detectorBufferedCutoff 2 (ψ i t) x ≠ 1} +
        c*N.real {x | γ < Real.sqrt t*‖roundH2Gradient W x‖} +
          (ε i t).real univ + ∫ y,max (-g i t y) 0 ∂weighted L.ρ)
      dsimp only [F,p,RecoveryGradientList.weakDetectorGradient,J,RecoveryGradientList.detectorOriginal,H]
      rw [← hRemainder]
      linarith only [hRow]
    rw [mul_add] at hJoin
    linarith only [hRow',hJoin]
  rw [← hMassEq]
  exact lintegral_recovery_detector_le ν hA hD hVm
    (ae_of_all _ fun _ => mul_nonneg (le_max_left _ _) ENNReal.toReal_nonneg)
    (ae_of_all _ fun _ => mul_nonneg L.scale_pos.le (integral_nonneg fun _ => sq_nonneg _))
    (ae_of_all _ hV₀) (ae_of_all _ fun _ => by unfold weakDetectorLoss; positivity)
    (by positivity) hP hQ (by positivity) hE hAb hDb hVb hLoss hFC

end YauGap.Recovery
