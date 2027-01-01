module

public import Gap.Recovery.WeakLocalClippedBudget
public import Gap.Recovery.RecoveryClippedVolumeBracket

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance weakClippedVolumeBracketWeightedSFinite (ρ : Amb n → ℝ) : SFinite (weighted ρ) := by unfold weighted; infer_instance

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

set_option maxHeartbeats 1300000 in
/-- The actual two clipped volume costs follow from the local M.25 and
M.27 budgets and the same forward common weight used for the positive
potential. These are the hypotheses of the observation M.32 trace. -/
theorem weakClippedVolume_bracket_from_local (hn : 2 ≤ n)
    {A : Amb n → End n} (hPair : SmoothPair L.ρ A)
    {g : ι → ℝ → Amb n → ℝ} (J : L.WeakRecoveryJets (by omega) g)
    (V β : ι → ℝ → Amb n → ℝ) (dβ : ι → ℝ → Amb n → Amb n)
    (hG : ∀ i, Measurable (Function.uncurry (g i))) (hβm : ∀ i, Measurable (Function.uncurry (β i)))
    (hV : ∀ i, Measurable (Function.uncurry (V i))) (hdβ : ∀ i,Measurable (Function.uncurry (dβ i)))
    (hGB : ∀ i t, ∃ B,∀ x,‖x‖ = Real.sqrt n → L.ρ x*|g i t x| ≤ B)
    (hβ : ∀ i t,VolumeHOne (β i t) (dβ i t))
    (hb : ∀ i, ContDiff ℝ ∞ (L.b i)) {D B C h : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hC : 0 ≤ C) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hForward : L.ForwardChargeData g V D B)
    (hSupport : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,
      t ≤ 1 ∧ (∀ᵐ x ∂round n, 0 ≤ β i t x ∧ β i t x ≤ 1) ∧
      ∀ x, ‖x‖ = Real.sqrt n → 0 < β i t x → L.b i x = g i t x)
    (hLocal : recoveryBracket L.indices L.weight L.T (fun i t =>
      ENNReal.ofReal (L.localizedGradientCost β i t)) ≤ ENNReal.ofReal C)
    (hβCost : recoveryBracket L.indices L.weight L.T (fun i t =>
      ENNReal.ofReal (L.s*(∫ x,‖dβ i t x‖^2 ∂round n))) ≤ ENNReal.ofReal C)
    (hZ : recoveryBracket L.indices L.weight L.T (fun i t =>
      ENNReal.ofReal (L.detectorOriginal A β (i,t,1,()))) ≤ ENNReal.ofReal C)
    (hR : recoveryBracket L.indices L.weight L.T (fun i t =>
      ENNReal.ofReal (weakRemainderCost J A i t t)) ≤ ENNReal.ofReal C) :
    let hn₀ : 0 < n := by omega
    let D₀ := D*(3:ℝ)^(51/100 : ℝ)
    let C₀ := 20*C+(8*chargePotentialObservationConstant*(2:ℝ)^(51/100 : ℝ)+6)*D₀*B
    recoveryBracket L.indices L.weight L.T (weakClippedMassCost J β h) ≤ ENNReal.ofReal C₀ ∧
      recoveryBracket L.indices L.weight L.T (weakClippedEnergy J β dβ h) ≤
        ENNReal.ofReal ((8*(C+C₀))*(h^(-1/16 : ℝ))^2) := by
  let hn₀ : 0 < n := by omega
  let D₀ := D*(3:ℝ)^(51/100 : ℝ)
  let K := h^(-1/16 : ℝ)
  let F := fun i t => L.localizedGradientCost β i t
  let E := fun i t => L.s*(∫ x,‖dβ i t x‖^2 ∂round n)
  let Z := fun i t => L.detectorOriginal A β (i,t,1,())
  let R := fun i t => weakRemainderCost J A i t t
  let G := fun i t => ∫ x,g i t x^2/V i t x ∂weighted L.ρ
  let D₁ := (8*chargePotentialObservationConstant*(2:ℝ)^(51/100 : ℝ)+6)*D₀
  let P := fun i t => ENNReal.ofReal (8*(F i t)+6*(Z i t)+6*(R i t)+D₁*(G i t))
  let C₀ := 20*C+D₁*B
  have hK : 1 ≤ K := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh₁ (by norm_num)
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hKc : 0 ≤ chargePotentialObservationConstant := by unfold chargePotentialObservationConstant; positivity
  have hD₁ : 0 ≤ D₁ := by unfold D₁; positivity
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hFm (i : ι) : Measurable (F i) := L.localizedGradientCost_measurable β hβm i
  have hEm (i : ι) : Measurable (E i) :=
    ((hdβ i).norm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable.const_mul L.s
  have hZm (i : ι) : Measurable (Z i) := (L.detectorOriginal_measurable hPair hβm).comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hRm (i : ι) : Measurable (R i) := by
    have hM : Measurable (fun p : ℝ × ℝ => weakRemainderCost J A i p.1 p.2) :=
      weakRemainderCost_measurable J hPair hG i
    have hD : Measurable (fun t : ℝ => (t,t)) := measurable_id.prodMk measurable_id
    change Measurable ((fun p : ℝ × ℝ => weakRemainderCost J A i p.1 p.2) ∘ fun t => (t,t))
    exact hM.comp hD
  have hGm (i : ι) : Measurable (G i) :=
    (((hG i).pow_const (2:ℕ)).div (hV i)).stronglyMeasurable.integral_prod_right'.measurable
  have hF₀ (i : ι) (t : ℝ) : 0 ≤ F i t :=
    mul_nonneg L.scale_pos.le (integral_nonneg fun _ => sq_nonneg _)
  have hZ₀ (i : ι) (t : ℝ) : 0 ≤ Z i t :=
    mul_nonneg (inv_nonneg.mpr L.scale_pos.le) (integral_nonneg fun _ => (sq_nonneg _).trans (round_opNorm_sq_le_hsSq _))
  have hR₀ (i : ι) (t : ℝ) : 0 ≤ R i t :=
    mul_nonneg (inv_nonneg.mpr L.scale_pos.le) (integral_nonneg fun _ => (sq_nonneg _).trans (round_opNorm_sq_le_hsSq _))
  have hG₀ (i : ι) (t : ℝ) (hVt : 0 ≤ᵐ[weighted L.ρ] V i t) : 0 ≤ G i t :=
    integral_nonneg_of_ae (hVt.mono fun x hx => div_nonneg (sq_nonneg _) hx)
  have hGM (i : ι) (hi : i ∈ L.indices) : ∀ᵐ t ∂logTime L.T, 0 ≤ G i t :=
    (hForward.charge i hi).mono fun t ht => hG₀ i t ht.2.1
  have hPm (i : ι) : Measurable (P i) :=
    ((((hFm i).const_mul 8).add ((hZm i).const_mul 6)).add ((hRm i).const_mul 6) |>.add
      ((hGm i).const_mul D₁)).ennreal_ofReal
  have hPb : recoveryBracket L.indices L.weight L.T P ≤ ENNReal.ofReal C₀ := by
    let E₁ := fun i t => ENNReal.ofReal (8*F i t)
    let E₂ := fun i t => ENNReal.ofReal (6*Z i t)
    let E₃ := fun i t => ENNReal.ofReal (6*R i t)
    let E₄ := fun i t => ENNReal.ofReal (D₁*G i t)
    have hEq : recoveryBracket L.indices L.weight L.T P =
        recoveryBracket L.indices L.weight L.T (fun i t => E₁ i t+E₂ i t+E₃ i t+E₄ i t) := by
      apply le_antisymm <;> apply recoveryBracket_mono_ae <;> intro i hi <;>
        filter_upwards [hGM i hi] with t ht <;> unfold P E₁ E₂ E₃ E₄ <;>
        rw [ENNReal.ofReal_add (by positivity [hF₀ i t,hZ₀ i t,hR₀ i t]) (mul_nonneg hD₁ ht),
          ENNReal.ofReal_add (by positivity [hF₀ i t,hZ₀ i t]) (by positivity [hR₀ i t]),
          ENNReal.ofReal_add (by positivity [hF₀ i t]) (by positivity [hZ₀ i t])]
    rw [hEq,
      recoveryBracket_add _ _ _ (F := fun i t => E₁ i t+E₂ i t+E₃ i t) (G := E₄)
        (fun i _ => (((hFm i).const_mul 8).ennreal_ofReal.add ((hZm i).const_mul 6).ennreal_ofReal).add
          ((hRm i).const_mul 6).ennreal_ofReal),
      recoveryBracket_add _ _ _ (F := fun i t => E₁ i t+E₂ i t) (G := E₃)
        (fun i _ => ((hFm i).const_mul 8).ennreal_ofReal.add ((hZm i).const_mul 6).ennreal_ofReal),
      recoveryBracket_add _ _ _ (F := E₁) (G := E₂) (fun i _ => ((hFm i).const_mul 8).ennreal_ofReal)]
    simp only [E₁,E₂,E₃,E₄,ENNReal.ofReal_mul (show (0:ℝ) ≤ 8 by norm_num),
      ENNReal.ofReal_mul (show (0:ℝ) ≤ 6 by norm_num),ENNReal.ofReal_mul hD₁]
    rw [recoveryBracket_const_mul _ _ _ (F := fun i t => ENNReal.ofReal (F i t)) (fun i _ => (hFm i).ennreal_ofReal),
      recoveryBracket_const_mul _ _ _ (F := fun i t => ENNReal.ofReal (Z i t)) (fun i _ => (hZm i).ennreal_ofReal),
      recoveryBracket_const_mul _ _ _ (F := fun i t => ENNReal.ofReal (R i t)) (fun i _ => (hRm i).ennreal_ofReal),
      recoveryBracket_const_mul _ _ _ (F := fun i t => ENNReal.ofReal (G i t)) (fun i _ => (hGm i).ennreal_ofReal)]
    have hb₈ : (0:ℝ) ≤ 8 := by norm_num
    have hb₆ : (0:ℝ) ≤ 6 := by norm_num
    have hb₈C : 0 ≤ 8*C := mul_nonneg hb₈ hC
    have hb₆C : 0 ≤ 6*C := mul_nonneg hb₆ hC
    have hbDC : 0 ≤ D₁*B := mul_nonneg hD₁ hB
    calc
      _ ≤ ENNReal.ofReal 8*ENNReal.ofReal C+ENNReal.ofReal 6*ENNReal.ofReal C+
          ENNReal.ofReal 6*ENNReal.ofReal C+ENNReal.ofReal D₁*ENNReal.ofReal B :=
        add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hLocal bot_le) (mul_le_mul_of_nonneg_left hZ bot_le))
          (mul_le_mul_of_nonneg_left hR bot_le)) (mul_le_mul_of_nonneg_left hForward.budget bot_le)
      _ = _ := by
        rw [← ENNReal.ofReal_mul hb₈,← ENNReal.ofReal_mul hb₆,
          ← ENNReal.ofReal_mul hD₁,← ENNReal.ofReal_add hb₈C hb₆C,
          ← ENNReal.ofReal_add (add_nonneg hb₈C hb₆C) hb₆C,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg hb₈C hb₆C) hb₆C) hbDC]
        unfold C₀
        congr 1
        ring
  have hBoth (i : ι) (hi : i ∈ L.indices) : ∀ᵐ t ∂logTime L.T,
      weakClippedMassCost J β h i t ≤ P i t ∧
      weakClippedEnergy J β dβ h i t ≤ ENNReal.ofReal (8*K^2)*ENNReal.ofReal (E i t)+8*P i t := by
    filter_upwards [logTime_ae_pos L.T,hSupport i hi,hForward.charge i hi,hForward.source i hi] with t ht hs hVt hHeat
    obtain ⟨ht₁,hβt,hLocalt⟩ := hs
    obtain ⟨hVI,hVp,hV0,hRatio⟩ := hVt
    have hDLe : D ≤ D₀ := by
      unfold D₀
      exact le_mul_of_one_le_right hD (Real.one_le_rpow (by norm_num) (by norm_num))
    have hFull (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
        (∫ y,kernel n t y x ∂((weighted L.ρ).withDensity fun y => ENNReal.ofReal (V i t y))) ≤ D₀*L.s/t := by
      have hT := hHeat t ⟨ht,le_rfl⟩ x hx
      rw [div_self ht.ne',Real.one_rpow,mul_one] at hT
      have hSym : (∫ y,kernel n t y x ∂((weighted L.ρ).withDensity fun y => ENNReal.ofReal (V i t y))) =
          ∫ y,kernel n t x y ∂((weighted L.ρ).withDensity fun y => ENNReal.ofReal (V i t y)) := by simp_rw [kernel_symm t (x := x)]
      rw [hSym]
      exact hT.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDLe L.scale_pos.le) ht.le)
    have hSource (w : ℝ) (hw : w ∈ Ioc 0 t) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
        (∫ y,kernel n (w/3) y x ∂((weighted L.ρ).withDensity fun y => ENNReal.ofReal (V i t y))) ≤
          (D₀*L.s/t)*(w/t)^(-(51/100) : ℝ) := by
      have he := recovery_forward_density_short_fraction ((weighted L.ρ).withDensity fun y => ENNReal.ofReal (V i t y))
        L.scale_pos ht hD (u := 0) le_rfl (by norm_num) hw hx hHeat
      simpa only [zero_mul,zero_add,D₀,kernel_symm (w/3) (x := x)] using he
    have hXB : MeasurableSet {x | 0 < β i t x} :=
      measurableSet_lt measurable_const ((hβm i).comp (measurable_const.prodMk measurable_id))
    have hA : ∀ᵐ x ∂(round n).restrict {x | 0 < β i t x},L.b i x = g i t x := by
      filter_upwards [ae_restrict_mem hXB,ae_restrict_of_ae (round_support n)] with x hx hsx
      exact hLocalt x hsx hx
    obtain ⟨B₀,hB₀⟩ := hGB i t
    have hLoc := weak_local_clipped_volume_budgets hn J hPair i ht ht₁ hh hD₀ (hb i)
      ((hG i).comp (measurable_const.prodMk measurable_id)) hB₀
      ((hβm i).comp (measurable_const.prodMk measurable_id)) (hβ i t) hβt hA
      ((hV i).comp (measurable_const.prodMk measurable_id)) hVI hVp hV0 hRatio hSource hFull
    let C' := 8*F i t+(6*t)*(Z i t+R i t)+D₁*G i t
    have hC' : C' ≤ 8*F i t+6*Z i t+6*R i t+D₁*G i t := by
      have h := mul_le_mul_of_nonneg_right ht₁
        (show 0 ≤ 6*(Z i t+R i t) from mul_nonneg (by norm_num) (add_nonneg (hZ₀ i t) (hR₀ i t)))
      unfold C'
      nlinarith only [h]
    have hI : ENNReal.ofReal C' ≤ P i t := ENNReal.ofReal_le_ofReal hC'
    change weakClippedMassCost J β h i t ≤ _
      ∧ weakClippedEnergy J β dβ h i t ≤ _
    have hMass' := hLoc.1.trans hI
    refine ⟨hMass',?_⟩
    have hCC : 0 ≤ C' := by
      unfold C'
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hF₀ i t))
        (mul_nonneg (mul_nonneg (by norm_num) ht.le) (add_nonneg (hZ₀ i t) (hR₀ i t))))
        (mul_nonneg hD₁ (hG₀ i t hVp))
    have hE₀ : 0 ≤ E i t := mul_nonneg L.scale_pos.le (integral_nonneg fun _ => sq_nonneg _)
    have hLoc₂ : weakClippedEnergy J β dβ h i t ≤ ENNReal.ofReal (8*K^2*E i t+8*C') := by
      refine hLoc.2.trans_eq ?_
      congr 1
      change (8*K^2*L.s)*(∫ x,‖dβ i t x‖^2 ∂round n)+8*C' = _
      unfold E
      ring
    refine hLoc₂.trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity) hE₀) (mul_nonneg (by norm_num) hCC),
      ENNReal.ofReal_mul (show 0 ≤ 8*K^2 by positivity),ENNReal.ofReal_mul (p := (8:ℝ)) (q := C') (by norm_num),
      ENNReal.ofReal_ofNat]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hI bot_le) _
  constructor
  · exact (recoveryBracket_mono_ae _ _ _ (fun i hi => (hBoth i hi).mono fun _ h => h.1)).trans hPb
  · refine (recoveryBracket_mono_ae _ _ _ (fun i hi => (hBoth i hi).mono fun _ h => h.2)).trans ?_
    rw [recoveryBracket_add _ _ _ (F := fun i t => ENNReal.ofReal (8*K^2)*ENNReal.ofReal (E i t))
        (G := fun i t => 8*P i t) (fun i _ => (hEm i).ennreal_ofReal.const_mul _),
      recoveryBracket_const_mul _ _ _ (F := fun i t => ENNReal.ofReal (E i t)) (fun i _ => (hEm i).ennreal_ofReal),
      recoveryBracket_const_mul _ _ _ (F := P) (fun i _ => hPm i)]
    have h := add_le_add (mul_le_mul_of_nonneg_left hβCost (show 0 ≤ ENNReal.ofReal (8*K^2) from bot_le))
      (mul_le_mul_of_nonneg_left hPb (show (0:ℝ≥0∞) ≤ 8 from bot_le))
    refine h.trans ?_
    rw [← ENNReal.ofReal_ofNat (n := 8),← ENNReal.ofReal_mul (show 0 ≤ 8*K^2 by positivity),
      ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 8 by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change 8*K^2*C+8*C₀ ≤ (8*(C+C₀))*K^2
    have hK₂ : 1 ≤ K^2 := one_le_pow₀ hK
    have he := mul_le_mul_of_nonneg_right hK₂ (mul_nonneg (show (0:ℝ) ≤ 8 by norm_num) hC₀)
    nlinarith only [he]

end RecoveryGradientList

end YauGap.Recovery
