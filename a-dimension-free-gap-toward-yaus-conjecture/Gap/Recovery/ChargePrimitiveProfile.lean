module

public import Gap.Recovery.ChargeAnnularGradient
public import Gap.Recovery.ActualTraceDetection
public import Gap.Recovery.VectorHeatAdjoint
public import Gap.Geometry.RoundScalarHeatGradientTime
public import Gap.Endpoint.WeakHeatPrimitiveBound

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace Topology Interval

variable {n : ℕ}

set_option maxHeartbeats 650000 in
/-- The actual gradient primitive has a smooth Poisson representative
with a single fixed potential for all times, including the zero endpoint. -/
theorem actual_charge_gradient_profile (hn : 0 < n) {F : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) :
    ∃ J : ℝ → Amb n → ℝ, (∀ r, ContDiff ℝ ∞ (J r)) ∧
      J 0 = 0 ∧
      (∀ r > 0, ∀ x, ‖x‖ = Real.sqrt n → J r x = Endpoint.roundHeatPrimitive n r F x) ∧
      Continuous (fun p : ℝ × Amb n => gradS (J p.1) p.2) ∧
      ∀ a b : ℝ, 0 < a → a ≤ b → ∀ x, ‖x‖ = Real.sqrt n →
        gradS (J b) x-gradS (J a) x =
          gradS (fun y => ∫ r in a..b, heatApply (kernel n) r F y) x := by
  let c := ∫ x,F x ∂round n
  let f := fun x => F x-c
  have hf : ContDiff ℝ ∞ f := hF.sub contDiff_const
  have hM : (∫ x,f x ∂round n) = 0 := by
    change (∫ x,F x-c ∂round n) = 0
    rw [integral_sub ((isotropic_round_stress hn).integrable hF.continuous) (integrable_const c),
      integral_const]
    simp [c,measureReal_def]
  obtain ⟨u,hu,huLap⟩ := smooth_poisson hn hf hM
  have hLap (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : lapS u x = c-F x := by
    have he := huLap x hx
    change -lapS u x = F x-c at he
    linarith only [he]
  let P := fun r : ℝ => scalarRotationHeat hn (Real.toNNReal r) u
  let J := fun r x => u x-(P r x-r*c)
  let D := fun r : ℝ => vectorRotationHeat hn (Real.toNNReal r) (gradS u)
  have hP (r : ℝ) : ContDiff ℝ ∞ (P r) := scalarRotationHeat_contDiff hn _ hu
  have hJ (r : ℝ) : ContDiff ℝ ∞ (J r) := hu.sub ((hP r).sub contDiff_const)
  have hGrad (r : ℝ) : gradS (J r) = gradS u-D r := by
    have h₁ : J r = u-(P r-fun _ => r*c) := rfl
    have hpc : ContDiff ℝ ∞ (P r-fun _ : Amb n => r*c) := (hP r).sub contDiff_const
    rw [h₁,round_gradient_sub hu hpc,round_gradient_sub (hP r) (contDiff_const (c := r*c))]
    have hZero : gradS (fun _ : Amb n => r*c) = 0 := by
      funext x
      simp [gradS,gradient]
    rw [hZero,sub_zero]
    exact congrArg (gradS u - ·) (funext (gradS_rotationHeat hn _ hu))
  refine ⟨J,hJ,?_,?_,?_,?_⟩
  · funext x
    simp only [J,P,Real.toNNReal_zero,scalarRotationHeat_zero_apply,zero_mul,sub_zero,sub_self,Pi.zero_apply]
  · intro r hr x hx
    rw [round_heat_primitive_charge hn hr hu hF.continuous hLap hx]
    simp only [J,P]
    ring
  · simp_rw [hGrad]
    exact ((contDiff_gradS hu).continuous.comp continuous_snd).sub
      (vectorRotationHeat_joint_continuous hn (contDiff_gradS hu).continuous)
  · intro a b ha hab x hx
    have hd' (r : ℝ) (hr : r ∈ uIcc a b) :
        HasDerivAt (fun v => gradS (heatApply (kernel n) v u) x)
          (-gradS (heatApply (kernel n) r F) x) r := by
      rw [uIcc_of_le hab] at hr
      have hr₀ := ha.trans_le hr.1
      have hh := gradS_roundHeatApply_derivative hn hu hr₀ hx
      let f₁ : Amb n → ℝ := fun _ => c
      let f₂ := f₁ - F
      have hL : ∀ y, ‖y‖ = Real.sqrt n →
          heatApply (kernel n) r (lapS u) y = c - heatApply (kernel n) r F y := by
        intro y hy
        calc
          _ = heatApply (kernel n) r f₂ y := by
            unfold heatApply
            simp only [ite_eq_right hr₀.ne']
            apply integral_congr_ae
            filter_upwards [round_support n] with z hz
            change kernel n r y z*lapS u z = kernel n r y z*f₂ z
            rw [hLap z hz]
            rfl
          _ = _ := by
            rw [round_heat_apply_sub_integrable hn hr₀ y (integrable_const c)
              ((isotropic_round_stress hn).integrable hF.continuous)]
            rw [round_heat_apply_const hn hr₀.le hy]
      have h₁ : ContDiff ℝ ∞ (heatApply (kernel n) r (lapS u)) :=
        (heat_solves hn (contDiff_lapS hu)).2.1 r hr₀
      have h₂ : ContDiff ℝ ∞ (heatApply (kernel n) r F) := (heat_solves hn hF).2.1 r hr₀
      rw [gradS_eqOn_round hn h₁ (contDiff_const.sub h₂) hL hx,
        show (fun y => c - heatApply (kernel n) r F y) = f₁-heatApply (kernel n) r F from rfl,
        round_gradient_sub contDiff_const h₂] at hh
      simpa only [f₁,gradS,gradient,fderiv_fun_const,map_zero,Pi.sub_apply,Pi.zero_apply,zero_sub] using hh
    have hInt : IntervalIntegrable (fun r => gradS (heatApply (kernel n) r F) x) volume a b := by
      have hC := round_annular_heat_gradient_continuous (b := b) hn ha hF.continuous
      let p : ℝ → Amb n × ℝ := fun r => (x,r)
      have hp : Continuous p := continuous_const.prodMk continuous_id
      have hpM : MapsTo p (Icc a b) (univ ×ˢ Icc a b) := fun r hr => ⟨mem_univ x,hr⟩
      have hh : ContinuousOn ((fun p : Amb n × ℝ => gradS (heatApply (kernel n) p.2 F) p.1) ∘ p)
          (Icc a b) := hC.comp hp.continuousOn hpM
      exact hh.intervalIntegrable_of_Icc hab
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hInt.neg
    rw [intervalIntegral.integral_neg] at hI
    rw [round_annular_heat_gradient hn ha hab hF,hGrad b,hGrad a,Pi.sub_apply,Pi.sub_apply]
    have he (r : ℝ) (hr : 0 < r) : D r x = gradS (heatApply (kernel n) r u) x :=
      (gradS_rotationHeat hn _ hu x).symm.trans (gradS_scalarRotationHeat_eq_heatApply hn hr hu hx)
    rw [he a ha,he b (ha.trans_le hab)]
    have hNeg := congrArg Neg.neg hI
    change -( -(∫ r in a..b, gradS (heatApply (kernel n) r F) x)) = _ at hNeg
    rw [neg_neg,neg_sub] at hNeg
    rw [hNeg]
    abel

end YauGap.Recovery
