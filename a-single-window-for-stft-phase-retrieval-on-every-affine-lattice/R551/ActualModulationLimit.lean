module
public import R551.ActualSTFT
@[expose] public section
noncomputable section
namespace R551
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

def unitPhase (a : ℝ) : ℂ := Complex.exp ((a:ℂ)*Complex.I)

@[simp] theorem unitPhase_norm (a : ℝ) : ‖unitPhase a‖=1 := by
  simp [unitPhase,Complex.norm_exp]

theorem unitPhase_continuous : Continuous unitPhase := by
  unfold unitPhase
  fun_prop

theorem unitPhase_add (a b : ℝ) : unitPhase (a+b) = unitPhase a*unitPhase b := by
  simp [unitPhase,Complex.exp_add,add_mul]

theorem unitPhase_sub (a b : ℝ) : unitPhase (a-b) = unitPhase a*unitPhase (-b) := by
  rw [sub_eq_add_neg,unitPhase_add]

theorem angularModulation_eq_phase {d : ℕ} (ξ t : Space d) :
    angularModulation ξ t = unitPhase (-⟪ξ,t⟫) := by simp [angularModulation,unitPhase]

theorem angularModulation_add {d : ℕ} (a b t : Space d) :
    angularModulation (a+b) t = angularModulation a t*angularModulation b t := by
  simp only [angularModulation_eq_phase,inner_add_left,neg_add_rev,unitPhase_add]
  ring

theorem modulated_l1_difference {d : ℕ}
    (f : Space d → ℂ) (fmeas : AEStronglyMeasurable f volume)
    (A : ℕ → Space d → ℂ) (B : Space d → ℂ)
    (hmA : ∀ j, Continuous (A j)) (hmB : Continuous B)
    (σ : ℝ) (hm : exponentialMoment σ f)
    (hbound : ∀ᶠ j in atTop, ∀ t, ‖A j t‖≤Real.exp (σ*‖t‖))
    (hboundB : ∀ t, ‖B t‖≤Real.exp (σ*‖t‖))
    (hlim : ∀ t, Tendsto (fun j => A j t) atTop (𝓝 (B t)))
    (ξ : ℕ → Space d) :
    Tendsto (fun j => angularFourier (fun t => f t*A j t) (ξ j) -
      angularFourier (fun t => f t*B t) (ξ j)) atTop (𝓝 0) := by
  let F (j:ℕ) (t:Space d) := ‖f t*(A j t-B t)‖
  have hF : Tendsto (fun j => ∫ t, F j t) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (F:=F) (f:=fun _ : Space d => (0:ℝ)) (μ:=volume)
      (fun t => 2*(‖f t‖*Real.exp (σ*‖t‖)))
      (Eventually.of_forall fun j => (fmeas.mul ((hmA j).sub hmB).aestronglyMeasurable).norm)
      (hbound.mono fun j hj => ae_of_all _ fun t => by
        change ‖‖f t*(A j t-B t)‖‖ ≤ _
        rw [norm_norm,norm_mul]
        calc _ ≤ ‖f t‖*(‖A j t‖+‖B t‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (add_le_add (hj t) (hboundB t)) (norm_nonneg (f t))])
      (hm.const_mul 2)
      (ae_of_all _ fun t => by
        have ht := (tendsto_const_nhds.mul ((hlim t).sub tendsto_const_nhds) :
          Tendsto (fun j => f t*(A j t-B t)) atTop (𝓝 (f t*(B t-B t))))
        simpa [F] using ht.norm)
    simpa using h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [hbound] with j hj
  have ha : Integrable (fun t => f t*A j t*angularModulation (ξ j) t) := by
    apply Integrable.mono' hm
      ((fmeas.mul (hmA j).aestronglyMeasurable).mul (angularModulation_continuous _).aestronglyMeasurable)
    filter_upwards with t
    change ‖f t*A j t*angularModulation (ξ j) t‖≤_
    rw [norm_mul,norm_mul,angularModulation_norm,mul_one]
    exact mul_le_mul_of_nonneg_left (hj t) (norm_nonneg _)
  have hb : Integrable (fun t => f t*B t*angularModulation (ξ j) t) := by
    apply Integrable.mono' hm
      ((fmeas.mul hmB.aestronglyMeasurable).mul (angularModulation_continuous _).aestronglyMeasurable)
    filter_upwards with t
    change ‖f t*B t*angularModulation (ξ j) t‖≤_
    rw [norm_mul,norm_mul,angularModulation_norm,mul_one]
    exact mul_le_mul_of_nonneg_left (hboundB t) (norm_nonneg _)
  rw [angularFourier,angularFourier,←integral_sub ha hb]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards with t
  change ‖f t*A j t*angularModulation (ξ j) t -
    f t*B t*angularModulation (ξ j) t‖ = F j t
  rw [show f t*A j t*angularModulation (ξ j) t -
    f t*B t*angularModulation (ξ j) t =
      (f t*(A j t-B t))*angularModulation (ξ j) t by ring]
  simp [F,norm_mul,angularModulation_norm]

end R551
