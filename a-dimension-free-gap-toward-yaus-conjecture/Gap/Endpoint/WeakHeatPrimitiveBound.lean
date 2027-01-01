module

public import Gap.Endpoint.WeakHeatFTC

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter Set MeasureTheory Heat Selection
open scoped Topology ContDiff ENNReal

variable {n : ℕ}

theorem round_heat_kernel_mul_integrable (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (x : Amb n) {f : Amb n → ℝ} (hf : Integrable f (round n)) :
    Integrable (fun y => Heat.kernel n r x y * f y) (round n) := by
  have hK := (kernel_slice hn hr x).continuous
  obtain ⟨C, hC⟩ := Moving.norm_ae_bounded_round (round_support n) hK.continuousOn
  exact hf.bdd_mul hK.aestronglyMeasurable hC

theorem round_heat_apply_nonnegative_ae (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {f : Amb n → ℝ} (hf : ∀ᵐ y ∂round n, 0 ≤ f y) :
    0 ≤ heatApply (Heat.kernel n) r f x := by
  rw [heatApply, ite_eq_right hr.ne']
  exact integral_nonneg_of_ae (by
    filter_upwards [round_support n,hf] with y hy hf
    exact mul_nonneg (kernel_positive hn hr hx hy).le hf)

theorem round_heat_apply_mono_ae (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {f g : Amb n → ℝ}
    (hf : Integrable f (round n)) (hg : Integrable g (round n))
    (hle : f ≤ᵐ[round n] g) :
    heatApply (Heat.kernel n) r f x ≤ heatApply (Heat.kernel n) r g x := by
  simp only [heatApply, ite_eq_right hr.ne']
  refine integral_mono_ae (round_heat_kernel_mul_integrable hn hr x hf)
    (round_heat_kernel_mul_integrable hn hr x hg) ?_
  filter_upwards [round_support n,hle] with y hy hy'
  exact mul_le_mul_of_nonneg_left hy' (kernel_positive hn hr hx hy).le

theorem round_heat_apply_sub_integrable (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (x : Amb n) {f g : Amb n → ℝ} (hf : Integrable f (round n)) (hg : Integrable g (round n)) :
    heatApply (Heat.kernel n) r (f-g) x =
      heatApply (Heat.kernel n) r f x - heatApply (Heat.kernel n) r g x := by
  simp only [heatApply, ite_eq_right hr.ne', Pi.sub_apply, mul_sub]
  exact integral_sub (round_heat_kernel_mul_integrable hn hr x hf)
    (round_heat_kernel_mul_integrable hn hr x hg)

/-- If a bounded weak profile has distributional Laplacian (F−G)
with F and G nonnegative, an actual heat primitive bound for G gives
one for F. Starting at a positive lower time and increasing the time
interval removes the need for pointwise convergence at time zero. -/
theorem round_heat_weak_positive_primitive (hn : 0 < n) {t M C : ℝ} (ht : 0 < t)
    {ψ F G : Amb n → ℝ} (hψ : Integrable ψ (round n))
    (hF : Integrable F (round n)) (hG : Integrable G (round n))
    (hψ₀ : ∀ᵐ y ∂round n, 0 ≤ ψ y) (hψM : ∀ᵐ y ∂round n, ψ y ≤ M)
    (hF₀ : ∀ᵐ y ∂round n, 0 ≤ F y) (hG₀ : ∀ᵐ y ∂round n, 0 ≤ G y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hC : 0 ≤ C)
    (hWeak : ∀ g : Amb n → ℝ, ContDiff ℝ ∞ g →
      (∫ y, ψ y * lapS g y ∂round n) = ∫ y, (F y - G y) * g y ∂round n)
    (hKG : (∫⁻ r in Ioc 0 t, ENNReal.ofReal (heatApply (Heat.kernel n) r G x)) ≤ ENNReal.ofReal C) :
    (∫⁻ r in Ioc 0 t, ENNReal.ofReal (heatApply (Heat.kernel n) r F x)) ≤
      ENNReal.ofReal (M+C) := by
  let P (f : Amb n → ℝ) (r : ℝ) := heatApply (Heat.kernel n) r f x
  have hUpper : P ψ t ≤ M := by
    have h' := round_heat_apply_mono_ae hn ht hx hψ (integrable_const M) hψM
    exact h'.trans_eq (round_heat_apply_const hn ht.le hx M)
  have hil F (hF : Integrable F (round n)) {r : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
      IntervalIntegrable (P F) volume r t := by
    have hs : Icc r t ⊆ Ioi (0 : ℝ) := fun _ hy => hr.trans_le hy.1
    exact ((round_heat_apply_continuousOn_pos hn hF hx).mono hs).intervalIntegrable_of_Icc hrt
  have hTrunc {r : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
      (∫⁻ s in Ioc r t, ENNReal.ofReal (P F s)) ≤ ENNReal.ofReal (M+C) := by
    have hnG : 0 ≤ᵐ[volume.restrict (Ioc r t)] P G :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
        round_heat_apply_nonnegative_ae hn (hr.trans hs.1) hx hG₀
    have hnF : 0 ≤ᵐ[volume.restrict (Ioc r t)] P F :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
        round_heat_apply_nonnegative_ae hn (hr.trans hs.1) hx hF₀
    have hIG : (∫ s in Ioc r t, P G s) ≤ C := by
      have hs : Ioc r t ⊆ Ioc 0 t := fun _ hy => ⟨hr.trans hy.1, hy.2⟩
      have hT : (∫⁻ s in Ioc r t, ENNReal.ofReal (P G s)) ≤ ENNReal.ofReal C :=
        (lintegral_mono_set hs).trans hKG
      rw [← ofReal_integral_eq_lintegral_ofReal (hil G hG hr hrt).1 hnG] at hT
      exact (ENNReal.ofReal_le_ofReal_iff hC).mp hT
    have hdt := round_heat_weak_FTC hn hr hrt hψ (hF.sub hG) hx hWeak
    have heq : (∫ s in r..t, P (F-G) s) = ∫ s in r..t, P F s - P G s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hrt] at hs
      exact round_heat_apply_sub_integrable hn (hr.trans_le hs.1) x hF hG
    rw [heq, intervalIntegral.integral_sub (hil F hF hr hrt) (hil G hG hr hrt)] at hdt
    simp only [intervalIntegral.integral_of_le hrt] at hdt
    have hLower : 0 ≤ P ψ r := round_heat_apply_nonnegative_ae hn hr hx hψ₀
    have hIF : (∫ s in Ioc r t, P F s) ≤ M+C := by
      change (∫ s in Ioc r t, P F s) - (∫ s in Ioc r t, P G s) = P ψ t - P ψ r at hdt
      linarith only [hdt,hIG,hLower,hUpper]
    rw [← ofReal_integral_eq_lintegral_ofReal (hil F hF hr hrt).1 hnF]
    exact ENNReal.ofReal_le_ofReal hIF
  let r (j : ℕ) : ℝ := min t (1 / ((j : ℝ)+1))
  have hr (j : ℕ) : 0 < r j := lt_min ht (by positivity)
  have hrt (j : ℕ) : r j ≤ t := min_le_left _ _
  have hsets : (⋃ j, Ioc (r j) t) = Ioc 0 t := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨(hr j).trans hj.1,hj.2⟩
    · intro hy
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt hy.1
      exact ⟨j, (min_le_right _ _).trans_lt hj, hy.2⟩
  have hAnt : Antitone r := by
    intro i j hij
    apply min_le_min_left
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hDir : Directed (· ⊆ ·) (fun j => Ioc (r j) t) := by
    intro i j
    exact ⟨max i j, fun _ hy => ⟨(hAnt (le_max_left _ _)).trans_lt hy.1,hy.2⟩,
      fun _ hy => ⟨(hAnt (le_max_right _ _)).trans_lt hy.1,hy.2⟩⟩
  change (∫⁻ s in Ioc 0 t, ENNReal.ofReal (P F s)) ≤ _
  rw [← hsets, setLIntegral_iUnion_of_directed _ hDir]
  exact iSup_le fun j => hTrunc (hr j) (hrt j)

end YauGap.Endpoint
