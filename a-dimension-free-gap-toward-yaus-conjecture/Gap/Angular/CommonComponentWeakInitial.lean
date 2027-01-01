module

public import Gap.Endpoint.CommonPhysicalDensity
public import Gap.Moving.WeakHeatInitial

open MeasureTheory Filter Set Metric InnerProductSpace YauGap.Heat YauGap.Recovery
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

/-- As positive time tends to zero, testing the moving density against
a smooth volume test detects the original weak obstacle measure. -/
theorem common_component_moving_density_weak_initial {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {ψ : Amb n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    let W := obstacleWeight b (weightedH2Value p u)
    let H := commonComponentMovingDensity hn p pair hε b u q
    Tendsto (fun l => ∫ x, H l x*ψ x ∂round n) (𝓝[>] (0:ℝ)) (𝓝 (∫ x, ψ x*W x ∂weighted ρ)) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let C := commonAuxiliaryCorrectionCoeff ε
  let W := obstacleWeight b (weightedH2Value p u)
  let Q := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q|
  let R := fun l => auxiliaryQuartic C l p (Q l)
  let H := commonComponentMovingDensity hn p pair hε b u q
  have hτ := pair.2.2.1.2.1
  have huM : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hWi := obstacleWeight_integrable p pair u b M huM
  have hqψ : ∀ᵐ y ∂τ, (|weightedH2Value p q| : Lp ℝ 2 τ) y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hq₁ hq₂
    exact hq₁.trans_le hq₂
  have hC : 0 ≤ C := by unfold C commonAuxiliaryCorrectionCoeff; positivity
  have hR (l : ℝ) (hl : 0 < l) : Integrable (R l) τ ∧ ∀ᵐ y ∂τ, |R l y| ≤ C*l^4*M^4 := by
    have hQ := intrinsicAuxiliaryGraph_le_const hn p pair (pow_pos hε 2) l M hqψ
    refine ⟨(obstacleWeight_integrable p pair (Q l) 0 M hQ).const_mul (C*l^4),?_⟩
    filter_upwards [hQ] with y hy
    have hz : 0 ≤ C*l^4 := by positivity
    change |C*l^4*(max (weightedH2Value p (Q l) y-0) 0)^4| ≤ _
    rw [sub_zero,abs_of_nonneg (mul_nonneg hz (pow_nonneg (le_max_right _ _) _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) (max_le hy hM) _) hz
  let S := sphere (0 : Amb n) (Real.sqrt n)
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    (hψ.continuous.continuousOn : ContinuousOn ψ S)
  have hψB (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |ψ x| ≤ B :=
    hB x (by simpa only [S,mem_sphere,dist_zero_right] using hx)
  have hHeatB (l : ℝ) (hl : 0 < l) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      |heatApply (kernel n) l ψ x| ≤ B :=
    round_heatKernel_apply_abs_le (actual_heat_kernel hn) hψ.continuous B hψB hl.le hx
  have hP0 (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      Tendsto (fun l => heatApply (kernel n) l ψ y) (𝓝[>] (0:ℝ)) (𝓝 (ψ y)) := by
    have h := initial_continuous hn hψ y
    have hmap : Tendsto (fun l : ℝ => (l,y)) (𝓝[>] (0:ℝ))
        (𝓝[Ici (0:ℝ) ×ˢ {z : Amb n | ‖z‖ = Real.sqrt n}] (0,y)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with l hl
        exact ⟨hl.le,hy⟩
    have hLim := h.tendsto.comp hmap
    change Tendsto (fun l => heatApply (kernel n) l ψ y) (𝓝[>] (0:ℝ))
      (𝓝 (heatApply (kernel n) 0 ψ y)) at hLim
    rwa [show heatApply (kernel n) 0 ψ y = ψ y by simp [heatApply]] at hLim
  have hMain : Tendsto (fun l => ∫ y, heatApply (kernel n) l ψ y*W y ∂τ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y, ψ y*W y ∂τ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => B*‖W y‖)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with l hl
      exact ((heat_solves hn hψ).2.1 l hl).continuous.aestronglyMeasurable.mul hWi.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with l hl
      filter_upwards [hτ] with y hy
      rw [norm_mul,Real.norm_eq_abs (heatApply (kernel n) l ψ y)]
      exact mul_le_mul_of_nonneg_right (hHeatB l hl y hy) (norm_nonneg _)
    · exact hWi.norm.const_mul B
    · exact hτ.mono fun y hy => (hP0 y hy).mul tendsto_const_nhds
  have hErr : Tendsto (fun l => ∫ y, heatApply (kernel n) l ψ y*R l y ∂τ)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hBound : Tendsto (fun l : ℝ => B*(C*l^4*M^4)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hCont : Continuous (fun l : ℝ => B*(C*l^4*M^4)) := by fun_prop
      have h := (hCont.continuousAt (x := (0:ℝ))).tendsto
      have hr := h.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
      simpa using hr
    apply squeeze_zero_norm' _ hBound
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with l hl
    have hbi : Integrable (fun y => heatApply (kernel n) l ψ y*R l y) τ :=
      (hR l hl).1.bdd_mul ((heat_solves hn hψ).2.1 l hl).continuous.aestronglyMeasurable
        (hτ.mono fun y hy => hHeatB l hl y hy)
    apply (norm_integral_le_integral_norm _).trans
    have hI : (∫ y, ‖heatApply (kernel n) l ψ y*R l y‖ ∂τ) ≤ ∫ _y, B*(C*l^4*M^4) ∂τ := by
      apply integral_mono_ae hbi.norm (integrable_const _)
      filter_upwards [hτ,(hR l hl).2] with y hy hz
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul (hHeatB l hl y hy) hz (abs_nonneg _)
        ((abs_nonneg _).trans (hHeatB l hl y hy))
    simpa only [integral_const,probReal_univ,one_smul] using hI
  have hOut := hMain.add hErr
  rw [add_zero] at hOut
  apply hOut.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with l hl
  have hSwap := round_stress_heat_test hn hτ hl (hWi.add (hR l hl).1) hψ.continuous
  change (∫ x, H l x*ψ x ∂round n) = _ at hSwap
  rw [hSwap]
  have hWb : Integrable (fun y => heatApply (kernel n) l ψ y*W y) τ :=
    hWi.bdd_mul ((heat_solves hn hψ).2.1 l hl).continuous.aestronglyMeasurable
      (hτ.mono fun y hy => hHeatB l hl y hy)
  have hRb : Integrable (fun y => heatApply (kernel n) l ψ y*R l y) τ :=
    (hR l hl).1.bdd_mul ((heat_solves hn hψ).2.1 l hl).continuous.aestronglyMeasurable
      (hτ.mono fun y hy => hHeatB l hl y hy)
  simp_rw [Pi.add_apply,mul_add]
  exact (integral_add hWb hRb).symm

end YauGap.Geometry
