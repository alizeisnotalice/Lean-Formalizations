module

public import Gap.Moving.CentralPrimitiveSplit
public import Gap.Core.Heat.Initial
public import Gap.Moving.BandHeatPair

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection YauGap.Recovery

/-- The real heat pairing with an arbitrary integrable spherical source
and a continuous test, written against the actual round volume. -/
theorem round_stress_heat_test {n : ℕ} (hn : 0 < n)
    {τ : Measure (Amb n)} [IsFiniteMeasure τ] (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n)
    {l : ℝ} (hl : 0 < l) {f ψ : Amb n → ℝ} (hf : Integrable f τ) (hψ : Continuous ψ) :
    (∫ x, stressHeatApply τ f l x*ψ x ∂round n) =
      ∫ y, heatApply (kernel n) l ψ y*f y ∂τ := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  let K := fun p : Amb n × Amb n => kernel n l p.1 p.2*ψ p.1
  let F := fun p : Amb n × Amb n => K p*f p.2
  have hK : Continuous K := (kernel_smooth hn hl).continuous.mul (hψ.comp continuous_fst)
  have hSy : ∀ᵐ y ∂τ, y ∈ S := by simpa only [S,mem_sphere,dist_zero_right] using hτ
  have hSx : ∀ᵐ x ∂round n, x ∈ S := by simpa only [S,mem_sphere,dist_zero_right] using round_support n
  have hSxy : ∀ᵐ p ∂(round n).prod τ, p ∈ S ×ˢ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (isClosed_sphere.measurableSet.prod isClosed_sphere.measurableSet)).mpr
      (hSx.mono fun x hx => hSy.mono fun y hy => ⟨hx,hy⟩)
  have hC : IsCompact (S ×ˢ S) := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hFi : Integrable F ((round n).prod τ) := by
    obtain ⟨B,hB⟩ := hC.exists_bound_of_continuousOn hK.continuousOn
    have hB' : ∀ᵐ p ∂(round n).prod τ, ‖K p‖ ≤ B := hSxy.mono hB
    exact (hf.comp_snd (μ := round n)).bdd_mul hK.aestronglyMeasurable hB'
  have hswap := integral_integral_swap (f := fun x y => F (x,y)) hFi
  calc
    _ = ∫ x, (∫ y, F (x,y) ∂τ) ∂round n := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change (∫ y, kernel n l x y*f y ∂τ)*ψ x = _
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by dsimp only [F,K]; ring
    _ = ∫ y, (∫ x, F (x,y) ∂round n) ∂τ := hswap
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change (∫ x, F (x,y) ∂round n) = heatApply (kernel n) l ψ y*f y
        rw [heatApply,ite_eq_right hl.ne',← integral_mul_const]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by dsimp only [F,K]; rw [kernel_symm l x y]

/-- As positive time tends to zero, testing the moving density against
a smooth volume test detects the original weak obstacle measure. -/
theorem actual_moving_density_weak_initial {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {ψ : Amb n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    let W := obstacleWeight b (weightedH2Value p u)
    let H := actualMovingDensity hn p pair hε b u q
    Tendsto (fun l => ∫ x, H l x*ψ x ∂round n) (𝓝[>] (0:ℝ)) (𝓝 (∫ x, ψ x*W x ∂weighted ρ)) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let C := auxiliaryCorrectionCoeff ε
  let W := obstacleWeight b (weightedH2Value p u)
  let Q := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q|
  let R := fun l => auxiliaryQuartic C l p (Q l)
  let H := actualMovingDensity hn p pair hε b u q
  have hτ := pair.2.2.1.2.1
  have huM : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hWi := obstacleWeight_integrable p pair u b M huM
  have hqψ : ∀ᵐ y ∂τ, (|weightedH2Value p q| : Lp ℝ 2 τ) y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hq₁ hq₂
    exact hq₁.trans_le hq₂
  have hC : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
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

end YauGap.Moving
