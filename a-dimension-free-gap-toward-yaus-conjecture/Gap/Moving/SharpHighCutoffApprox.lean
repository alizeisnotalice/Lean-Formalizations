module

public import Gap.Moving.SharpHighCutoff
public import Gap.Moving.ActualScaleSmoothApprox
public import Gap.Moving.RoundChain

@[expose] public noncomputable section

open Filter Set MeasureTheory Metric
open scoped ContDiff Topology NNReal

namespace YauGap.Moving

open YauGap.Geometry

/-- The derivative vanishes off the exact transition interval. -/
theorem sharpHighScalarCutoff_deriv_support {m : ℝ} (hm : 0 < m) :
    HasCompactSupport (deriv (sharpHighScalarCutoff m)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := m) (b := 2*m))
  intro y hy
  by_contra h
  change ¬ (m ≤ y ∧ y ≤ 2*m) at h
  have h₀ : y < m ∨ 2*m < y := by
    by_cases hm' : m ≤ y
    · exact Or.inr (lt_of_not_ge (fun hz => h ⟨hm',hz⟩))
    · exact Or.inl (lt_of_not_ge hm')
  apply hy
  rcases h₀ with h₀|h₀
  · exact ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds h₀).mono fun _ hz => sharpHighScalarCutoff_low hm hz.le)).deriv
  · exact ((hasDerivAt_const y (1:ℝ)).congr_of_eventuallyEq
      ((lt_mem_nhds h₀).mono fun _ hz => sharpHighScalarCutoff_high hm hz.le)).deriv

/-- Composition with a smooth scalar function with bounded first and
second derivatives preserves uniform first-jet approximation. -/
theorem uniform_first_jet_approx_comp {n : ℕ} {v : Amb n → ℝ} (hv : Differentiable ℝ v)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport (deriv φ))
    (hApprox : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |v x-f x| ≤ δ ∧ ‖gradS v x-gradS f x‖ ≤ δ)
    {e : ℝ} (he : 0 < e) :
    ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, ‖x‖ = Real.sqrt n →
      |(φ ∘ v) x-g x| ≤ e ∧ ‖gradS (φ ∘ v) x-gradS g x‖ ≤ e := by
  have hφd : ContDiff ℝ ∞ (deriv φ) := (show ContDiff ℝ (∞+1) φ by simpa using hφ).deriv'
  obtain ⟨C₀,hC₀,hBound⟩ := exists_abs_bound_of_compact_support hφd.continuous hsupp
  obtain ⟨C₁,hC₁⟩ := hφd.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  let L₀ : ℝ≥0 := ⟨C₀,hC₀⟩
  have hL₀ : LipschitzWith L₀ φ := lipschitzWith_of_nnNorm_deriv_le (hφ.differentiable (by simp))
    (fun z => by exact_mod_cast (by simpa only [Real.norm_eq_abs] using hBound z :
      ‖deriv φ z‖ ≤ C₀))
  obtain ⟨g₀,hg₀,hA₀⟩ := hApprox 1 zero_lt_one
  obtain ⟨M,hM⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    (contDiff_gradS hg₀).continuous.continuousOn
  let G := max 0 M+1
  have hG : 0 ≤ G := by unfold G; positivity
  have hGrad (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖gradS v x‖ ≤ G := by
    have hx' : x ∈ sphere (0:Amb n) (Real.sqrt n) := by rwa [Metric.mem_sphere,dist_zero_right]
    have h := norm_le_norm_sub_add (gradS v x) (gradS g₀ x)
    exact h.trans ((add_le_add (hA₀ x hx).2 ((hM x hx').trans (le_max_right _ _))).trans_eq (by unfold G; ring))
  let K := 1+C₀+(C₁:ℝ)*G
  have hK : 0 < K := by unfold K; positivity
  let δ := e/K
  obtain ⟨f,hf,hδ⟩ := hApprox δ (div_pos he hK)
  refine ⟨φ ∘ f,hφ.comp hf,?_⟩
  intro x hx
  have he₀ : |φ (v x)-φ (f x)| ≤ C₀*δ := by
    have := hL₀.dist_le_mul (v x) (f x)
    rw [Real.dist_eq,Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hδ x hx).1 hC₀)
  have he₁ : |deriv φ (v x)-deriv φ (f x)| ≤ (C₁:ℝ)*δ := by
    have := hC₁.dist_le_mul (v x) (f x)
    rw [Real.dist_eq,Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hδ x hx).1 C₁.coe_nonneg)
  have hArea : ‖gradS (φ ∘ v) x-gradS (φ ∘ f) x‖ ≤ ((C₁:ℝ)*G+C₀)*δ := by
    rw [round_gradient_chain hv (hφ.differentiable (by simp)),
      round_gradient_chain (hf.differentiable (by simp)) (hφ.differentiable (by simp))]
    let a := deriv φ (v x)
    let b := deriv φ (f x)
    let X := gradS v x
    let Y := gradS f x
    change ‖a • X-b • Y‖ ≤ _
    rw [show a • X-b • Y = (a-b) • X+b • (X-Y) by rw [sub_smul,smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    refine (add_le_add
      (mul_le_mul he₁ (hGrad x hx) (norm_nonneg _) (by unfold δ; positivity))
      (mul_le_mul (hBound _) (hδ x hx).2 (norm_nonneg _) hC₀)).trans_eq (by ring)
  have hδ₀ : 0 ≤ δ := div_nonneg he.le hK.le
  have hKδ : K*δ = e := by unfold δ; field_simp
  have h₁ : C₀ ≤ K := by unfold K; have := mul_nonneg C₁.coe_nonneg hG; linarith only [this]
  have h₂ : (C₁:ℝ)*G+C₀ ≤ K := by unfold K; linarith
  exact ⟨he₀.trans ((mul_le_mul_of_nonneg_right h₁ hδ₀).trans_eq hKδ),
    hArea.trans ((mul_le_mul_of_nonneg_right h₂ hδ₀).trans_eq hKδ)⟩

/-- The genuine high cutoff has the smooth weak-test approximants needed
for the cutoff derivatives in the primitive comparison. -/
theorem actual_sharpHighMovingCutoff_approx {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) {e : ℝ} (he : 0 < e) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
    let χ := sharpHighMovingCutoff s t v
    ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, ‖x‖ = Real.sqrt n →
      |χ x-g x| ≤ e ∧ ‖gradS χ x-gradS g x‖ ≤ e := by
  obtain ⟨x₀,hx₀⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
    (Real.sqrt_nonneg _)
  rw [Metric.mem_sphere,dist_zero_right] at hx₀
  have hv := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx₀).2.2.1
  have hm : 0 < s/t^18 := div_pos hs (pow_pos ht _)
  apply uniform_first_jet_approx_comp hv (sharpHighScalarCutoff_smooth hm)
    (sharpHighScalarCutoff_deriv_support hm) _ he
  intro δ hδ
  obtain ⟨f,hf,hfA⟩ := actual_scale_smooth_approx hn p pair (b := b) hs hε hM u q hq hu ht htU hδ
  exact ⟨f,hf,fun x hx => ⟨(hfA x hx).1,(hfA x hx).2.1⟩⟩

end YauGap.Moving
