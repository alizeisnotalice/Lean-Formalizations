module

public import Gap.Angular.UniformSmoothComposition
public import Gap.Angular.UniformVolumeHOne
public import Gap.Moving.SharpHighCutoffApprox
public import Gap.Moving.ObstacleComparison
public import Gap.Endpoint.CommonSmoothBandCutoff

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology NNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The retained high cutoff has its genuine physical first jet. Its smooth
approximants keep the scalar bound one and the cutoff derivative is confined
to the exact high transition. The gradient bound is numerical. -/
theorem actual_single_high_cutoff_jet (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ x ∂weighted ρ, |weightedH2Value p q x| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ x ∂weighted ρ, max
      (obstacleY p h ε u x - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) x)
      (obstacleZ p h s ε u x - obstacleZ p h s ε q x) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    {L : ℝ≥0} (hL : LipschitzWith L Real.smoothTransition) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) t
    let H x := 1-sharpHighMovingCutoff s t v x
    let dH x := -gradS (sharpHighMovingCutoff s t v) x
    VolumeHOne H dH ∧
      (∀ δ > 0, ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, |g x| ≤ 1) ∧
        ∀ x, ‖x‖ = Real.sqrt n → |g x-H x| ≤ δ ∧ ‖gradS g x-dH x‖ ≤ δ) ∧
      (∀ x, ‖x‖ = Real.sqrt n → ‖dH x‖ ≤ (68*(L:ℝ)/Real.log 2)/Real.sqrt t) ∧
      (∀ x, ‖x‖ = Real.sqrt n → v x ∉ Icc (s/t^18) (2*(s/t^18)) → dH x = 0) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) t
  let m := s/t^18
  let H x := 1-sharpHighMovingCutoff s t v x
  let dH x := -gradS (sharpHighMovingCutoff s t v) x
  have hm : 0 < m := div_pos hs (pow_pos ht _)
  have ht₂ : t ≤ ε^2/32 := by linarith only [ht,htU]
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  have hv := (actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht ht₂
    (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1
  let f (z : ℝ) := risingCutoff (-2) (-1) z*(1-sharpHighScalarCutoff m z)
  have hf : ContDiff ℝ ∞ f := (risingCutoff_smooth _ _).mul (contDiff_const.sub (sharpHighScalarCutoff_smooth hm))
  have hfC : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (-2:ℝ)) (b := 2*m))
    intro z hz
    by_cases h₀ : z ≤ -2
    · unfold f
      rw [risingCutoff_zero (by norm_num : (-2:ℝ) < -1) h₀,zero_mul]
    · have h₁ : 2*m ≤ z := le_of_not_ge fun hz' ↦ hz ⟨le_of_not_ge h₀,hz'⟩
      unfold f
      rw [sharpHighScalarCutoff_high hm h₁,sub_self,mul_zero]
  have hfB (z : ℝ) : |f z| ≤ 1 := by
    have hR := sharpHighScalarCutoff_mem_Icc m z
    unfold f
    rw [abs_of_nonneg (mul_nonneg (risingCutoff_nonneg _ _ _) (sub_nonneg.mpr hR.2))]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hR.2) (risingCutoff_le_one _ _ _)).trans (sub_le_self _ hR.1)
  have hvp (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 < v x :=
    (actual_moving_log_scale hn p h hs hε hb hM u q hq hq₀ hu ht htU hx).1
  have hId (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : f (v x) = H x ∧
      deriv f (v x) • gradS v x = dH x := by
    have he : f =ᶠ[𝓝 (v x)] fun z ↦ 1-sharpHighScalarCutoff m z :=
      (lt_mem_nhds (show -1 < v x by linarith only [hvp x hx])).mono fun z hz ↦ by
        unfold f
        rw [risingCutoff_one (by norm_num : (-2:ℝ) < -1) hz.le,one_mul]
    have hDf := he.deriv_eq
    have hX := ((sharpHighScalarCutoff_smooth hm).differentiable (by simp) (v x)).hasDerivAt.const_sub (1:ℝ)
    have hCg := round_gradient_chain hv ((sharpHighScalarCutoff_smooth hm).differentiable (by simp))
    refine ⟨he.eq_of_nhds,?_⟩
    rw [hDf,hX.deriv]
    change (-deriv (sharpHighScalarCutoff m) (v x)) • gradS v x = -gradS (sharpHighScalarCutoff m ∘ v) x
    rw [hCg,neg_smul]
  have hApprox (δ : ℝ) (hδ : 0 < δ) := exists_uniform_round_jet_comp_approx
    (fun e he ↦ by
      obtain ⟨g,hg,hA⟩ := actual_scale_smooth_approx hn p h (b := b) hs hε hM u q hq hu ht ht₂ he
      exact ⟨g,hg,fun x hx ↦ ⟨(hA x hx).1,(hA x hx).2.1⟩⟩) hf hfC hfB hδ
  have hA (δ : ℝ) (hδ : 0 < δ) : ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, |g x| ≤ 1) ∧
      ∀ x, ‖x‖ = Real.sqrt n → |g x-H x| ≤ δ ∧ ‖gradS g x-dH x‖ ≤ δ := by
    obtain ⟨g,hg,hgB,hgA⟩ := hApprox δ hδ
    refine ⟨g,hg,hgB,fun x hx ↦ ?_⟩
    rw [← (hId x hx).1,← (hId x hx).2]
    exact hgA x hx
  refine ⟨volumeHOne_of_uniform_jet_approx (fun δ hδ ↦ ?_),hA,?_,?_⟩
  · obtain ⟨g,hg,_,hgA⟩ := hA δ hδ
    exact ⟨g,hg,fun x hx ↦ by rw [abs_sub_comm,norm_sub_rev]; exact hgA x hx⟩
  · intro x hx
    change ‖-gradS (sharpHighMovingCutoff s t v) x‖ ≤ _
    rw [norm_neg]
    exact actual_sharpHighMovingCutoff_grad hn p h hs hε hb hM u q hq hq₀ hu ht htU hL hx
  · intro x hx hOut
    change -gradS (sharpHighScalarCutoff m ∘ v) x = 0
    rw [round_gradient_chain hv ((sharpHighScalarCutoff_smooth hm).differentiable (by simp))]
    have hZero : deriv (sharpHighScalarCutoff m) (v x) = 0 := by
      by_cases hL : v x < m
      · exact ((hasDerivAt_const (v x) (0:ℝ)).congr_of_eventuallyEq
          ((gt_mem_nhds hL).mono fun _ hz ↦ sharpHighScalarCutoff_low hm hz.le)).deriv
      · have hR : 2*m < v x := lt_of_not_ge fun hR ↦ hOut ⟨le_of_not_gt hL,hR⟩
        exact ((hasDerivAt_const (v x) (1:ℝ)).congr_of_eventuallyEq
          ((lt_mem_nhds hR).mono fun _ hz ↦ sharpHighScalarCutoff_high hm hz.le)).deriv
    change -(deriv (sharpHighScalarCutoff m) (v x) • gradS v x) = 0

    rw [hZero,zero_smul,neg_zero]

end YauGap.Geometry
