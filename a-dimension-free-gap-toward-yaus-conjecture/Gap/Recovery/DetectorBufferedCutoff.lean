module

public import Gap.Recovery.RecoveryCutoffBracket
public import Gap.Recovery.ChargeDetectionBalance
public import Gap.Moving.ObstacleComparison

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Moving
open scoped ENNReal ContDiff Topology

variable {n : ℕ}

/-- A second fixed cutoff gives the detector a plateau around the
activated patch. Its transition stays inside the original cutoff. -/
def detectorBufferedCutoff (d : ℝ) (ψ : Amb n → ℝ) (x : Amb n) : ℝ :=
  Real.smoothTransition (4*ψ x-d)

theorem detectorBufferedCutoff_smooth (d : ℝ) {ψ : Amb n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (detectorBufferedCutoff d ψ) :=
  Real.smoothTransition.contDiff.comp (((contDiff_const (c := (4:ℝ))).mul hψ).sub contDiff_const)

theorem detectorBufferedCutoff_bounds (d : ℝ) (ψ : Amb n → ℝ) (x : Amb n) :
    0 ≤ detectorBufferedCutoff d ψ x ∧ detectorBufferedCutoff d ψ x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem detectorBufferedCutoff_one {d : ℝ} {ψ : Amb n → ℝ} {x : Amb n}
    (hx : 1 ≤ 4*ψ x-d) : detectorBufferedCutoff d ψ x = 1 :=
  Real.smoothTransition.one_of_one_le hx

theorem detectorBufferedCutoff_zero {d : ℝ} {ψ : Amb n → ℝ} {x : Amb n}
    (hx : 4*ψ x-d ≤ 0) : detectorBufferedCutoff d ψ x = 0 :=
  Real.smoothTransition.zero_of_nonpos hx

theorem detectorBufferedCutoff_witness {ψ : Amb n → ℝ} {x : Amb n}
    (hx : detectorBufferedCutoff 2 ψ x ≠ 1) : detectorBufferedCutoff 3 ψ x = 0 := by
  have hn : ¬1 ≤ 4*ψ x-2 := fun h => hx (detectorBufferedCutoff_one h)
  apply detectorBufferedCutoff_zero
  linarith only [lt_of_not_ge hn]

theorem detectorBufferedCutoff_gradient_uniform :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n (d : ℝ) {ψ : Amb n → ℝ}, ContDiff ℝ ∞ ψ →
      ∀ x, ‖gradS (detectorBufferedCutoff d ψ) x‖ ≤ K*‖gradS ψ x‖ := by
  obtain ⟨L,hL⟩ := smoothTransition_lipschitz
  refine ⟨4*(L:ℝ),by positivity,?_⟩
  intro n d ψ hψ x
  let F := fun r : ℝ => Real.smoothTransition (4*r-d)
  have hF : ContDiff ℝ ∞ F := Real.smoothTransition.contDiff.comp
    (((contDiff_const (c := (4:ℝ))).mul contDiff_id).sub contDiff_const)
  change ‖gradS (F ∘ ψ) x‖ ≤ _
  rw [gradS_comp_real hF hψ,norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hLin (r : ℝ) : HasDerivAt (fun v : ℝ => 4*v-d) 4 r := by
    simpa [sub_eq_add_neg,add_comm,mul_comm] using (((hasDerivAt_id r).const_mul (4:ℝ)).sub_const d)
  have hStep : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hD := ((hStep.differentiable (by simp) (4*ψ x-d)).hasDerivAt.comp (ψ x) (hLin (ψ x))).deriv
  change deriv F (ψ x) = _ at hD
  rw [hD,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hL) (by norm_num)

theorem detectorBufferedCutoff_gradient_zero {d : ℝ} {ψ : Amb n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {x : Amb n} (hx : 4*ψ x-d < 0) :
    gradS (detectorBufferedCutoff d ψ) x = 0 := by
  let F := fun r : ℝ => Real.smoothTransition (4*r-d)
  have hF : ContDiff ℝ ∞ F := Real.smoothTransition.contDiff.comp
    (((contDiff_const (c := (4:ℝ))).mul contDiff_id).sub contDiff_const)
  change gradS (F ∘ ψ) x = 0
  rw [gradS_comp_real hF hψ]
  have hE : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 (ψ x)] F := by
    have hu : ∀ᶠ y in 𝓝 (ψ x), 4*y-d < 0 :=
      (((continuous_id.const_mul (4:ℝ)).sub continuous_const).continuousAt).eventually (gt_mem_nhds hx)
    exact hu.mono fun y hy => (Real.smoothTransition.zero_of_nonpos hy.le).symm
  have hd := (hasDerivAt_const (ψ x) (0:ℝ)).congr_of_eventuallyEq hE.symm
  rw [hd.deriv,zero_smul]

/-- A detector that is exactly one on a plateau may use the scalar
heat displacement of the original cutoff to bound its missed mass.
This avoids asking that the original transition's equality set itself
have a quantitative heat-stability estimate. -/
theorem observed_buffered_detector_cutoff_mass_le (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {ψ : Amb n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hStart : ∀ᵐ y ∂μ, ψ y = 1)
    {D γ q : ℝ} (hD : 0 ≤ D) (hγ : γ < 1) (hq : 0 < q)
    (hDens : ∀ l > 0, l ≤ q → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n l y x ∂μ) ≤ D*l^(-γ)) :
    (heatObservationLaw μ q).real {x | detectorBufferedCutoff 2 ψ x ≠ 1} ≤
      (2+2/(1-(2:ℝ)^(-((1-γ)/2)))^2)*D*q^(1-γ)*
        (∫ x,‖gradS (detectorBufferedCutoff 3 ψ) x‖^2 ∂round n) := by
  apply observed_cutoff_disagreement_mass_le hn μ hμ (detectorBufferedCutoff_smooth 3 hψ) _ _
    hD hγ hq hDens
  · filter_upwards [hStart] with y hy
    exact detectorBufferedCutoff_one (by rw [hy]; norm_num)
  · exact fun x _ hx => detectorBufferedCutoff_witness (x := x) hx

end YauGap.Recovery
