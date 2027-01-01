module

public import Gap.Recovery.RoundHeatDensityApproximation

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter InnerProductSpace Geometry Selection Heat Moving
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- A smooth representative of the shifted square root on the
nonnegative half-line. -/
def shiftedPositiveRoot (ε u : ℝ) :=
  Real.smoothTransition ((u+3*ε/4)/(ε/2))*Real.sqrt (u+ε)

theorem shiftedPositiveRoot_eq {ε u : ℝ} (hε : 0 < ε) (hu : -ε/4 ≤ u) :
    shiftedPositiveRoot ε u = Real.sqrt (u+ε) := by
  have hS : 1 ≤ (u+3*ε/4)/(ε/2) := (le_div_iff₀ (by positivity)).2 (by linarith)
  simp [shiftedPositiveRoot,Real.smoothTransition.one_of_one_le hS]

theorem shiftedPositiveRoot_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (shiftedPositiveRoot ε) := by
  apply contDiff_iff_contDiffAt.2
  intro u
  by_cases h : u+ε = 0
  · apply (contDiff_const.contDiffAt : ContDiffAt ℝ ∞ (fun _ : ℝ => (0:ℝ)) u).congr_of_eventuallyEq
    filter_upwards [continuousAt_id.eventually_lt continuousAt_const (show u < -(3*ε/4) by linarith)] with v hv
    change v < -(3*ε/4) at hv
    rw [shiftedPositiveRoot,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : v+3*ε/4 ≤ 0) (by positivity)),zero_mul]
  have hN : ContDiff ℝ ∞ (fun v : ℝ => Real.smoothTransition ((v+3*ε/4)/(ε/2))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  exact hN.contDiffAt.mul ((contDiff_id.add contDiff_const).contDiffAt.sqrt h)

theorem shiftedPositiveRoot_deriv {ε u : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) :
    deriv (shiftedPositiveRoot ε) u = (2*Real.sqrt (u+ε))⁻¹ := by
  have he : shiftedPositiveRoot ε =ᶠ[𝓝 u] fun v => Real.sqrt (v+ε) := by
    filter_upwards [continuousAt_const.eventually_lt continuousAt_id (show -ε/4 < u by linarith)] with v hv
    exact shiftedPositiveRoot_eq hε hv.le
  rw [he.deriv_eq]
  have hd := ((Real.hasDerivAt_sqrt (show u+ε ≠ 0 by positivity)).comp u
    ((hasDerivAt_id u).add_const ε)).deriv
  change deriv (fun v => Real.sqrt (v+ε)) u = _ at hd
  simpa only [id_eq,mul_one,one_div] using hd

theorem shiftedPositiveRoot_approx {F : ℕ → Amb n → ℝ} {f : Amb n → ℝ}
    {df : Amb n → Amb n} {ε B : ℝ} (hε : 0 < ε) (_hB : 0 ≤ B)
    (hF : ∀ j, ContDiff ℝ ∞ (F j)) (hf : MemLp f 2 (round n))
    (hd : MemLp df 2 (round n))
    (hb : ∀ j, ∀ᵐ x ∂round n, F j x ∈ Icc 0 B) (hfb : ∀ᵐ x ∂round n, f x ∈ Icc 0 B)
    (hP : ∀ᵐ x ∂round n, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hD : Tendsto (fun j => ∫ x, ‖gradS (F j) x-df x‖^2 ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, ‖gradS (shiftedPositiveRoot ε ∘ F j) x-
      (2*Real.sqrt (f x+ε))⁻¹ • df x‖^2 ∂round n) atTop (𝓝 0) := by
  let Ψ := shiftedPositiveRoot ε
  have hΨ := shiftedPositiveRoot_smooth hε
  have hΨ' : Continuous (deriv Ψ) :=
    ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) Ψ by simpa using hΨ).deriv').continuous
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 B) hΨ'.continuousOn
  let C := max 0 M
  have hLim : ∀ᵐ x ∂round n, Tendsto (fun j => deriv Ψ (F j x)) atTop (𝓝 (deriv Ψ (f x))) :=
    hP.mono fun x hx => hΨ'.continuousAt.tendsto.comp hx
  have hQ := strongLTwo_smul_convergence
    (fun j => (hΨ'.comp (hF j).continuous).aestronglyMeasurable)
    (hΨ'.comp_aestronglyMeasurable hf.aestronglyMeasurable) (show 0 ≤ C from le_max_left _ _)
    (fun j => (hb j).mono fun x hx => by
      simpa only [Real.norm_eq_abs,C,Function.comp_apply] using (hM _ hx).trans (le_max_right _ _))
    (hfb.mono fun x hx => by simpa only [Real.norm_eq_abs,C,Function.comp_apply] using (hM _ hx).trans (le_max_right _ _))
    hLim (fun j => memLp_roundSupport (round_support n) (contDiff_gradS (hF j)).continuous) hd hD
  have hGrad (j : ℕ) : gradS (Ψ ∘ F j) = fun x => deriv Ψ (F j x) • gradS (F j) x :=
    round_gradient_chain ((hF j).differentiable (by simp)) (hΨ.differentiable (by simp))
  apply hQ.congr
  intro j
  rw [hGrad]
  apply integral_congr_ae
  filter_upwards [hfb] with x hx
  change ‖deriv Ψ (F j x) • gradS (F j) x-deriv Ψ (f x) • df x‖^2 =
    ‖deriv Ψ (F j x) • gradS (F j) x-(2*Real.sqrt (f x+ε))⁻¹ • df x‖^2
  rw [shiftedPositiveRoot_deriv hε hx.1]

end YauGap.Recovery
