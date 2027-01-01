module

public import Gap.Endpoint.CommonLogDisplacement
public import Gap.Moving.SharpHighCutoffApprox
public import Gap.Moving.CutoffTransitionBound
public import Gap.Angular.UniformVolumeHOne

/-! # The actual common high cutoff on the physical weak first-order graph -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint YauGap.Moving
open scoped ContDiff Topology InnerProductSpace NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem actual_common_high_cutoff_jet (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ S.U) :
    let v := S.scale t
    let χ := sharpHighMovingCutoff s t v
    let H x := 1-χ x
    let dH x := -gradS χ x
    VolumeHOne H dH ∧
      (∀ e > 0, ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧
        ∀ x, ‖x‖ = Real.sqrt n → |H x-g x| ≤ e ∧ ‖dH x-gradS g x‖ ≤ e) ∧
      (∀ x, ‖x‖ = Real.sqrt n → v x/s < (t^18)⁻¹ → dH x = 0) := by
  let v := S.scale t
  let m := s/t^18
  let χ := sharpHighMovingCutoff s t v
  let H x := 1-χ x
  let dH x := -gradS χ x
  have hm : 0 < m := div_pos hs (pow_pos ht _)
  have ht₂ : t ≤ S.U := by linarith only [ht,htU]
  obtain ⟨x₀,hx₀⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  rw [Metric.mem_sphere,dist_zero_right] at hx₀
  have hv : Differentiable ℝ v := (S.spatial hs ht ht₂ hx₀).2.2.1
  let Φ z := 1-sharpHighScalarCutoff m z
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_const.sub (sharpHighScalarCutoff_smooth hm)
  have hDer (z : ℝ) : deriv Φ z = -deriv (sharpHighScalarCutoff m) z :=
    (((sharpHighScalarCutoff_smooth hm).differentiable (by simp) z).hasDerivAt.const_sub (1:ℝ)).deriv
  have hComp : HasCompactSupport (deriv Φ) := by
    rw [show deriv Φ = -(deriv (sharpHighScalarCutoff m)) from funext hDer]
    exact (sharpHighScalarCutoff_deriv_support hm).neg
  have hDiff x : gradS (Φ ∘ v) x = dH x := by
    rw [round_gradient_chain hv (hΦ.differentiable (by simp))]
    change deriv Φ (v x) • gradS v x = dH x
    rw [hDer]
    change (-deriv (sharpHighScalarCutoff m) (v x)) • gradS v x =
      -gradS (sharpHighScalarCutoff m ∘ v) x
    rw [round_gradient_chain hv ((sharpHighScalarCutoff_smooth hm).differentiable (by simp)),neg_smul]
  have hA (e : ℝ) (he : 0 < e) : ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x, ‖x‖ = Real.sqrt n → |H x-g x| ≤ e ∧ ‖dH x-gradS g x‖ ≤ e := by
    obtain ⟨g,hg,hgA⟩ := uniform_first_jet_approx_comp hv hΦ hComp
      (fun δ hδ => by
        obtain ⟨f,hf,hfA⟩ := S.smooth_approx hs ht ht₂ hδ
        exact ⟨f,hf,fun x hx => ⟨(hfA x hx).1,(hfA x hx).2.1⟩⟩) he
    refine ⟨g,hg,fun x hx => ?_⟩
    rw [← hDiff x]
    exact hgA x hx
  refine ⟨volumeHOne_of_uniform_jet_approx hA,hA,?_⟩
  intro x _ hLow
  change -gradS (sharpHighMovingCutoff s t v) x = 0
  rw [sharpHighMovingCutoff_grad_zero_low hs ht hv.continuous.continuousAt hLow,neg_zero]

theorem actual_common_high_cutoff_gradient (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ S.U)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := S.scale t
    ‖gradS (sharpHighMovingCutoff s t v) x‖ ≤ (68*(D:ℝ)/Real.log 2)/Real.sqrt t := by
  let v := S.scale t
  let m := s/t^18
  let g := fun y => (Real.log (v y)-Real.log m)/Real.log 2
  let F := Real.smoothTransition ∘ g
  have hm : 0 < m := div_pos hs (pow_pos ht _)
  have hlog := S.log_spatial_rates hs ht htU hx
  have hV := (S.spatial hs ht (by linarith only [ht,htU]) hx).2.2.1
  have hF : sharpHighMovingCutoff s t v =ᶠ[𝓝 x] F := by
    filter_upwards [hV.continuous.continuousAt.eventually (lt_mem_nhds hlog.1)] with y hy
    change (if 0 < v y then Real.smoothTransition (Real.log (v y/m)/Real.log 2) else 0) = _
    rw [ite_eq_left hy, Real.log_div hy.ne' hm.ne']
    rfl
  have hL : DifferentiableAt ℝ (Real.log ∘ v) x :=
    ((hV x).log hlog.1.ne')
  have hg : HasFDerivAt g ((Real.log 2)⁻¹ • fderiv ℝ (Real.log ∘ v) x) x := by
    have hd := (hL.hasFDerivAt.sub_const (Real.log m)).const_smul (Real.log 2)⁻¹
    have he : g = (Real.log 2)⁻¹ • (fun y => (Real.log ∘ v) y-Real.log m) := by
      funext y
      change (Real.log (v y)-Real.log m)/Real.log 2 = (Real.log 2)⁻¹*(Real.log (v y)-Real.log m)
      ring
    rw [he]
    exact hd
  have hS : DifferentiableAt ℝ Real.smoothTransition (g x) :=
    (show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff).differentiable one_ne_zero _
  have hD' := (hS.hasDerivAt.comp_hasFDerivAt x hg).congr_of_eventuallyEq hF
  have hEq : gradS (sharpHighMovingCutoff s t v) x =
      (deriv Real.smoothTransition (g x)*(Real.log 2)⁻¹) • gradS (Real.log ∘ v) x := by
    unfold gradS gradient
    rw [hD'.fderiv,smul_smul,map_smul,map_smul]
  change ‖gradS (sharpHighMovingCutoff s t v) x‖ ≤ _
  rw [hEq,norm_smul,norm_mul,Real.norm_eq_abs (deriv _ _),Real.norm_eq_abs ((Real.log 2)⁻¹),abs_of_nonneg (inv_nonneg.mpr (Real.log_pos (by norm_num)).le)]
  have hB : |deriv Real.smoothTransition (g x)| ≤ D := by
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := g x) hD
  have hL₁ := mul_le_mul_of_nonneg_right hB (inv_nonneg.mpr (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
  exact (mul_le_mul hL₁ hlog.2.2.1 (norm_nonneg _) (by positivity)).trans_eq (by ring)

end YauGap.Geometry
