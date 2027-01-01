module

public import Gap.Selection.RoundRellich
public import Gap.Selection.WeightedGraphEnergy
public import YauGap.Harmonic.SpherePoincare

@[expose] public noncomputable section

open Filter MeasureTheory InnerProductSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Moving YauGap.Harmonic

variable {n : ℕ}

def lpOne {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] : Lp ℝ 2 μ :=
  Lp.const 2 μ 1

theorem lpOne_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] :
    lpOne μ =ᵐ[μ] fun _ => 1 := (memLp_const (μ := μ) (p := 2) (1 : ℝ)).coeFn_toLp

def lpMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] : Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (lpOne μ)

theorem lpMean_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (u : Lp ℝ 2 μ) (f : Ω → ℝ) (h : u =ᵐ[μ] f) :
    lpMean μ u = ∫ x, f x ∂μ := by
  change ⟪lpOne μ,u⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lpOne_ae μ,h] with x hx hx'
  change ⟪lpOne μ x,u x⟫_ℝ = f x
  rw [hx,hx']
  change f x * 1 = f x
  exact mul_one _

theorem lpMean_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] :
    lpMean μ (lpOne μ) = 1 := by
  rw [lpMean_ae_eq _ _ (lpOne_ae μ)]
  simp

private theorem fixed_round_poincare (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Amb n → ℝ, ContDiff ℝ ∞ f → (∫ x, f x ∂round n) = 0 →
      (∫ x, (f x)^2 ∂round n) ≤ C * ∫ x, ‖gradS f x‖^2 ∂round n := by
  obtain ⟨C, hC, hP⟩ := sphere_poincare n
  refine ⟨C*n, mul_pos hC (by exact_mod_cast hn), fun f hf hm => ?_⟩
  let M := (sphereVolume n).real univ
  have hM : 0 < M := Limit.sphereVolume_mass_pos n
  let g (x : Amb n) := f (Real.sqrt n • x)
  have hg : ContDiff ℝ ∞ g :=
    hf.comp (Real.sqrt n • ContinuousLinearMap.id ℝ (Amb n)).contDiff
  have hMean : (∫ x, g x ∂sphereVolume n) = 0 := by
    rw [YauGap.integral_round n f hf.continuous] at hm
    exact (mul_eq_zero.mp hm).resolve_left (inv_ne_zero hM.ne')
  have hBound := hP g hg hMean
  obtain ⟨hMass,hGrad⟩ := scaled_test_integrals hn f hf
  change (∫ x, (g x)^2 ∂sphereVolume n) ≤
    C * ∫ x, ‖YauGap.Geometry.roundGradient g x‖^2 ∂sphereVolume n at hBound
  rw [hMass,hGrad] at hBound
  apply le_of_mul_le_mul_left _ hM
  convert hBound using 1
  ring

private theorem gradS_sub_constant (f : Amb n → ℝ) (c : ℝ) :
    gradS (fun x => f x-c) = gradS f := by
  funext x
  simp only [gradS,gradient,fderiv_sub_const]

/-- A fixed-dimensional Poincaré estimate on the real closed round graph.
No uniform constant across dimensions is used to exclude the constant mode. -/
theorem round_graph_poincare (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : RoundDomain n,
      ‖roundH2Value u - lpMean (round n) (roundH2Value u) • lpOne (round n)‖^2 ≤
        C * ‖roundH2Gradient u‖^2 := by
  obtain ⟨C,hC,hP⟩ := fixed_round_poincare hn
  let value : RoundDomain n →L[ℝ] Lp ℝ 2 (round n) := roundH2Value
  let mean := lpMean (round n)
  let one := lpOne (round n)
  let S : Set (RoundDomain n) :=
    {u | ‖value u - mean (value u) • one‖^2 ≤ C*‖roundH2Gradient u‖^2}
  have hS : IsClosed S :=
    isClosed_le ((value.continuous.sub ((mean.continuous.comp value.continuous).smul
      continuous_const)).norm.pow 2) (roundH2Gradient.continuous.norm.pow 2 |>.const_mul C)
  refine ⟨C,hC,fun u => ?_⟩
  change u ∈ S
  apply (closure_minimal ?_ hS) (smoothRoundH2_denseRange (round_support n) u)
  rintro _ ⟨f,rfl⟩
  have hf := Limit.SmoothSphereTests.smooth f
  let v := smoothRoundH2 (round n) (round_support n) f.val hf
  let c := ∫ x, f.val x ∂round n
  let F := fun x => f.val x-c
  have hfV : value v =ᵐ[round n] f.val := (memLp_roundSupport (round_support n) hf.continuous).coeFn_toLp
  have hc : mean (value v) = c := lpMean_ae_eq _ _ hfV
  have hF : ContDiff ℝ ∞ F := hf.sub contDiff_const
  have hFmean : (∫ x, F x ∂round n) = 0 := by
    unfold F
    rw [integral_sub ((Geometry.isotropic_round_stress hn).integrable hf.continuous) (integrable_const _)]
    simp [c]
  have hFae : value v-c • one =ᵐ[round n] F := by
    filter_upwards [Lp.coeFn_sub (value v) (c • one), Lp.coeFn_smul c one, lpOne_ae (round n), hfV]
      with x hx hx₁ hx₂ hx₃
    change (value v-c • one) x = f.val x-c
    rw [hx]
    change value v x-(c • one) x = _
    rw [hx₁, hx₃]
    change f.val x-c*one x = _
    rw [show one x = 1 from hx₂, mul_one]
  have hDu : roundH2Gradient v =ᵐ[round n] gradS f.val :=
    (memLp_roundSupport (round_support n) (contDiff_roundGrad hf).continuous).coeFn_toLp
  change ‖value v - mean (value v) • one‖^2 ≤ C*‖roundH2Gradient v‖^2
  rw [hc, lp_norm_sq_eq_of_ae _ F hFae, lp_norm_sq_eq_of_ae _ (gradS f.val) hDu]
  simp only [Real.norm_eq_abs, sq_abs]
  have h := hP F hF hFmean
  rwa [gradS_sub_constant] at h

end YauGap.Selection
