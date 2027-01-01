module
public import Gap.Core.Entropy.Positive
public import Gap.Endpoint.ActualRoundHeatMaps
public import Gap.Selection.SmoothEndpointSelection

/-! # Uniform invertibility at each fixed dimension, solely for smooth solvability -/

@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

theorem floor_of_positive (k : Amb n → Amb n → ℝ)
    (hc : Continuous (Function.uncurry k)) (hp : ∀ x ∈ shell n, ∀ y ∈ shell n, 0 < k x y) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ shell n, ∀ y ∈ shell n, a ≤ k x y := by
  have hs : (shell n).Nonempty := (round_support n).exists
  obtain ⟨z,hz,hz'⟩ := ((compact_shell n).prod (compact_shell n)).exists_isMinOn
    (hs.prod hs) hc.continuousOn
  exact ⟨k z.1 z.2,hp z.1 hz.1 z.2 hz.2,fun x hx y hy =>
    hz' (show (x,y) ∈ shell n ×ˢ shell n from ⟨hx,hy⟩)⟩

theorem heat_floor (hn : 0 < n) : ∃ a : ℝ, 0 < a ∧
    ∀ x ∈ shell n, ∀ y ∈ shell n, a ≤ kernel n 1 x y :=
  floor_of_positive (kernel n 1) (kernel_smooth hn zero_lt_one).continuous
    (fun x hx y hy => (actual_heat_kernel hn).2.1 1 zero_lt_one x y hx hy |>.1)

theorem heat_centered {a C : ℝ} (hn : 0 < n)
    {f : Amb n → ℝ} (hf : Continuous f) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hK : ∀ y ∈ shell n, a ≤ kernel n 1 x y)
    (hC : ∀ y ∈ shell n, |f y - ∫ z, f z ∂round n| ≤ C) :
    |heatApply (kernel n) 1 f x - ∫ z, f z ∂round n| ≤ (1-a)*C := by
  let m := ∫ z, f z ∂round n
  let K := kernel n 1 x
  have hk : Continuous K := (kernel_slice hn zero_lt_one x).continuous
  have hs := isotropic_round_stress hn
  have hm : ∫ y, K y ∂round n = 1 := kernel_mass hn zero_lt_one hx
  have hi : (∫ y, (K y-a)*(f y-m) ∂round n) =
      heatApply (kernel n) 1 f x - m := by
    have hc : Integrable (fun y => K y-a) (round n) := hs.integrable (hk.sub continuous_const)
    have hc1 : Integrable (fun y => (K y-a)*f y) (round n) :=
      hs.integrable ((hk.sub continuous_const).mul hf)
    have hc2 : Integrable (fun y => K y*f y) (round n) := hs.integrable (hk.mul hf)
    simp only [mul_sub]
    rw [integral_sub hc1 (hc.mul_const m),integral_mul_const,
      integral_sub (hs.integrable hk) (integrable_const a),hm]
    simp only [sub_mul]
    rw [integral_sub hc2 ((hs.integrable hf).const_mul a),integral_const_mul,
      integral_const,probReal_univ,one_smul]
    rw [heatApply,ite_eq_right one_ne_zero]
    unfold m K
    ring
  change |heatApply (kernel n) 1 f x - m| ≤ _
  rw [← hi,← Real.norm_eq_abs]
  have hj : ∀ᵐ y ∂round n, ‖(K y-a)*(f y-m)‖ ≤ (K y-a)*C := by
    filter_upwards [round_support n] with y hy
    have hpos : 0 ≤ K y - a := sub_nonneg.mpr (hK y hy)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (hC y hy) hpos
  apply (norm_integral_le_of_norm_le (hs.integrable
    ((hk.sub continuous_const).mul continuous_const)) hj).trans
  change (∫ y, (K y-a)*C ∂round n) ≤ _
  rw [integral_mul_const,integral_sub (hs.integrable hk) (integrable_const a),hm,
    integral_const,probReal_univ,one_smul]

theorem heat_laplace_error (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {C : ℝ}
    (hC : ∀ z ∈ shell n, |lapS f z| ≤ C) :
    |heatApply (kernel n) 1 f x - f x| ≤ C := by
  rw [← round_heat_primitive_lapS hn zero_le_one hf hx,roundHeatPrimitive,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans
  · simp
  · intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs]
    exact Recovery.round_heatKernel_apply_abs_le (actual_heat_kernel hn)
      (Geometry.contDiff_lapS hf).continuous C hC ht.1.le hx

end YauGap.Poisson
