module

public import Gap.Recovery.AnnulusTimeActual
public import Gap.Recovery.PerturbationCurrentExtraDual
public import Gap.Recovery.PotentialGradientHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval

variable {n : ℕ}

theorem round_scalar_heat_pair (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f g : Amb n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, heatApply (Heat.kernel n) t f x * g x ∂round n) =
      ∫ x, f x * heatApply (Heat.kernel n) t g x ∂round n := by
  let area := round n
  let J := fun p : Amb n × Amb n => Heat.kernel n t p.1 p.2 * f p.2 * g p.1
  have hj : Continuous J := (((kernel_smooth hn ht).continuous.mul (hf.comp continuous_snd)).mul
    (hg.comp continuous_fst))
  have hi : Integrable J (area.prod area) :=
    ((Smoothing.round_param n).prod (Smoothing.round_param n)).integrable hj
  have hSwap := integral_integral_swap (f := fun x y => J (x,y)) (μ := area) (ν := area) hi
  have hL (x : Amb n) : heatApply (Heat.kernel n) t f x * g x = ∫ y, J (x,y) ∂area := by
    rw [heatApply,ite_eq_right ht.ne',← integral_mul_const]
  have hR (y : Amb n) : f y * heatApply (Heat.kernel n) t g y = ∫ x, J (x,y) ∂area := by
    rw [heatApply,ite_eq_right ht.ne',← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp [J]
    rw [kernel_symm t x y]
    ring
  simp_rw [hL,hR]
  exact hSwap

theorem round_gradient_pair_sq {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ x, ⟪gradS f x, gradS g x⟫_ℝ ∂round n)^2 ≤
      (∫ x, ‖gradS f x‖^2 ∂round n)*(∫ x, ‖gradS g x‖^2 ∂round n) := by
  have hW := (contDiff_gradS hf).continuous
  have hY := (contDiff_gradS hg).continuous
  have h := weighted_positive_extra_pair_sq (round n) (round_support n)
    (V := fun _ => 1) (N := fun x => ‖gradS f x‖^2) (W := gradS f) (Y := gradS g)
    continuous_const (hW.norm.pow 2) hW hY (ae_of_all _ fun _ => zero_le_one)
    (ae_of_all _ fun _ => sq_nonneg _) (m := 1) (κ := 1) zero_le_one zero_le_one
    (ae_of_all _ fun _ => by rw [one_mul])
  simpa using h

/-- Two actual heat half-steps gain two derivatives in round L². -/
theorem round_laplacian_heat_sq_le (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, lapS (heatApply (Heat.kernel n) t f) x ^ 2 ∂round n) ≤
      (t^2)⁻¹*(∫ x, f x^2 ∂round n) := by
  let P := heatApply (Heat.kernel n)
  let u := P t f
  let v := lapS u
  let r := t/2
  have hr : 0 < r := half_pos ht
  have hu : ContDiff ℝ ∞ u := (heat_solves hn hf).2.1 t ht
  have hv : ContDiff ℝ ∞ v := contDiff_lapS hu
  have hpf : ContDiff ℝ ∞ (P r f) := (heat_solves hn hf).2.1 r hr
  have hpv : ContDiff ℝ ∞ (P r v) := (heat_solves hn hv).2.1 r hr
  have hEq (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : u x = P r (P r f) x := by
    simpa only [show r+r=t by dsimp [r]; ring] using
      round_heatKernel_semigroup_smooth hn (actual_heat_kernel hn) (joint_laplacian hn) hf hr hr hx
  have hLap : (∫ x,v x^2 ∂round n) =
      -(∫ x, ⟪gradS (P r f) x,gradS (P r v) x⟫_ℝ ∂round n) := by
    rw [round_green hn hpf hpv,neg_neg]
    have hI : (∫ x, P r v x * lapS (P r f) x ∂round n) =
        (∫ x, v x * P r (lapS (P r f)) x ∂round n) :=
      round_scalar_heat_pair hn hr hv.continuous (contDiff_lapS hpf).continuous
    rw [hI]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    have hc : P r (lapS (P r f)) x = lapS (P r (P r f)) x :=
      (round_heat_laplacian_commute hn hr hpf hx).symm
    rw [hc]
    have he := lapS_eqOn_round hn hu ((heat_solves hn hpf).2.1 r hr) hEq hx
    rw [← he]
    exact pow_two _
  have hCS := round_gradient_pair_sq hpf hpv
  have hF := round_heat_gradL2_smoothing hn hr hf
  have hV := round_heat_gradL2_smoothing hn hr hv
  rw [show 2*r = t by dsimp [r]; ring] at hF hV
  let X := ∫ x,v x^2 ∂round n
  let Y := ∫ x,f x^2 ∂round n
  have hX : 0 ≤ X := integral_nonneg fun _ => sq_nonneg _
  have hY : 0 ≤ Y := integral_nonneg fun _ => sq_nonneg _
  have hB : X^2 ≤ (t^2)⁻¹*Y*X := by
    have hXsq : X^2 = (∫ x, ⟪gradS (P r f) x,gradS (P r v) x⟫_ℝ ∂round n)^2 := by
      rw [show X = -(∫ x, ⟪gradS (P r f) x,gradS (P r v) x⟫_ℝ ∂round n) from hLap,neg_sq]
    calc
      _ = _ := hXsq
      _ ≤ _ := hCS
      _ ≤ (t⁻¹*Y)*(t⁻¹*X) :=
        mul_le_mul hF hV (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg (inv_nonneg.mpr ht.le) hY)
      _ = _ := by rw [← inv_pow]; ring
  change X ≤ (t^2)⁻¹*Y
  rcases hX.eq_or_lt with he | he
  · rw [← he]
    positivity
  · apply le_of_mul_le_mul_right _ he
    simpa only [pow_two] using hB

end YauGap.Recovery
