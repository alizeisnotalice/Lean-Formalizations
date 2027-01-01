module

public import Gap.Recovery.WeightedAnnulusHeat
public import Gap.Recovery.AnnulusSourceDual

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval

variable {n : ℕ}

theorem annulus_residual_round_energy (hn : 0 < n) {l D : ℝ} (hl : 0 < l)
    (hD : 0 ≤ D) {R : Amb n → Amb n} (hR : ContDiff ℝ ∞ R)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪R x,x⟫_ℝ = 0)
    (hDual : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n R Y)^2 ≤ D*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n)) :
    let U := weightedAnnulusHeat n (l/4) (2*l) (annulusTimeWeight l) (divS R)
    (∫ x, l⁻¹*(U x)^2 + ‖gradS U x‖^2 ∂round n) ≤ 1360*D/l := by
  let a := l/4
  let b := 2*l
  let θ := annulusTimeWeight l
  let f := divS R
  let P := fun t => heatApply (Heat.kernel n) t f
  let U := weightedAnnulusHeat n a b θ f
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a,b]; linarith
  have hf : ContDiff ℝ ∞ f := contDiff_divS hR
  have hθ := annulusTimeWeight_smooth l
  have hU : ContDiff ℝ ∞ U := weightedAnnulusHeat_smooth hn ha hab.le hθ hf
  have hVal (r : ℝ) (hr : l/8 ≤ r) : (∫ x, (P r x)^2 ∂round n) ≤ 68*D/l^2 := by
    have hr₀ : 0 < r := (show 0 < l/8 by positivity).trans_le hr
    have h := round_heat_divergence_sq_le hn hr₀ hl hD hR hTan hDual
    have h₁ : (2*r)⁻¹ ≤ 4/l := by
      rw [show 4/l = (l/4)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (by linarith)
    have h₂ : (r^2)⁻¹ ≤ 64/l^2 := by
      rw [show 64/l^2 = ((l/8)^2)⁻¹ by field_simp <;> norm_num]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hr 2)
    change _ ≤ D*(l⁻¹*(2*r)⁻¹+(r^2)⁻¹) at h
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hl.le)) h₂) hD |>.trans_eq ?_)
    field_simp
    ring
  have hDer (t : ℝ) (ht : a ≤ t) : (∫ x, ‖gradS (P t) x‖^2 ∂round n) ≤ 272*D/l^3 := by
    let r := t/2
    have ht₀ : 0 < t := ha.trans_le ht
    have hr : 0 < r := half_pos ht₀
    have hr₀ : l/8 ≤ r := by dsimp [a] at ht; dsimp [r]; linarith
    have hP : ContDiff ℝ ∞ (P r) := (heat_solves hn hf).2.1 r hr
    have hEq (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
        P t x = heatApply (Heat.kernel n) r (P r) x := by
      simpa only [show r+r=t by dsimp [r]; ring] using round_heatKernel_semigroup_smooth
        hn (actual_heat_kernel hn) (joint_laplacian hn) hf hr hr hx
    have hLim := round_heat_gradL2_smoothing hn hr hP
    have he : (∫ x, ‖gradS (P t) x‖^2 ∂round n) =
        ∫ x, ‖gradS (heatApply (Heat.kernel n) r (P r)) x‖^2 ∂round n := by
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      rw [gradS_eqOn_round hn ((heat_solves hn hf).2.1 t ht₀)
        ((heat_solves hn hP).2.1 r hr) hEq hx]
    rw [he]
    have hI : (2*r)⁻¹ ≤ 4/l := by
      rw [show 4/l = (l/4)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (by linarith)
    refine hLim.trans ((mul_le_mul hI (hVal r hr₀) (integral_nonneg fun _ => sq_nonneg _)
      (by positivity)).trans_eq ?_)
    field_simp
    ring
  let g := fun (x : Amb n) (t : ℝ) => θ t * P t x
  let z := fun (x : Amb n) (t : ℝ) => θ t • gradS (P t) x
  have hGc : ContinuousOn (Function.uncurry g) ((univ : Set (Amb n)) ×ˢ Icc a b) :=
    ((hθ.continuous.comp continuous_snd).continuousOn.mul (actual_heat_spatial_jets_on hn ha hf.continuous).1)
  have hZc : ContinuousOn (Function.uncurry z) ((univ : Set (Amb n)) ×ˢ Icc a b) :=
    ((hθ.continuous.comp continuous_snd).continuousOn.smul
      (round_annular_heat_gradient_continuous hn ha hf.continuous))
  have hW (t : ℝ) : |θ t| ≤ 1 :=
    by rw [abs_of_nonneg (annulusTimeWeight_bound l t).1]; exact (annulusTimeWeight_bound l t).2
  have hg (t : ℝ) (ht : t ∈ Icc a b) : (∫ x, ‖g x t‖^2 ∂round n) ≤ 68*D/l^2 := by
    have he : l/8 ≤ t := by dsimp [a] at ht; linarith [ht.1]
    have hp := (heat_solves hn hf).2.1 t (ha.trans_le ht.1)
    refine (integral_mono (round_integrable_of_continuous ((hp.continuous.const_mul (θ t)).norm.pow 2))
      (round_integrable_of_continuous (hp.continuous.pow 2)) (fun x => ?_)).trans (hVal t he)
    change ‖θ t * P t x‖^2 ≤ _
    rw [Real.norm_eq_abs,abs_mul,mul_pow,sq_abs (P t x)]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa using pow_le_pow_left₀ (abs_nonneg (θ t)) (hW t) 2)
  have hz (t : ℝ) (ht : t ∈ Icc a b) : (∫ x, ‖z x t‖^2 ∂round n) ≤ 272*D/l^3 := by
    have hp := (contDiff_gradS ((heat_solves hn hf).2.1 t (ha.trans_le ht.1))).continuous
    refine (integral_mono (round_integrable_of_continuous ((hp.const_smul (θ t)).norm.pow 2))
      (round_integrable_of_continuous (hp.norm.pow 2)) (fun x => ?_)).trans (hDer t ht.1)
    change ‖θ t • gradS (P t) x‖^2 ≤ _
    rw [norm_smul,Real.norm_eq_abs,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hW t,abs_nonneg (θ t)])
  have hG := round_timeIntegral_sq_le hab hGc hg
  have hZ := round_timeIntegral_sq_le hab hZc hz
  have hG' : (∫ x, U x^2 ∂round n) ≤ 272*D := by
    simp only [Real.norm_eq_abs,sq_abs] at hG
    change _ ≤ _ at hG
    exact hG.trans (by dsimp [a,b]; ring_nf; field_simp; nlinarith)
  have hZ' : (∫ x, ‖gradS U x‖^2 ∂round n) ≤ 1088*D/l := by
    have he (x : Amb n) : gradS U x = ∫ t in a..b,z x t :=
      weightedAnnulusHeat_grad hn ha hab.le hθ.continuous hf x
    simp_rw [he]
    exact hZ.trans (by dsimp [a,b]; field_simp; nlinarith)
  change (∫ x, l⁻¹*(U x)^2 + ‖gradS U x‖^2 ∂round n) ≤ _
  have hI₁ : Integrable (fun x => l⁻¹*(U x)^2) (round n) :=
    (round_integrable_of_continuous (hU.continuous.pow 2)).const_mul l⁻¹
  have hI₂ : Integrable (fun x => ‖gradS U x‖^2) (round n) :=
    round_integrable_of_continuous ((contDiff_gradS hU).continuous.norm.pow 2)
  rw [integral_add hI₁ hI₂,integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hG' (inv_nonneg.mpr hl.le)) hZ').trans_eq (by ring)

end YauGap.Recovery
