module

public import Gap.Moving.RoundChain
public import Gap.Moving.ScaleCutoff
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Geometry

private theorem heatCutoff_deriv : deriv heatCutoff = saturationSlope :=
  funext fun r => (hasDerivAt_heatCutoff r).deriv

theorem heatCutoff_smooth : ContDiff ℝ ∞ heatCutoff := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun r => (hasDerivAt_heatCutoff r).continuousAt)
  | succ n =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv,heatCutoff_deriv]
    exact ⟨fun r => (hasDerivAt_heatCutoff r).differentiableAt, by simp,
      saturationSlope_smooth.of_le (by simp)⟩

theorem saturationSlope_le_one (r : ℝ) : saturationSlope r ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem saturationSlope_antitone : Antitone saturationSlope := by
  intro x y hxy
  exact sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_right hxy _)) _

theorem saturationSlope_deriv_nonpos (r : ℝ) : deriv saturationSlope r ≤ 0 :=
  saturationSlope_antitone.deriv_nonpos

theorem saturationSlope_mul_le_heatCutoff {r : ℝ} (hr : 0 ≤ r) :
    saturationSlope r * r ≤ heatCutoff r := by
  unfold heatCutoff
  rw [← show (∫ _ in (0 : ℝ)..r, saturationSlope r) = saturationSlope r * r by simp; ring]
  apply intervalIntegral.integral_mono_on hr intervalIntegrable_const
    (saturationSlope_smooth.continuous.intervalIntegrable 0 r)
  exact fun t ht => saturationSlope_antitone ht.2

/-- The nonnegative remainder in the concave cutoff's tangent-line bound.
Its time derivative absorbs the cutoff's second spatial derivative exactly. -/
def cutoffRemainder (r : ℝ) : ℝ := heatCutoff r - saturationSlope r * r

theorem cutoffRemainder_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cutoffRemainder r :=
  sub_nonneg.mpr (saturationSlope_mul_le_heatCutoff hr)

theorem cutoffRemainder_le {r : ℝ} (hr : 0 ≤ r) : cutoffRemainder r ≤ heatCutoff r :=
  sub_le_self _ (mul_nonneg (saturationSlope_nonneg r) hr)

theorem hasDerivAt_cutoffRemainder (r : ℝ) :
    HasDerivAt cutoffRemainder (-deriv saturationSlope r * r) r := by
  unfold cutoffRemainder
  convert (hasDerivAt_heatCutoff r).sub
    (((saturationSlope_smooth.differentiable (by simp) r).hasDerivAt).mul (hasDerivAt_id r)) using 1
  · rfl
  · simp only [id_eq]
    ring

theorem scaled_cutoff_time_derivative {c w : ℝ → ℝ} {l d : ℝ}
    (hl : 0 < l) (hc : 0 < c l) (hcD : HasDerivAt c (-48*c l/l) l)
    (hwD : HasDerivAt w d l) :
    l * deriv (fun r => c r * heatCutoff (w r/c r)) l + 48*(c l*heatCutoff (w l/c l)) =
      saturationSlope (w l/c l) * (l*d+48*w l) ∧
    l * deriv (fun r => c r * cutoffRemainder (w r/c r)) l + 48*(c l*cutoffRemainder (w l/c l)) =
      (-deriv saturationSlope (w l/c l))*(w l/c l)*(l*d+48*w l) := by
  have hz := hwD.div hcD hc.ne'
  have prove (φ : ℝ → ℝ) (e : ℝ) (hp : HasDerivAt φ e (w l/c l)) :
      l * deriv (fun r => c r*φ (w r/c r)) l + 48*(c l*φ (w l/c l)) =
        e*(l*d+48*w l) := by
    have hd := (hcD.mul (hp.comp l hz)).deriv
    change deriv (fun r => c r * φ (w r/c r)) l = _ at hd
    rw [hd]
    simp only [Function.comp_apply,Pi.div_apply]
    field_simp [hl.ne',hc.ne']
    <;> ring
  refine ⟨prove _ _ (hasDerivAt_heatCutoff _), ?_⟩
  simpa only [neg_mul] using prove _ _ (hasDerivAt_cutoffRemainder _)

/-- Squared round gradient and Laplacian of a concavely saturated heat weight.
The second term is controlled by the logarithmic derivative of the remainder. -/
theorem spatial_saturation_bounds {n : ℕ} (hn : 0 < n) {w : Amb n → ℝ}
    (hw : ContDiff ℝ ∞ w) {l c E : ℝ} (hl : 0 < l) (hc : 0 < c)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hw₀ : 0 < w x) (hE : 0 ≤ E)
    (hgrad : l * (‖gradS w x‖^2 / w x) ≤ 32*E)
    (hlap : l * |lapS w x| ≤ E) :
    let r := w x/c
    let m := fun y => c*heatCutoff (w y/c)
    l * (‖gradS m x‖^2 / m x) ≤ 32*saturationSlope r*E ∧
      l * |lapS m x| ≤ saturationSlope r*E + 32*(-deriv saturationSlope r)*r*E := by
  dsimp only
  let r := w x/c
  let φ := fun y : ℝ => c * heatCutoff (y/c)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul (heatCutoff_smooth.comp (contDiff_id.div_const c))
  have hφ₁ (y : ℝ) : deriv φ y = saturationSlope (y/c) := by
    have hd := (((hasDerivAt_heatCutoff (y/c)).comp y ((hasDerivAt_id y).div_const c)).const_mul c).deriv
    change deriv φ y = _ at hd
    rw [hd]
    simp only [one_div]
    field_simp
  have hφ₂ : deriv (deriv φ) (w x) = deriv saturationSlope r / c := by
    rw [funext hφ₁]
    have hz := ((saturationSlope_smooth.differentiable (by simp) r).hasDerivAt).comp (w x)
      ((hasDerivAt_id (w x)).div_const c)
    simpa only [Function.comp_def,id_eq,div_eq_mul_inv,one_mul] using hz.deriv
  have hr : 0 < r := div_pos hw₀ hc
  have hθ : 0 < heatCutoff r := by
    by_cases h : r ≤ 1/2
    · rwa [heatCutoff_eq_id hr.le h]
    · have hle := heatCutoff_monotone (le_of_not_ge h)
      rw [heatCutoff_eq_id (by norm_num : (0 : ℝ) ≤ 1/2) le_rfl] at hle
      exact (by norm_num : (0 : ℝ) < 1/2).trans_le hle
  have hm : 0 < c*heatCutoff r := mul_pos hc hθ
  have hsr := saturationSlope_nonneg r
  have hslope := saturationSlope_mul_le_heatCutoff hr.le
  have hslope' : saturationSlope r * w x ≤ c * heatCutoff r := by
    have hm' := mul_le_mul_of_nonneg_left hslope hc.le
    have hrew : c * (saturationSlope r * r) = saturationSlope r * w x := by
      dsimp [r]
      field_simp
    rwa [hrew] at hm'
  constructor
  · change l * (‖gradS (φ ∘ w) x‖^2 / (c*heatCutoff r)) ≤ _
    rw [round_gradient_chain (hw.differentiable (by simp)) (hφ.differentiable (by simp))]
    change l * (‖deriv φ (w x) • gradS w x‖^2 / (c*heatCutoff r)) ≤ _
    rw [hφ₁,norm_smul,Real.norm_eq_abs,abs_of_nonneg hsr,mul_pow]
    have hratio : saturationSlope r * w x / (c*heatCutoff r) ≤ 1 :=
      (div_le_one hm).mpr hslope'
    have hprod := mul_le_mul_of_nonneg_left hratio
      (show 0 ≤ saturationSlope r * (l * (‖gradS w x‖^2 / w x)) by positivity)
    have hExpr : saturationSlope r * (l * (‖gradS w x‖^2 / w x)) *
        (saturationSlope r*w x/(c*heatCutoff r)) =
          l*(saturationSlope r^2 * ‖gradS w x‖^2/(c*heatCutoff r)) := by
      field_simp [hw₀.ne',hm.ne']
      <;> ring
    rw [hExpr,mul_one] at hprod
    exact hprod.trans (by have h := mul_le_mul_of_nonneg_left hgrad hsr; linarith only [h])
  · change l * |lapS (φ ∘ w) x| ≤ _
    rw [round_lap_chain hn hw hφ hx,hφ₁,hφ₂]
    have hs' := saturationSlope_deriv_nonpos r
    have hTri := mul_le_mul_of_nonneg_left (abs_add_le
      (saturationSlope r * lapS w x) ((deriv saturationSlope r/c)*‖gradS w x‖^2)) hl.le
    rw [abs_mul (saturationSlope r),abs_of_nonneg hsr,abs_mul (deriv saturationSlope r/c),
      abs_div,abs_of_nonneg hc.le,abs_of_nonpos hs',abs_of_nonneg (sq_nonneg (‖gradS w x‖))] at hTri
    have hOne := mul_le_mul_of_nonneg_left hlap hsr
    have hTwo := mul_le_mul_of_nonneg_left hgrad (mul_nonneg (neg_nonneg.mpr hs') hr.le)
    have hTwo' : l * ((-deriv saturationSlope r/c)*‖gradS w x‖^2) =
        (-deriv saturationSlope r*r) * (l * (‖gradS w x‖^2 / w x)) := by
      dsimp [r]
      field_simp [hw₀.ne',hc.ne']
    calc
      _ ≤ l*(saturationSlope r*|lapS w x| + (-deriv saturationSlope r/c)*‖gradS w x‖^2) := hTri
      _ ≤ _ := by
        rw [mul_add,hTwo']
        linarith only [hOne,hTwo]

end YauGap.Moving
