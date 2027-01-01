module

public import Gap.Endpoint.WeakCutoffLaplacian
public import Gap.Endpoint.PositivePrimitiveAlgebra

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

def weakProfile (u : RoundDomain n) (φ : ℝ → ℝ) (x : Amb n) : ℝ :=
  φ (roundH2Value u x)

def weakProfileGradient (u : RoundDomain n) (φ : ℝ → ℝ) (x : Amb n) : Amb n :=
  deriv φ (roundH2Value u x) • roundH2Gradient u x

def weakProfileLaplacian (u : RoundDomain n) (φ : ℝ → ℝ) (x : Amb n) : ℝ :=
  -roundComposedWeakLaplacian u φ x

/-- The weak counterpart of the positive product argument in (10.11).
The heat estimate accepts an integrable one-sided source. Both the
gradient and absolute Laplacian in the output are physical weak jets. -/
theorem weak_squared_cutoff_heat_budget (hn : 0 < n) (u : RoundDomain n)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ)
    {ζ : Amb n → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {t M G C : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hZ : ∀ᵐ x ∂round n, weakProfile u φ x ∈ Icc 0 M)
    (hζB : ∀ᵐ x ∂round n, ζ x ∈ Icc 0 1)
    (hJets : ∀ᵐ x ∂round n, 2*|lapS ζ x|+14*‖gradS ζ x‖^2 ≤ G/t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hSrc : positiveHeatPrimitive n t (fun y => 4*(ζ y)^2*weakProfile u φ y*
      max (-(weakProfileLaplacian u φ y)) 0) x ≤ ENNReal.ofReal C) :
    positiveHeatPrimitive n t (fun y => (ζ y)^2*‖weakProfileGradient u φ y‖^2+
      2*(ζ y)^2*weakProfile u φ y*|weakProfileLaplacian u φ y|) x ≤
      ENNReal.ofReal (M^2+C+M^2*G) := by
  let μ := round n
  let z := weakProfile u φ
  let dz := weakProfileGradient u φ
  let Lz := weakProfileLaplacian u φ
  let ψ y := (ζ y)^2*(z y)^2
  let Q y := (ζ y)^2*‖dz y‖^2+2*(ζ y)^2*z y*|Lz y|
  let P y := 4*(ζ y)^2*z y*max (-Lz y) 0
  let R y := P y+M^2*G/t
  let L y := 2*(ζ y)^2*z y*Lz y+2*(ζ y)^2*‖dz y‖^2+
    2*ζ y*(z y)^2*lapS ζ y+2*(z y)^2*‖gradS ζ y‖^2+8*ζ y*z y*⟪gradS ζ y,dz y⟫_ℝ
  have hzW : VolumeHOne z dz := roundVolumeHOne_capped_comp u hφ hφC
  have hzI : Integrable z μ := hzW.1.integrable (by norm_num)
  have hdzI : Integrable (fun y => ‖dz y‖^2) μ := hzW.2.1.integrable_norm_pow (p := 2) (by norm_num)
  have hLz : Integrable Lz μ := (composedWeakLaplacian_integrable u hφ hφC).neg
  have bounded_mul {f g : Amb n → ℝ} (hf : Integrable f μ)
      (hg : AEStronglyMeasurable g μ) {B : ℝ} (hB : ∀ᵐ y ∂μ, ‖g y‖ ≤ B) :
      Integrable (fun y => g y*f y) μ := hf.bdd_mul hg hB
  have smooth_mul {f g : Amb n → ℝ} (hf : Integrable f μ) (hg : Continuous g) :
      Integrable (fun y => g y*f y) μ := by
    obtain ⟨B,hB⟩ := norm_ae_bounded_round (round_support n) hg.continuousOn
    exact bounded_mul hf hg.aestronglyMeasurable hB
  have z_mul {f : Amb n → ℝ} (hf : Integrable f μ) : Integrable (fun y => z y*f y) μ :=
    bounded_mul hf hzI.aestronglyMeasurable (hZ.mono fun y hy => Real.norm_of_nonneg hy.1 ▸ hy.2)
  have hψ : Integrable ψ μ := by
    simpa only [ψ,pow_two,Pi.mul_apply] using smooth_mul (z_mul hzI) (hζ.continuous.mul hζ.continuous)
  have hMax : Integrable (fun y => max (-Lz y) 0) μ := by
    apply hLz.abs.mono'
      ((continuous_id.neg.max continuous_const).comp_aestronglyMeasurable hLz.aestronglyMeasurable)
    exact Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
  have hP : Integrable P μ := by
    apply (smooth_mul (z_mul hMax) ((hζ.continuous.pow 2).const_mul 4)).congr
    exact Eventually.of_forall fun _ => by simp only [Pi.pow_apply,Pi.mul_apply,P]; ring
  have hR : Integrable R μ := hP.add (integrable_const _)
  have hQ : Integrable Q μ := by
    apply ((smooth_mul hdzI (hζ.continuous.pow 2)).add
      (smooth_mul (z_mul hLz.abs) ((hζ.continuous.pow 2).const_mul 2))).congr
    exact Eventually.of_forall fun _ => by simp only [Pi.add_apply,Pi.pow_apply,Q]; ring
  have hCross : Integrable (fun y => ⟪gradS ζ y,dz y⟫_ℝ) μ := by
    let hg := memLp_roundSupport (round_support n) (contDiff_gradS hζ).continuous
    have hi := L2.integrable_inner (𝕜 := ℝ) (hg.toLp (gradS ζ)) (hzW.2.1.toLp dz)
    apply hi.congr
    filter_upwards [hg.coeFn_toLp,hzW.2.1.coeFn_toLp] with y hy hdy
    rw [hy,hdy]
  have hL : Integrable L μ := by
    suffices h₁ : Integrable (fun y => 2*(ζ y)^2*z y*Lz y) μ by
      refine (((h₁.add (smooth_mul hdzI ((hζ.continuous.pow 2).const_mul 2))).add ?_).add ?_).add ?_
      · have h := smooth_mul (z_mul hzI)
          ((hζ.continuous.const_mul 2).mul (Geometry.contDiff_lapS hζ).continuous)
        apply h.congr
        exact Eventually.of_forall fun _ => by simp only [Pi.pow_apply,Pi.mul_apply,P]; ring
      · have h := smooth_mul (z_mul hzI) ((contDiff_gradS hζ).continuous.norm.pow 2 |>.const_mul 2)
        apply h.congr
        exact Eventually.of_forall fun _ => by simp only [Pi.pow_apply,Pi.mul_apply,P]; ring
      · apply (smooth_mul (z_mul hCross) (hζ.continuous.const_mul 8)).congr
        exact Eventually.of_forall fun _ => by simp only [Pi.pow_apply,Pi.mul_apply,P]; ring
    apply (smooth_mul (z_mul hLz) ((hζ.continuous.pow 2).const_mul 2)).congr
    exact Eventually.of_forall fun _ => by simp only [Pi.pow_apply,Pi.mul_apply,P]; ring
  have hWeak (g : Amb n → ℝ) (hg : ContDiff ℝ ∞ g) :
      (∫ y, ψ y*lapS g y ∂μ) = ∫ y, L y*g y ∂μ :=
    weak_round_squared_cutoff_laplacian hn u hφ hφC hζ hg
  have hSub : Q ≤ᵐ[μ] L+R := by
    filter_upwards [hZ,hζB,hJets] with y hy hζy hJ
    have hs := weak_cutoff_abs_laplacian_pointwise (dz y) (gradS ζ y) hy.1 hζy.1 (rfl :
      L y = _)
    have hZ2 := pow_le_pow_left₀ hy.1 hy.2 2
    have hOne : 2*ζ y*(z y)^2*|lapS ζ y|+14*(z y)^2*‖gradS ζ y‖^2 ≤
        (z y)^2*(2*|lapS ζ y|+14*‖gradS ζ y‖^2) := by
      have hp := mul_le_mul_of_nonneg_right hζy.2 (show 0 ≤ 2*(z y)^2*|lapS ζ y| by positivity)
      nlinarith only [hp]
    have hTwo := (mul_le_mul_of_nonneg_left hJ (sq_nonneg (z y))).trans
      (mul_le_mul_of_nonneg_right hZ2 (div_nonneg hG ht.le))
    change Q y ≤ L y + (P y+M^2*G/t)
    change Q y ≤ L y+P y+2*ζ y*(z y)^2*|lapS ζ y|+14*(z y)^2*‖gradS ζ y‖^2 at hs
    rw [mul_div_assoc] 
    nlinarith only [hs,hOne,hTwo]
  have hψ₀ : ∀ᵐ y ∂μ, 0 ≤ ψ y := Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hψM : ψ ≤ᵐ[μ] (fun _ => M^2) := by
    filter_upwards [hZ,hζB] with y hy hζy
    exact (mul_le_of_le_one_left (sq_nonneg (z y)) (pow_le_one₀ hζy.1 hζy.2)).trans
      (pow_le_pow_left₀ hy.1 hy.2 2)
  have hQ₀ : ∀ᵐ y ∂μ, 0 ≤ Q y := hZ.mono fun y hy => by
    exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by positivity) hy.1) (abs_nonneg _))
  have hP₀ : ∀ᵐ y ∂μ, 0 ≤ P y := hZ.mono fun y hy => by
    exact mul_nonneg (mul_nonneg (by positivity) hy.1) (le_max_right _ _)
  have hR₀ : ∀ᵐ y ∂μ, 0 ≤ R y := hP₀.mono fun y hy => add_nonneg hy (by positivity)
  have hKR : positiveHeatPrimitive n t R x ≤ ENNReal.ofReal (C+M^2*G) := by
    change positiveHeatPrimitive n t (P + fun _ => M^2*G/t) x ≤ _
    rw [positiveHeatPrimitive_add hn hx hP (integrable_const _) hP₀ (Eventually.of_forall fun _ => by positivity),
      positiveHeatPrimitive_const hn ht hx (by positivity), ENNReal.ofReal_add hC (by positivity)]
    exact add_le_add hSrc le_rfl
  rw [add_assoc]
  exact round_heat_weak_absorption hn ht hψ hQ hR hL hψ₀ hψM hQ₀ hR₀ hSub hWeak hx
    (add_nonneg hC (by positivity)) hKR

end YauGap.Endpoint
