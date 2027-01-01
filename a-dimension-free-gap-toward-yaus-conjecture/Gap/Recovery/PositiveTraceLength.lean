module

public import Gap.Recovery.SingleTimeTrace
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory InnerProductSpace Filter Metric Selection Moving Heat
open scoped InnerProductSpace ContDiff Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def regularizedLength {n : ℕ} (ε : ℝ) (Y : Amb n → F) (x : Amb n) : ℝ :=
  Real.sqrt (⟪Y x, Y x⟫_ℝ + ε)

theorem regularizedLength_smooth {n : ℕ} {ε : ℝ} (hε : 0 < ε) {Y : Amb n → F}
    (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (regularizedLength ε Y) := by
  apply ((ContDiff.inner ℝ hY hY).add contDiff_const).sqrt
  intro x
  exact (add_pos_of_nonneg_of_pos (real_inner_self_nonneg (x := Y x)) hε).ne'

theorem regularizedLength_sq {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (Y : Amb n → F) (x : Amb n) :
    regularizedLength ε Y x ^ 2 = ‖Y x‖ ^ 2 + ε := by
  rw [regularizedLength, real_inner_self_eq_norm_sq, Real.sq_sqrt (add_nonneg (sq_nonneg _) hε)]

theorem regularizedLength_gradS_bound {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {Y : Amb n → F} (hY : ContDiff ℝ ∞ Y) {x : Amb n} (C : Amb n →L[ℝ] F)
    (hMetric : ∀ v : Amb n, ⟪Y x, fderiv ℝ Y x (proj x v)⟫_ℝ = ⟪Y x, C v⟫_ℝ) :
    ‖gradS (regularizedLength ε Y) x‖ ≤ ‖C‖ := by
  let G := gradS (regularizedLength ε Y) x
  let L := regularizedLength ε Y x
  have hL : 0 < L := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (real_inner_self_nonneg (x := Y x)) hε)
  have hNorm : ‖Y x‖ ≤ L := by
    apply (sq_le_sq₀ (norm_nonneg _) hL.le).mp
    change ‖Y x‖ ^ 2 ≤ regularizedLength ε Y x ^ 2
    rw [regularizedLength_sq hε.le]
    linarith
  have hd : HasFDerivAt Y (fderiv ℝ Y x) x :=
    (hY.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hφ := ((hd.inner ℝ hd).add_const ε).sqrt
    (add_pos_of_nonneg_of_pos (real_inner_self_nonneg (x := Y x)) hε).ne'
  have hPair (v : Amb n) : ⟪G, v⟫_ℝ = ⟪Y x, C v⟫_ℝ / L := by
    change ⟪proj x (gradient (regularizedLength ε Y) x), v⟫_ℝ = _
    rw [Geometry.proj_inner_swap, inner_gradient_left]
    have hd' := congrArg (fun f : Amb n →L[ℝ] ℝ => f (proj x v)) hφ.fderiv
    change (fderiv ℝ (regularizedLength ε Y) x) (proj x v) = _ at hd'
    rw [hd']
    change 1 / (2 * L) * fderivInnerCLM ℝ (Y x, Y x)
      (fderiv ℝ Y x (proj x v), fderiv ℝ Y x (proj x v)) = _
    simp only [fderivInnerCLM_apply, hMetric]
    rw [real_inner_comm (Y x) (fderiv ℝ Y x (proj x v)), hMetric]
    change 1 / (2 * L) * (⟪Y x, C v⟫_ℝ + ⟪Y x, C v⟫_ℝ) = _
    field_simp
    ring
  have hCG : ⟪Y x, C G⟫_ℝ ≤ L * (‖C‖ * ‖G‖) := by
    calc
      _ ≤ ‖Y x‖ * ‖C G‖ := real_inner_le_norm _ _
      _ ≤ L * ‖C G‖ := mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (C.le_opNorm G) hL.le
  have hSq : ‖G‖^2 ≤ ‖C‖ * ‖G‖ := by
    rw [← real_inner_self_eq_norm_sq, hPair G, div_le_iff₀ hL]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hCG
  by_cases h0 : ‖G‖ = 0
  · rw [show ‖gradS (regularizedLength ε Y) x‖ = ‖G‖ from rfl, h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using hSq) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

set_option maxHeartbeats 400000 in
/-- Positive trace for a section with a metric covariant derivative. The
operator norm bound is valid in particular for the Hilbert norm of that
derivative. -/
theorem actual_round_positive_trace_length {n : ℕ} (hn : 0 < n)
    (f : Lp ℝ 2 (round n)) {Y : Amb n → F} (hY : ContDiff ℝ ∞ Y)
    (C : Amb n → Amb n →L[ℝ] F) (hC : Continuous C)
    (hMetric : ∀ x, ‖x‖ = Real.sqrt n → ∀ v : Amb n,
      ⟪Y x, fderiv ℝ Y x (proj x v)⟫_ℝ = ⟪Y x, C x v⟫_ℝ)
    {M l B : ℝ} (hM : 0 ≤ M) (hl : 0 < l) (hB : 0 ≤ B)
    (hF : ∀ᵐ y ∂round n, 0 ≤ f y ∧ f y ≤ M)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t f x) ≤ B) :
    (∫ x, f x * ‖Y x‖ ^ 2 ∂round n) ≤ B / (1 - Real.exp (-1)) *
      ∫ x, l⁻¹ * ‖Y x‖ ^ 2 + ‖C x‖ ^ 2 ∂round n := by
  let q := B / (1 - Real.exp (-1))
  let a := l⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr hl.le
  have hq : 0 ≤ q := div_nonneg hB
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
  have hA : Integrable (fun x => f x * ‖Y x‖ ^ 2) (round n) := by
    have hInt := integrable_smul_of_continuousOn_compact_support
      (isCompact_sphere (0 : Amb n) (Real.sqrt n))
      ((round_support n).mono fun x hx => by simpa only [mem_sphere, dist_zero_right] using hx)
      (hY.continuous.norm.pow 2).continuousOn ((Lp.memLp f).integrable (by norm_num))
    simpa only [smul_eq_mul, Pi.pow_apply] using hInt
  have hBase : Integrable (fun x => a * ‖Y x‖ ^ 2 + ‖C x‖ ^ 2) (round n) :=
    round_integrable_of_continuous ((hY.continuous.norm.pow 2).const_mul a |>.add (hC.norm.pow 2))
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / (q*a + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  let y := regularizedLength ε Y
  have hy := regularizedLength_smooth hε hY
  have hA' : Integrable (fun x => f x * y x ^ 2) (round n) := by
    have hInt := integrable_smul_of_continuousOn_compact_support
      (isCompact_sphere (0 : Amb n) (Real.sqrt n))
      ((round_support n).mono fun x hx => by simpa only [mem_sphere, dist_zero_right] using hx)
      (hy.continuous.pow 2).continuousOn ((Lp.memLp f).integrable (by norm_num))
    simpa only [smul_eq_mul, Pi.pow_apply] using hInt
  have hLower : (∫ x, f x * ‖Y x‖ ^ 2 ∂round n) ≤ ∫ x, f x * y x ^ 2 ∂round n :=
    integral_mono_ae hA hA' (hF.mono fun x hx => by
      change f x * ‖Y x‖ ^ 2 ≤ f x * y x ^ 2
      rw [show y x ^ 2 = ‖Y x‖ ^ 2 + ε from regularizedLength_sq hε.le Y x]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) hx.1)
  have hG : (∫ x, a * y x ^ 2 + ‖gradS y x‖ ^ 2 ∂round n) ≤
      (∫ x, a * ‖Y x‖ ^ 2 + ‖C x‖ ^ 2 ∂round n) + a*ε := by
    have hConst : (∫ _ : Amb n, a*ε ∂round n) = a*ε := by simp
    rw [← hConst, ← integral_add hBase (integrable_const _)]
    apply integral_mono_ae
    · exact round_integrable_of_continuous (((hy.continuous.pow 2).const_mul a).add
        ((Geometry.contDiff_gradS hy).continuous.norm.pow 2))
    · exact hBase.add (integrable_const _)
    · apply (round_support n).mono
      intro x hx
      have hGrad := regularizedLength_gradS_bound hε hY (C x) (hMetric x hx)
      have hGrad' : ‖gradS y x‖ ^ 2 ≤ ‖C x‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hGrad
      change a * y x ^ 2 + ‖gradS y x‖ ^ 2 ≤ a * ‖Y x‖ ^ 2 + ‖C x‖ ^ 2 + a*ε
      rw [show y x ^ 2 = ‖Y x‖ ^ 2 + ε from regularizedLength_sq hε.le Y x]
      linarith
  have hMain := hLower.trans ((actual_round_positive_trace hn f hy hM hl hB hF hFirst).trans
    (mul_le_mul_of_nonneg_left hG hq))
  have hErr : q*a*ε ≤ δ := by
    unfold ε
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < q*a+1 by positivity)]
    nlinarith
  change _ ≤ q * (∫ x, a * ‖Y x‖ ^ 2 + ‖C x‖ ^ 2 ∂round n) + δ
  change _ ≤ q * ((∫ x, a * ‖Y x‖ ^ 2 + ‖C x‖ ^ 2 ∂round n) + a*ε) at hMain
  linarith only [hMain, hErr]

end YauGap.Recovery
