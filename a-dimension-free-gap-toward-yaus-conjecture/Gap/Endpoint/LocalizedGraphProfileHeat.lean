module

public import Gap.Endpoint.ObstacleProfileCutoff
public import Gap.Endpoint.BoundedWeakHeatSquare

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal

/-- A positive graph cutoff keeps the localized full Laplacian budget
when it is applied to a nonnegative graph variable with a square
heat estimate. The lower cutoff level is used only to estimate the
absolute Laplacian on the support of its scalar derivatives. -/
theorem localized_positive_graph_profile_heat 
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ)
    {m : ℝ} (hm : 0 < m) (hφ₀ : ∀ y ≤ m, φ y = 0) :
    ∃ C ≥ 0, ∀ {n : ℕ} (hn : 0 < n) (u : RoundDomain n) {a : Amb n → ℝ} {da : Amb n → Amb n} {La : Amb n → ℝ}
      (ha : BoundedWeakRound a da La 1)
      (hu₀ : ∀ᵐ y ∂round n, 0 ≤ roundH2Value u y)
      {N : ℝ} (huB : ∀ᵐ y ∂round n, |roundH2Value u y| ≤ N)
      {S : Set (Amb n)} (hS : MeasurableSet S)
      (hInner : ∀ᵐ y ∂round n, y ∈ S → a y = 1)
      {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (t E : ℝ),
      positiveHeatPrimitive n t (fun y => (a y)^2*‖roundH2Gradient u y‖^2+
        2*(a y)^2*roundH2Value u y*|roundH2D n u y|) x ≤ ENNReal.ofReal E →
      positiveHeatPrimitive n t (S.indicator (fun y => |weakProfileLaplacian u φ y|+
        ‖weakProfileGradient u φ y‖^2)) x ≤ ENNReal.ofReal (C*E) := by
  have hφ' : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1+1) φ from hφ).deriv'
  obtain ⟨D,hD,hD'⟩ := exists_abs_bound_of_compact_support hφ'.continuous hφC.deriv
  obtain ⟨E₀,hE₀,hE₀'⟩ := exists_abs_bound_of_compact_support hφ'.continuous_deriv_one hφC.deriv.deriv
  let C := D/(2*m)+D^2+E₀
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro n hn u a da La ha hu₀ N huB S hS hInner x hx t E hHeat
  let μ := round n
  let z := roundH2Value u
  let dz := roundH2Gradient u
  let Lz := roundH2D n u
  let w := weakProfile u φ
  let dw := weakProfileGradient u φ
  let Lw := weakProfileLaplacian u φ
  let P := S.indicator (fun y => |Lw y|+‖dw y‖^2)
  let Q y := (a y)^2*‖dz y‖^2+2*(a y)^2*z y*|Lz y|
  have hwJet := roundVolumeHOne_capped_comp u hφ hφC
  have hP : Integrable P μ := ((composedWeakLaplacian_integrable u hφ hφC).neg.abs.add
    (hwJet.2.1.integrable_norm_pow (p := 2) (by norm_num))).indicator hS
  have haSq : ∀ᵐ y ∂μ, ‖(a y)^2‖ ≤ 1 := ha.abs_bound.mono fun y hy => by
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hy
  have hZa : Integrable (fun y => z y*|Lz y|) μ :=
    ((Lp.memLp Lz).integrable (by norm_num)).abs.bdd_mul (Lp.memLp z).aestronglyMeasurable
      (huB.mono fun y hy => Real.norm_eq_abs _ ▸ hy)
  have hQ : Integrable Q μ := by
    have hA := ha.jet.1.aestronglyMeasurable.pow 2
    apply (((Lp.memLp dz).integrable_norm_pow (p := 2) (by norm_num)).bdd_mul hA haSq).add
      (((hZa.bdd_mul hA haSq).const_mul 2)) |>.congr
    exact Eventually.of_forall fun y => by dsimp only [Q,Pi.add_apply,Pi.pow_apply]; ring
  have hDom : P ≤ᵐ[μ] C • Q := by
    filter_upwards [hInner,hu₀] with y hy hz
    have hQy : 0 ≤ Q y := by unfold Q; positivity
    change S.indicator (fun y => |Lw y|+‖dw y‖^2) y ≤ C*Q y
    by_cases hSy : y ∈ S
    · rw [indicator_of_mem hSy]
      by_cases hyz : m ≤ z y
      · have hGrad : ‖dw y‖^2 ≤ D^2*‖dz y‖^2 := by
          change ‖deriv φ (z y) • dz y‖^2 ≤ _
          rw [norm_smul,Real.norm_eq_abs,mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hD' (z y)) 2) (sq_nonneg _)
        have hLap : |Lw y| ≤ D*|Lz y|+E₀*‖dz y‖^2 := by
          change |-(deriv φ (z y)*Lz y-deriv (deriv φ) (z y)*‖dz y‖^2)| ≤ _
          rw [abs_neg]
          apply (abs_sub _ _).trans
          simp only [abs_mul,abs_of_nonneg (sq_nonneg ‖dz y‖)]
          exact add_le_add (mul_le_mul_of_nonneg_right (hD' _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hE₀' _) (sq_nonneg _))
        have hRec : D*|Lz y| ≤ (D/(2*m))*(2*z y*|Lz y|) := by
          rw [show D*|Lz y| = (D/(2*m))*(2*m*|Lz y|) by field_simp [hm.ne']]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hyz (by norm_num)) (abs_nonneg _)) (by positivity)
        have hT : ‖dz y‖^2+2*z y*|Lz y| = Q y := by simp [Q,hy hSy]
        have hZ : 0 ≤ 2*z y*|Lz y| := by positivity
        have hDq : 0 ≤ D/(2*m) := by positivity
        nlinarith only [hGrad,hLap,hRec,hT,
          mul_nonneg hDq (sq_nonneg ‖dz y‖),mul_nonneg (sq_nonneg D) hZ,mul_nonneg hE₀ hZ,
          show C*Q y = (D/(2*m)+D^2+E₀)*(‖dz y‖^2+2*z y*|Lz y|) by rw [hT]]
      · obtain ⟨hDzero,hDDzero⟩ := cutoff_deriv_eq_zero_top_left hφ hφ₀ (z y) (le_of_not_ge hyz)
        have hw₀ : dw y = 0 := by change deriv φ (z y) • dz y = 0; rw [hDzero,zero_smul]
        have hL₀ : Lw y = 0 := by
          change -(deriv φ (z y)*Lz y-deriv (deriv φ) (z y)*‖dz y‖^2) = 0
          simp [hDzero,hDDzero]
        rw [hL₀,hw₀]
        simpa using mul_nonneg hC hQy
    · rw [indicator_of_notMem hSy]
      exact mul_nonneg hC hQy
  apply (positiveHeatPrimitive_mono_source hn hx hP (hQ.const_mul C) hDom).trans
  change positiveHeatPrimitive n t (C • Q) x ≤ _
  rw [positiveHeatPrimitive_smul n hC,ENNReal.ofReal_mul hC]
  exact mul_le_mul' le_rfl hHeat

end YauGap.Endpoint
