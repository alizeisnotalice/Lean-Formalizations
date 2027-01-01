module

public import Gap.Endpoint.BoundedWeakHeatSquare

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

/-- A new weak factor contributes derivatives only where the preceding
cutoff is supported. The cutoff gradient vanishes on its zero set.
The statement keeps the true absolute Laplacian of the product. -/
theorem localized_weak_product_budget (hn : 0 < n)
    {a b : Amb n → ℝ} {da db : Amb n → Amb n} {La Lb : Amb n → ℝ}
    (ha : BoundedWeakRound a da La 1) (hb : BoundedWeakRound b db Lb 1)
    {t A B : ℝ} {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {S : Set (Amb n)} (hS : MeasurableSet S)
    (hSupport : ∀ᵐ y ∂round n, y ∉ S → a y = 0 ∧ da y = 0)
    (hOld : positiveHeatPrimitive n t (fun y => |La y|+‖da y‖^2) x ≤ ENNReal.ofReal A)
    (hNew : positiveHeatPrimitive n t (S.indicator (fun y => |Lb y|+‖db y‖^2)) x ≤ ENNReal.ofReal B) :
    positiveHeatPrimitive n t (fun y => |La y*b y+Lb y*a y+2*⟪da y,db y⟫_ℝ|+
      ‖b y • da y+a y • db y‖^2) x ≤ ENNReal.ofReal (3*(A+B)) := by
  let μ := round n
  let u := a*b
  let du y := b y • da y+a y • db y
  let Lu y := La y*b y+Lb y*a y+2*⟪da y,db y⟫_ℝ
  let W y := |La y|+‖da y‖^2
  let V := S.indicator (fun y => |Lb y|+‖db y‖^2)
  let Q y := |Lu y|+‖du y‖^2
  have hu : BoundedWeakRound u du Lu 1 := by
    simpa only [one_mul] using ha.mul (hn := hn) hb (by norm_num) (by norm_num)
  have hQ : Integrable Q μ := hu.integrable.abs.add (hu.jet.2.1.integrable_norm_pow (p := 2) (by norm_num))
  have hW : Integrable W μ := ha.integrable.abs.add (ha.jet.2.1.integrable_norm_pow (p := 2) (by norm_num))
  have hV : Integrable V μ :=
    (hb.integrable.abs.add (hb.jet.2.1.integrable_norm_pow (p := 2) (by norm_num))).indicator hS
  have hW₀ : ∀ᵐ y ∂μ, 0 ≤ W y := Eventually.of_forall fun _ => add_nonneg (abs_nonneg _) (sq_nonneg _)
  have hV₀ : ∀ᵐ y ∂μ, 0 ≤ V y := Eventually.of_forall fun y =>
    indicator_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (sq_nonneg _)) y
  have hDom : Q ≤ᵐ[μ] (3:ℝ) • (W+V) := by
    filter_upwards [ha.abs_bound,hb.abs_bound,hSupport] with y hay hby hSupp
    have h₁ := (mul_le_of_le_one_right (abs_nonneg (La y)) hby)
    have h₂ := (mul_le_of_le_one_right (abs_nonneg (Lb y)) hay)
    have h₃ := (mul_le_of_le_one_left (norm_nonneg (da y)) hby)
    have h₄ := (mul_le_of_le_one_left (norm_nonneg (db y)) hay)
    have hWV : 0 ≤ W y := add_nonneg (abs_nonneg _) (sq_nonneg _)
    by_cases hy : y ∈ S
    · rw [Pi.smul_apply,smul_eq_mul,Pi.add_apply,show V y = |Lb y|+‖db y‖^2 from indicator_of_mem hy _]
      have hPair := abs_real_inner_le_norm (da y) (db y)
      have hCS : 2*|⟪da y,db y⟫_ℝ| ≤ ‖da y‖^2+‖db y‖^2 := by
        nlinarith only [hPair,sq_nonneg (‖da y‖-‖db y‖)]
      have hLap := (abs_add_le (La y*b y+Lb y*a y) (2*⟪da y,db y⟫_ℝ)).trans
        (add_le_add (abs_add_le (La y*b y) (Lb y*a y)) le_rfl)
      change |Lu y| ≤ |La y*b y|+|Lb y*a y|+|2*⟪da y,db y⟫_ℝ| at hLap
      rw [abs_mul (La y),abs_mul (Lb y),abs_mul 2,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hLap
      have hGrad := (norm_add_le (b y • da y) (a y • db y)).trans
        (add_le_add (by simpa only [norm_smul,Real.norm_eq_abs] using h₃)
          (by simpa only [norm_smul,Real.norm_eq_abs] using h₄))
      have hs := pow_le_pow_left₀ (norm_nonneg _) hGrad 2
      change ‖du y‖^2 ≤ (‖da y‖+‖db y‖)^2 at hs
      change |Lu y|+‖du y‖^2 ≤ 3*(W y+(|Lb y|+‖db y‖^2))
      dsimp only [W]
      nlinarith only [hs,hLap,hCS,h₁,h₂,sq_nonneg (‖da y‖-‖db y‖),abs_nonneg (La y),abs_nonneg (Lb y)]
    · obtain ⟨haz,haz'⟩ := hSupp hy
      have hVV : V y = 0 := indicator_of_notMem hy _
      have hL : Lu y = La y*b y := by simp [Lu,haz,haz']
      have hdu : du y = 0 := by simp [du,haz,haz']
      change |Lu y|+‖du y‖^2 ≤ 3*(W y+V y)
      rw [hL,hdu,hVV,norm_zero,zero_pow (by norm_num : 2 ≠ 0),add_zero,add_zero,abs_mul]
      have hNA : |La y| ≤ W y := le_add_of_nonneg_right (sq_nonneg _)
      linarith only [h₁,hNA,hWV]
  have hStep : positiveHeatPrimitive n t Q x ≤ positiveHeatPrimitive n t ((3:ℝ) • (W+V)) x :=
    positiveHeatPrimitive_mono_source hn hx hQ ((hW.add hV).const_mul 3) hDom
  refine hStep.trans ?_
  rw [positiveHeatPrimitive_smul n (by norm_num : (0:ℝ) ≤ 3),positiveHeatPrimitive_add hn hx hW hV hW₀ hV₀,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),ENNReal.ofReal_add hA hB]
  exact mul_le_mul' le_rfl (add_le_add hOld hNew)

end YauGap.Endpoint
