module

public import Gap.Geometry.CorrectedSquare
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth representatives of the charge defined on the sphere -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem contDiff_proj : ContDiff ℝ ∞ (fun x : Amb n => proj x) := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Amb n) (Amb n)
  have hInner : ContDiff ℝ ∞ (fun x : Amb n => innerSL ℝ x) := (innerSL ℝ).contDiff
  have hc := (L.contDiff.comp hInner).clm_apply contDiff_id
  have heq : (fun x : Amb n => (L (innerSL ℝ x)) x) =
      fun x => (innerSL ℝ x).smulRight x := by
    funext x
    ext1 y
    rw [show (L (innerSL ℝ x)) x y =
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Amb n) (Amb n)) (innerSL ℝ x) x y from rfl,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply]
  change ContDiff ℝ ∞ (fun x : Amb n => (L (innerSL ℝ x)) x) at hc
  rw [heq] at hc
  exact contDiff_const.sub (hc.const_smul (n : ℝ)⁻¹)

theorem contDiff_lapS {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lapS f) := by
  have h : ContDiff ℝ ∞ (hessS f) := contDiff_proj.clm_comp
    (((contDiff_gradS hf).fderiv_right (by simp)).clm_comp contDiff_proj)
  change ContDiff ℝ ∞ (fun x => LinearMap.trace ℝ (Amb n) (hessS f x).toLinearMap)
  simp_rw [← Hodge.traceCLM_apply]
  exact (Hodge.traceCLM n).contDiff.comp h

private def positiveContinuation (a t : ℝ) : ℝ :=
  let χ := Real.smoothTransition ((t - a / 2) / (a / 2))
  χ * t + (1 - χ) * a

private theorem positiveContinuation_smooth (a : ℝ) :
    ContDiff ℝ ∞ (positiveContinuation a) := by
  have hc : ContDiff ℝ ∞ (fun t => Real.smoothTransition ((t - a / 2) / (a / 2))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact (hc.mul contDiff_id).add ((contDiff_const.sub hc).mul contDiff_const)

private theorem positiveContinuation_eq {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) :
    positiveContinuation a t = t := by
  unfold positiveContinuation
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).2 (by linarith))]
  ring

private theorem positiveContinuation_pos {a : ℝ} (ha : 0 < a) (t : ℝ) :
    0 < positiveContinuation a t := by
  by_cases ht : t ≤ a / 2
  · unfold positiveContinuation
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) (by positivity))]
    simpa using ha
  · by_cases ht' : a ≤ t
    · rw [positiveContinuation_eq ha ht']
      exact ha.trans_le ht'
    · let χ := Real.smoothTransition ((t - a / 2) / (a / 2))
      have hχ1 : χ < 1 := Real.smoothTransition.lt_one_of_lt_one
        ((div_lt_iff₀ (by positivity)).2 (by linarith))
      have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
      change 0 < χ * t + (1 - χ) * a
      exact add_pos_of_nonneg_of_pos (mul_nonneg hχ0 (by linarith)) (mul_pos (sub_pos.mpr hχ1) ha)

/-- Division by a density positive on the compact sphere yields a smooth
charge on the sphere with a globally smooth ambient representative. -/
theorem exists_smooth_charge (h : SmoothPair ρ A) (s : ℝ)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * g x = -s * lapS f x := by
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  have hS : S.Nonempty := by
    refine ⟨Real.sqrt (n : ℝ) • b 0, mem_sphere_zero_iff_norm.mpr ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      b.orthonormal.norm_eq_one 0, mul_one]
  obtain ⟨x₀, hx₀, hmin⟩ :=
    (isCompact_sphere (0 : Amb n) (Real.sqrt (n : ℝ))).exists_isMinOn hS h.1.continuous.continuousOn
  have ha : 0 < ρ x₀ := (h.2.2.2 x₀ (mem_sphere_zero_iff_norm.mp hx₀)).1
  let p := fun x => positiveContinuation (ρ x₀) (ρ x)
  have hp : ContDiff ℝ ∞ p := (positiveContinuation_smooth _).comp h.1
  have hpn : ∀ x, p x ≠ 0 := fun x => (positiveContinuation_pos ha _).ne'
  refine ⟨fun x => (-s * lapS f x) / p x,
    (contDiff_const.mul (contDiff_lapS hf)).div hp hpn, ?_⟩
  intro x hx
  have he : p x = ρ x := positiveContinuation_eq ha (hmin (mem_sphere_zero_iff_norm.mpr hx))
  change ρ x * ((-s * lapS f x) / p x) = _
  rw [he, mul_comm, div_mul_cancel₀ _ (h.2.2.2 x hx).1.ne']

end YauGap.Geometry
