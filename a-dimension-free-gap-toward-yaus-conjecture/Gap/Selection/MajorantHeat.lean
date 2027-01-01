module

public import Gap.Selection.PhysicalMajorant
public import Gap.Selection.HeatTargets
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Selection

variable {n : ℕ}

/-- Heat density of the initial measure `w τ` with respect to round volume. -/
def weightedHeatDensity (K : RoundKernel n) (τ : Measure (Amb n)) (w : Amb n → ℝ)
    (t : ℝ) (x : Amb n) : ℝ :=
  ∫ y, K t x y * w y ∂τ

/-- The actual heat differential inequality for a positive spectral
majorant. The remaining heat inputs are differentiation against the
kernel and its complementary Hessian lower bound. -/
theorem weighted_heat_density_differential (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hPair : SmoothPair ρ A) (K : RoundKernel n) (w : Amb n → ℝ)
    (hw : ContDiff ℝ ∞ w) (hw₀ : ∀ x, 0 ≤ w x) (x : Amb n)
    {t : ℝ} (ht : 0 < t)
    (hGen : ∀ y, ‖y‖ = Real.sqrt n → Lop A w y ≤ (3/2)*w y)
    (hk : ContDiff ℝ ∞ (K t x)) (hk₀ : ∀ y, ‖y‖ = Real.sqrt n → 0 ≤ K t x y)
    (hMatrix : ∀ y, ‖y‖ = Real.sqrt n →
      -(K t x y/(2*t)) ≤ lapS (K t x) y + Lop A (K t x) y)
    (hDeriv : HasDerivAt (fun r => weightedHeatDensity K (weighted ρ) w r x)
      (∫ y, lapS (K t x) y*w y ∂weighted ρ) t) :
    ∃ d : ℝ, HasDerivAt (fun r => weightedHeatDensity K (weighted ρ) w r x) d t ∧
      -((3/2)+1/(2*t))*weightedHeatDensity K (weighted ρ) w t x ≤ d := by
  let τ := weighted ρ
  let k := K t x
  let hStress := hPair.2.2.1
  have hSym : Geometry.mixedEnergy τ A k w = Geometry.mixedEnergy τ A w k := by
    apply integral_congr_ae
    filter_upwards [hStress.2.2.2.1] with y hy
    exact (hy.2.1 _ _).trans (real_inner_comm _ _)
  have hGreen := (Geometry.mixedEnergy_eq_integral_Lop hn hPair hk hw).symm.trans
    (hSym.trans (Geometry.mixedEnergy_eq_integral_Lop hn hPair hw hk))
  have hLopW : Integrable (fun y => k y*Lop A w y) τ :=
    hStress.integrable (hk.continuous.mul (Geometry.continuous_Lop hPair.2.1.continuous hw))
  have hWK : Integrable (fun y => k y*w y) τ := hStress.integrable (hk.continuous.mul hw.continuous)
  have hScale : Integrable (fun y => (3/2)*(k y*w y)) τ := hWK.const_mul _
  have hGenInt : (∫ y, k y*Lop A w y ∂τ) ≤ (3/2)*(∫ y, k y*w y ∂τ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hLopW hScale
    filter_upwards [hStress.2.1] with y hy
    exact (mul_le_mul_of_nonneg_left (hGen y hy) (hk₀ y hy)).trans_eq (by ring)
  have hLap : Continuous (lapS k) := by
    have hEq : lapS k = fun y => -(Lop (fun _ => ContinuousLinearMap.id ℝ (Amb n)) k y) := by
      funext y
      simp [lapS, divS, Lop, hessS, ContinuousLinearMap.id_comp]
    rw [hEq]
    exact (Geometry.continuous_Lop continuous_const hk).neg
  have hLapW : Integrable (fun y => lapS k y*w y) τ :=
    hStress.integrable (hLap.mul hw.continuous)
  have hLopKW : Integrable (fun y => w y*Lop A k y) τ :=
    hStress.integrable (hw.continuous.mul (Geometry.continuous_Lop hPair.2.1.continuous hk))
  have hMatrixInt :
      -(1/(2*t))*(∫ y, k y*w y ∂τ) ≤
        (∫ y, lapS k y*w y ∂τ) + ∫ y, w y*Lop A k y ∂τ := by
    rw [← integral_const_mul, ← integral_add hLapW hLopKW]
    apply integral_mono_ae (hWK.const_mul _) (hLapW.add hLopKW)
    filter_upwards [hStress.2.1] with y hy
    have h := mul_le_mul_of_nonneg_right (hMatrix y hy) (hw₀ y)
    change -(1/(2*t))*(k y*w y) ≤ lapS k y*w y+w y*Lop A k y
    dsimp only [k]
    convert h using 1 <;> ring
  rw [hGreen] at hMatrixInt
  refine ⟨_, hDeriv, ?_⟩
  change -((3/2)+1/(2*t))*(∫ y, k y*w y ∂τ) ≤ _
  linarith only [hMatrixInt, hGenInt]

/-- Propagate the spectral majorant heat differential inequality across
every positive time interval. The multiplier is the literal integrating
factor for the coefficient in (F:7). -/
theorem weighted_heat_density_monotone (f : ℝ → ℝ)
    (hDeriv : ∀ t > 0, ∃ d, HasDerivAt f d t ∧ -((3/2)+1/(2*t))*f t ≤ d) :
    MonotoneOn (fun t => Real.sqrt t * Real.exp ((3/2)*t) * f t) (Ioi 0) := by
  have hC : ContinuousOn f (Ioi 0) := by
    intro t ht
    obtain ⟨d, hd, _⟩ := hDeriv t ht
    exact hd.continuousAt.continuousWithinAt
  let corrected := fun t => Real.sqrt t * Real.exp ((3/2)*t) * f t
  have hCont : ContinuousOn corrected (Ioi 0) :=
    (Real.continuous_sqrt.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul hC
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0) hCont
  · intro t ht
    rw [isOpen_Ioi.interior_eq] at ht
    obtain ⟨d, hd, _⟩ := hDeriv t ht
    have hP := (((hasDerivAt_id t).sqrt ht.ne').mul
      ((Real.hasDerivAt_exp ((3/2)*t)).comp t ((hasDerivAt_id t).const_mul (3/2)))).mul hd
    exact hP.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [isOpen_Ioi.interior_eq] at ht
    obtain ⟨d, hd, hL⟩ := hDeriv t ht
    have ht₀ : 0 < t := ht
    have hS : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht₀).ne'
    have hExp : HasDerivAt (fun r : ℝ => Real.exp ((3/2)*r))
        (Real.exp ((3/2)*t)*(3/2)) t := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_exp ((3/2)*t)).comp t ((hasDerivAt_id t).const_mul (3/2))
    have hProd := (((hasDerivAt_id t).sqrt ht₀.ne').mul hExp).mul hd
    change HasDerivAt corrected _ t at hProd
    rw [hProd.deriv]
    change 0 ≤ (1 / (2 * Real.sqrt t) * Real.exp ((3/2)*t) +
      Real.sqrt t * (Real.exp ((3/2)*t)*(3/2))) * f t +
      Real.sqrt t * Real.exp ((3/2)*t) * d
    have hInv : 1/(2*Real.sqrt t) = Real.sqrt t/(2*t) := by
      field_simp [ht₀.ne', hS]
      nlinarith only [Real.sq_sqrt ht₀.le]
    have hEq :
        (1 / (2 * Real.sqrt t) * Real.exp ((3/2)*t) +
          Real.sqrt t * (Real.exp ((3/2)*t)*(3/2))) * f t +
          Real.sqrt t * Real.exp ((3/2)*t) * d =
        Real.sqrt t * Real.exp ((3/2)*t) * (d + ((3/2)+1/(2*t))*f t) := by
      rw [hInv]
      ring
    rw [hEq]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (by linarith only [hL])

end YauGap.Selection
