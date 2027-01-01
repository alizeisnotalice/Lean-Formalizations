module

public import Gap.Selection.LocalizedHeatEnergyODE
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology Interval

namespace YauGap.Selection

/-- Exponential off-support decay absorbs the apparent inverse-time
singularity of the two first-order gains, uniformly to time zero. -/
theorem gaussian_heat_time_envelope {c d t L l : ℝ} (hc : 0 < c) (hd : 1 ≤ d)
    (ht : 0 < t) (hL : 0 < L) (hl : 0 < l) (hlL : l ≤ L) :
    (1/t+1/l)*Real.exp (-c*d^2*(L/l)) ≤
      (2/c)*(1/t+1/L)*Real.exp (-(c*d^2/2)) := by
  let a := c*d^2
  let u := L/l
  have hu : 1 ≤ u := (one_le_div hl).2 hlL
  have hd₂ : 1 ≤ d^2 := by
    simpa using pow_le_pow_left₀ zero_le_one hd 2
  have ha : c ≤ a := le_mul_of_one_le_right hc.le hd₂
  have hAU : a/2+(c/2)*u ≤ a*u := by
    have h₁ := mul_le_mul_of_nonneg_left hu (show 0 ≤ a/2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right ha (zero_le_one.trans hu)
    linarith only [h₁,h₂]
  have e₀ : (0:ℝ) < (c/2)*u := mul_pos (half_pos hc) (zero_lt_one.trans_le hu)
  have e₁ : Real.exp (-((c/2)*u)) ≤ 1/((c/2)*u) := by
    rw [Real.exp_neg,one_div]
    exact inv_le_inv₀ (Real.exp_pos _) e₀ |>.2 ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hExp : Real.exp (-a*u) ≤ (2/c)*(l/L)*Real.exp (-(a/2)) := by
    calc
      _ ≤ Real.exp (-(a/2)-((c/2)*u)) := Real.exp_le_exp.mpr (by linarith only [hAU])
      _ = Real.exp (-(a/2))*Real.exp (-((c/2)*u)) := by rw [sub_eq_add_neg,Real.exp_add]
      _ ≤ Real.exp (-(a/2))*(1/((c/2)*u)) := mul_le_mul_of_nonneg_left e₁ (Real.exp_nonneg _)
      _ = _ := by dsimp only [u]; field_simp [hc.ne',hl.ne',hL.ne']
  rw [show -c*d^2*(L/l) = -a*u by dsimp only [a,u]; ring]
  calc
    _ ≤ (1/t+1/l)*((2/c)*(l/L)*Real.exp (-(a/2))) :=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = (2/c)*((l/L)/t+1/L)*Real.exp (-(a/2)) := by
      field_simp [ht.ne',hl.ne',hL.ne',hc.ne']
    _ ≤ _ := by
      have hR : l/L ≤ 1 := (div_le_one hL).2 hlL
      have hB : (l/L)/t+1/L ≤ 1/t+1/L :=
        add_le_add_left (div_le_div_of_nonneg_right hR ht.le) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) (Real.exp_nonneg _)

theorem gaussian_heat_integral_bound {f : ℝ → ℝ} {c d t L C : ℝ} (hc : 0 < c) (hd : 1 ≤ d)
    (ht : 0 < t) (hL : 0 < L) (hC : 0 ≤ C) (hf : IntervalIntegrable f volume 0 L)
    (h : ∀ l ∈ Ioc 0 L, |f l| ≤ C*(1/t+1/l)*Real.exp (-c*d^2*(L/l))) :
    |∫ l in 0..L,f l| ≤ (2*C/c)*(1+L/t)*Real.exp (-(c*d^2/2)) := by
  let B := C*((2/c)*(1/t+1/L)*Real.exp (-(c*d^2/2)))
  have hB (l : ℝ) (hl : l ∈ Ioc 0 L) : |f l| ≤ B :=
    (h l hl).trans ((by ring :
      C*(1/t+1/l)*Real.exp (-c*d^2*(L/l)) =
        C*((1/t+1/l)*Real.exp (-c*d^2*(L/l)))) |>.trans_le
          (mul_le_mul_of_nonneg_left (gaussian_heat_time_envelope hc hd ht hL hl.1 hl.2) hC))
  rw [intervalIntegral.integral_of_le hL.le]
  calc
    _ ≤ ∫ l in Ioc 0 L, |f l| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 L)) f
    _ ≤ ∫ _ : ℝ in Ioc 0 L, B := integral_mono_ae hf.1.abs (integrable_const _)
        ((ae_restrict_mem measurableSet_Ioc).mono hB)
    _ = _ := by
      rw [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
        Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hL.le),sub_zero,smul_eq_mul]
      dsimp only [B]
      field_simp [ht.ne',hL.ne',hc.ne']
      <;> ring

end YauGap.Selection
