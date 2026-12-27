module
public import R551.WindowAnalytic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.ZPow
@[expose] public section
noncomputable section
namespace R551
open scoped ContDiff
open Function Set

theorem radius_ge_one {d : ℕ} (x : Space d) : 1 ≤ radius x := by
  unfold radius
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem radius_temperate {d : ℕ} : (radius (d := d)).HasTemperateGrowth := by
  change (fun x : Space d => Real.sqrt (1 + ‖x‖^2)).HasTemperateGrowth
  simpa only [Real.sqrt_eq_rpow] using
    Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space d) (1/2)

theorem sqrt_radius_temperate {d : ℕ} :
    (fun x : Space d => Real.sqrt (radius x)).HasTemperateGrowth := by
  simp only [radius, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖_‖^2)]
  exact Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space d) _

theorem phase_temperate {d : ℕ} : (phase (d := d)).HasTemperateGrowth := by
  change (fun x : Space d => Real.sqrt (1+‖x‖^2) ^ (3/2:ℝ)).HasTemperateGrowth
  simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖_‖^2)]
  exact Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space d) _

theorem cos_temperate : Real.cos.HasTemperateGrowth := by
  refine ⟨Real.contDiff_cos, fun n => ⟨0,1,fun x => ?_⟩⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simpa [Real.norm_eq_abs] using Real.abs_iteratedDeriv_cos_le_one n x

theorem log_on_positive_ray_bound (N : ℕ) :
    ∃ k : ℕ, ∃ C : ℝ, ∃ (_ : 0 ≤ C), ∀ n ≤ N, ∀ x ∈ Ici (1 : ℝ),
      ‖iteratedFDerivWithin ℝ n Real.log (Ici 1) x‖ ≤ C * (1 + ‖x‖)^k := by
  let C : ℝ := 1 + (∑ i ∈ Finset.range (N+1), (i.factorial : ℝ))
  refine ⟨1,C,by dsimp [C]; positivity,?_⟩
  intro n hn x hx
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hd : ContDiffAt ℝ n Real.log x :=
    Real.contDiffAt_log.mpr hp.ne'
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 1) hd hx]
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, pow_one, Real.norm_eq_abs, abs_of_pos hp,
      abs_of_nonneg (Real.log_nonneg hx)]
    have hCx : 1 ≤ C := by
      dsimp [C]
      exact le_add_of_nonneg_right (by positivity)
    calc Real.log x ≤ x := (Real.log_le_sub_one_of_pos hp).trans (by linarith)
      _ ≤ C * (1+x) := by nlinarith
  | succ n =>
    rw [iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate, iter_deriv_inv,
      norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hz : ‖x ^ (-1 - (n:ℤ))‖ ≤ 1 := by
      rw [norm_zpow, Real.norm_eq_abs, abs_of_pos hp]
      exact zpow_le_one_of_nonpos₀ hx (by omega)
    have hc : (n.factorial : ℝ) ≤ C := by
      dsimp [C]
      have hsum := Finset.single_le_sum (s:=Finset.range (N+1))
        (f:=fun i : ℕ => (i.factorial : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_range.mpr (by omega : n < N+1))
      linarith
    simp only [Real.norm_eq_abs, Nat.abs_cast, pow_one]
    calc (n.factorial : ℝ) * ‖x ^ (-1 - (n:ℤ))‖ ≤ n.factorial * 1 :=
      mul_le_mul_of_nonneg_left hz (by positivity)
      _ ≤ C * (1 + |x|) := by
        rw [mul_one]
        exact hc.trans (le_mul_of_one_le_right (by dsimp [C]; positivity) (le_add_of_nonneg_right (abs_nonneg x)))

theorem log_radius_temperate {d : ℕ} :
    (fun x : Space d => Real.log (radius x)).HasTemperateGrowth := by
  exact radius_temperate.comp'
    (t := Ici (1 : ℝ))
    (by rintro y ⟨x,rfl⟩; exact radius_ge_one x)
    (uniqueDiffOn_Ici 1)
    (Real.contDiffOn_log.mono (fun x hx => (zero_lt_one.trans_le hx).ne'))
    log_on_positive_ray_bound

theorem decay_temperate {d : ℕ} : (decay (d := d)).HasTemperateGrowth := by
  exact sqrt_radius_temperate.add (radius_temperate.mul
    ((Function.HasTemperateGrowth.const 1).sub (cos_temperate.comp log_radius_temperate)))

theorem oscillatory_temperate {d : ℕ} :
    (fun x : Space d => 2 + Real.cos (phase x)).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const 2).add (cos_temperate.comp phase_temperate)

end R551
