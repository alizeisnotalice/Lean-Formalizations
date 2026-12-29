module
public import R532.CubicStoppingTable
public import R532.Gliding.LogRatio
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
namespace R532
open Filter Set Finset Asymptotics
open scoped Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 7000000

theorem cubicLogWeight_even (γ κ x:ℝ):
    actualLogWeight 0 γ κ (-x)=actualLogWeight 0 γ κ x:=by
  have hJ:actualJapanese (-x)=actualJapanese x:=by rw [actualJapanese,actualJapanese,neg_pow_two]
  have hL:∀j:ℕ,actualLogLevel j (-x)=actualLogLevel j x:=by
    intro j;induction j with
    |zero=>exact hJ
    |succ j ih=>change actualLogStep (actualLogLevel j (-x))=actualLogStep (actualLogLevel j x);rw [ih]
  unfold actualLogWeight
  rw [hL,hL,hL]

theorem cubicLogWeight_subpower (γ κ:ℝ){ε:ℝ}(hε:0<ε):
    ∀ᶠ x:ℝ in atTop, actualLogWeight 0 γ κ x ≤ x^ε:=by
  let C:=Real.exp 1+Real.log (Real.exp 1+2)+2
  have hC:1≤C:=by
    dsimp [C]
    have h:=Real.log_nonneg (show 1≤Real.exp 1+2 by linarith [Real.exp_pos 1])
    linarith [Real.exp_pos 1]
  have hPos:0<C:=by linarith
  let p:=|γ|+|κ|
  let K:=(C+Real.exp 1)^p
  have hK:0<K:=Real.rpow_pos_of_pos (by positivity) _
  have hAsym:∀ᶠ x:ℝ in atTop, K*Real.log x^p≤x^ε:=by
    filter_upwards [eventually_ge_atTop (Real.exp 1),
      (isLittleO_log_rpow_rpow_atTop p (s:=ε) hε).bound (show 0<K⁻¹ by positivity)] with x hx h
    have hX:0<x:=(Real.exp_pos 1).trans_le hx
    have hL:1≤Real.log x:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hx
    have H:Real.log x^p≤K⁻¹*x^ε:=by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith:0≤Real.log x) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hX.le _)] using h
    exact (mul_le_mul_of_nonneg_left H hK.le).trans_eq (by field_simp [hK.ne'])
  filter_upwards [eventually_ge_atTop (Real.exp 1),hAsym] with x hx h
  have hx1:1≤x:=(Real.one_le_exp (by norm_num)).trans hx
  have hL:1≤Real.log x:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hx
  have hL0:0<Real.log x:=by linarith
  have h₂:actualLogLevel 2 x≤C*Real.log x:=by
    have h1:= (glideLogLevel_one_bounds hx1).2
    have H:actualLogLevel 2 x=Real.log (Real.exp 1+actualLogLevel 1 x):=rfl
    rw [H]
    refine (Real.log_le_self (by have hh:=actualLogLevel_pos 1 x;positivity)).trans ?_
    dsimp [C]
    have H1:0≤Real.log (Real.exp 1+2):=Real.log_nonneg (by linarith [Real.exp_pos 1])
    nlinarith [mul_nonneg (show 0≤Real.exp 1 by positivity) (show 0≤Real.log x-1 by linarith),
      mul_nonneg H1 (show 0≤Real.log x-1 by linarith)]
  have h₃:actualLogLevel 3 x≤(C+Real.exp 1)*Real.log x:=by
    have H:actualLogLevel 3 x=Real.log (Real.exp 1+actualLogLevel 2 x):=rfl
    rw [H]
    exact (Real.log_le_self (by have hh:=actualLogLevel_pos 2 x;positivity)).trans (by nlinarith [mul_nonneg (Real.exp_nonneg 1) (show 0≤Real.log x-1 by linarith)])
  -- Use a single enlarged constant for both log levels.
  have hMax:actualLogLevel 2 x≤(C+Real.exp 1)*Real.log x:=h₂.trans (by nlinarith [Real.exp_pos 1])
  -- The enlarged constant is harmless; obtain the little-o bound
  -- separately outside this lemma's eventual reduction.
  have hPow:∀(q:ℝ)(j:ℕ), actualLogLevel j x≤(C+Real.exp 1)*Real.log x→
      (actualLogLevel j x)^q≤((C+Real.exp 1)*Real.log x)^|q|:=by
    intro q j hj
    exact (Real.rpow_le_rpow_of_exponent_le (actualLogLevel_ge_one j x) (le_abs_self q)).trans
      (Real.rpow_le_rpow (actualLogLevel_pos j x).le hj (abs_nonneg q))
  have hW:actualLogWeight 0 γ κ x≤((C+Real.exp 1)*Real.log x)^p:=by
    unfold actualLogWeight
    rw [Real.rpow_zero,one_mul,show p=|γ|+|κ| by rfl,Real.rpow_add (by have hh:=Real.exp_pos 1;positivity)]
    exact mul_le_mul (hPow γ 2 hMax) (hPow κ 3 h₃) (Real.rpow_nonneg (actualLogLevel_pos 3 x).le _) (Real.rpow_nonneg (by positivity) _)
  exact hW.trans (by
    rw [Real.mul_rpow (by positivity) hL0.le]
    exact h)

end
end R532
