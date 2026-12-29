module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

@[expose] public section
namespace R532
open scoped RealInnerProductSpace
noncomputable section

variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]

def annularProjectionCoeff (g w:H):ℝ:=(inner ℝ w g)/‖w‖^2

theorem annularProjection_drop (g w:H)(hw:w≠0):
    ‖g‖^2-‖g-annularProjectionCoeff g w • w‖^2 =
      (inner ℝ w g)^2/‖w‖^2:=by
  have hn:‖w‖≠0:=norm_ne_zero_iff.mpr hw
  rw[norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs]
  unfold annularProjectionCoeff
  rw[real_inner_comm g w]
  rw[mul_pow,sq_abs]
  field_simp [hn] <;> ring

theorem annularProjection_cost (g w:H)(hw:w≠0):
    ‖g‖^2-‖g-annularProjectionCoeff g w • w‖^2 =
      |annularProjectionCoeff g w| * |(inner ℝ w g)|:=by
  rw[annularProjection_drop g w hw]
  unfold annularProjectionCoeff
  rw[abs_div,abs_of_nonneg (sq_nonneg ‖w‖),←sq_abs]
  ring

/-- A real Hilbert-space test covers the complex test after arbitrary
unit-phase modulation. The very same projection pays both the strict
uniform energy decrement and its actual weighted coefficient cost. -/
theorem annularProjection_budget (g w:H)(m B C:ℝ)
    (hm:0<m)(hB:0<B)(hC:0<C)(hW:‖w‖≤C*B)
    (hTest:B/m < |(inner ℝ w g)|):
    w≠0 ∧ (C*m)⁻¹^2 < ‖g‖^2-‖g-annularProjectionCoeff g w • w‖^2 ∧
      |annularProjectionCoeff g w| * B/m≤‖g‖^2-‖g-annularProjectionCoeff g w • w‖^2:=by
  have hw:w≠0:=by
    intro h; subst w; simp at hTest
    exact (not_lt_of_ge (div_nonneg hB.le hm.le)) hTest
  have hn:0<‖w‖:=norm_pos_iff.mpr hw
  refine ⟨hw,?_,?_⟩
  · rw[annularProjection_drop g w hw]
    have hS:(B/m)^2<(inner ℝ w g)^2:=by
      calc
        _ < |(inner ℝ w g)|^2:=pow_lt_pow_left₀ hTest (div_nonneg hB.le hm.le) (by norm_num)
        _=_:=sq_abs _
    have hN:‖w‖^2≤(C*B)^2:=sq_le_sq' (by linarith [mul_nonneg hC.le hB.le]) hW
    calc
      _=(B/m)^2/(C*B)^2:=by field_simp [hm.ne',hB.ne',hC.ne']
      _≤(B/m)^2/‖w‖^2:=div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hn) hN
      _<_:=div_lt_div_of_pos_right hS (sq_pos_of_pos hn)
  · rw[annularProjection_cost g w hw]
    rw[mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hTest.le (abs_nonneg _)

end
end R532
