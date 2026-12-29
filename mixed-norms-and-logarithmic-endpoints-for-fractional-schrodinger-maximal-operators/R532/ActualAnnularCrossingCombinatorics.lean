module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section
namespace R532
open scoped BigOperators

/-- Actual four-child combinatorial inequality. Only pairs of children
whose indices differ by two or three are counted as separated. -/
theorem annular_four_child (a b c d : ℂ) (D M : ℝ) (hD : 0 ≤ D)
    (hac : min ‖a‖ ‖c‖ ≤ D) (had : min ‖a‖ ‖d‖ ≤ D)
    (hbd : min ‖b‖ ‖d‖ ≤ D)
    (hab : ‖a+b‖ ≤ M) (hbc : ‖b+c‖ ≤ M) (hcd : ‖c+d‖ ≤ M) :
    ‖a+b+c+d‖ ≤ M+4*D := by
  by_cases ha : D < ‖a‖
  · have hc : ‖c‖ ≤ D := by
      rcases min_le_iff.mp hac with h|h
      · exact (not_le_of_gt ha h).elim
      · exact h
    have hd : ‖d‖ ≤ D := by
      rcases min_le_iff.mp had with h|h
      · exact (not_le_of_gt ha h).elim
      · exact h
    calc
      _ ≤ ‖a+b+c‖+‖d‖ := norm_add_le _ _
      _ ≤ ‖a+b‖+‖c‖+‖d‖ := by gcongr; exact norm_add_le _ _
      _ ≤ M+4*D := by linarith
  · by_cases hd : D < ‖d‖
    · have hb : ‖b‖ ≤ D := by
        rcases min_le_iff.mp hbd with h|h
        · exact h
        · exact (not_le_of_gt hd h).elim
      calc
        _ = ‖(a+b)+(c+d)‖ := by congr 1; abel
        _ ≤ ‖a+b‖+‖c+d‖ := norm_add_le _ _
        _ ≤ ‖a‖+‖b‖+‖c+d‖ := by gcongr; exact norm_add_le _ _
        _ ≤ M+4*D := by linarith [not_lt.mp ha]
    · calc
        _ = ‖(b+c)+a+d‖ := by congr 1; abel
        _ ≤ ‖(b+c)+a‖+‖d‖ := norm_add_le _ _
        _ ≤ ‖b+c‖+‖a‖+‖d‖ := by gcongr; exact norm_add_le _ _
        _ ≤ M+4*D := by linarith [not_lt.mp ha,not_lt.mp hd]

theorem annular_two_child (a b : ℂ) (D M : ℝ) (hD : 0 ≤ D)
    (h : ‖a+b‖≤M) : ‖a+b‖≤M+4*D := by linarith

/-- The genuine finite telescope, independent of the choice of terminal
frequency scale and of the measurable point where maxima are taken. -/
theorem annular_crossing_telescope (M D : ℕ→ℝ) (J:ℕ)
    (h:∀j<J,M j≤M (j+1)+4*D (j+1)) :
    M 0 ≤ M J+4*∑j∈Finset.range J,D (j+1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h0:=ih (fun j hj=>h j (by omega))
    have h1:=h J (by omega)
    rw [Finset.sum_range_succ]
    linarith

end R532
