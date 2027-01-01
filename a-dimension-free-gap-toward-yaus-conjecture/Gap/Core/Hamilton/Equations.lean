module
public import Gap.Core.Heat.FiniteLimit

/-! # Differentiated zonal heat equations in the shifted radial coordinate -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace YauGap.Heat.Hamilton

variable {n : ℕ} {t r : ℝ}

def a (r : ℝ) := r*(1-r)
def b (r : ℝ) := 1/2-r
def m (n : ℕ) := (n:ℝ)+1

theorem da (r : ℝ) : HasDerivAt a (2*b r) r := by
  convert (hasDerivAt_id' r).mul ((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id' r)) using 1
  · rfl
  · unfold b
    simp only [Pi.sub_apply]
    ring

theorem db (r : ℝ) : HasDerivAt b (-1) r := by
  convert (hasDerivAt_const r (1/2:ℝ)).sub (hasDerivAt_id' r) using 1
  · rfl
  · ring

theorem ab (r : ℝ) : a r + (b r)^2 = 1/4 := by unfold a b; ring

theorem eq0 (hn : 0 < n) (ht : 0 < t) (r : ℝ) :
    (n:ℝ) * series n 1 0 t r =
      a r * series n 0 2 t r + m n * b r * series n 0 1 t r := by
  have h : (n:ℝ) ≠ 0 := by positivity
  rw [← series_equation hn ht]
  unfold diffusion drift a b m
  field_simp

theorem eq1 (hn : 0 < n) (ht : 0 < t) (r : ℝ) :
    (n:ℝ) * series n 1 1 t r =
      a r * series n 0 3 t r + (m n+2) * b r * series n 0 2 t r - m n * series n 0 1 t r := by
  have lhs := (series_deriv_r hn 1 0 ht r).const_mul (n:ℝ)
  have rhs := ((da r).mul (series_deriv_r hn 0 2 ht r)).add
    (((db r).const_mul (m n)).mul (series_deriv_r hn 0 1 ht r))
  have h := lhs.unique (rhs.congr_of_eventuallyEq (Eventually.of_forall (eq0 hn ht)))
  simp only [Nat.reduceAdd] at h
  rw [h]
  ring

theorem eq2 (hn : 0 < n) (ht : 0 < t) (r : ℝ) :
    (n:ℝ) * series n 1 2 t r =
      a r * series n 0 4 t r + (m n+4) * b r * series n 0 3 t r -
        (2*m n+2) * series n 0 2 t r := by
  have lhs := (series_deriv_r hn 1 1 ht r).const_mul (n:ℝ)
  have rhs := (((da r).mul (series_deriv_r hn 0 3 ht r)).add
    (((db r).const_mul (m n+2)).mul (series_deriv_r hn 0 2 ht r))).sub
      ((series_deriv_r hn 0 1 ht r).const_mul (m n))
  have h := lhs.unique (rhs.congr_of_eventuallyEq (Eventually.of_forall (eq1 hn ht)))
  simp only [Nat.reduceAdd] at h
  rw [h]
  ring

end YauGap.Heat.Hamilton
