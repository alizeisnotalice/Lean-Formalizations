module

public import Gap.Angular.KillingStationarity
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set InnerProductSpace
open scoped RealInnerProductSpace

@[expose] public section

namespace YauGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

theorem planeKilling_sq_of_basis [DecidableEq ι] (b : OrthonormalBasis ι ℝ H)
    (i j : ι) (w : H) :
    planeKilling (b i) (b j) (planeKilling (b i) (b j) w) =
      (if i = j then (2 : ℝ) • (⟪b i, w⟫ • b i) else 0) -
        (⟪b i, w⟫ • b i + ⟪b j, w⟫ • b j) := by
  by_cases hij : i = j
  · subst j
    rw [planeKilling_apply (b i) (b i) w, sub_self, map_zero, ite_eq_left rfl,
      two_smul, sub_self]
  · have hi : planeKilling (b i) (b j) (b i) = b j := by
      rw [planeKilling_apply, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
        b.orthonormal.inner_eq_zero (Ne.symm hij), one_pow, one_smul, zero_smul, sub_zero]
    have hj : planeKilling (b i) (b j) (b j) = -(b i) := by
      rw [planeKilling_apply, real_inner_self_eq_norm_sq, b.orthonormal.1 j,
        b.orthonormal.inner_eq_zero hij, one_pow, one_smul, zero_smul, zero_sub]
    rw [planeKilling_apply (b i) (b j) w, map_sub, map_smul, map_smul, hi, hj, ite_eq_right hij,
      smul_neg, zero_sub]
    abel

/-- The unnormalized sum of ordered coordinate-plane squares on linear
functions. Each unoriented plane occurs twice. -/
theorem sum_coordinate_plane_squared (b : OrthonormalBasis ι ℝ H) (w : H) :
    (∑ i, ∑ j, planeKilling (b i) (b j) (planeKilling (b i) (b j) w)) =
      (-2 * ((Fintype.card ι : ℝ) - 1)) • w := by
  classical
  simp only [planeKilling_sq_of_basis, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, b.sum_repr']
  rw [← add_smul, ← sub_smul]
  congr 1
  ring

theorem normalized_coordinate_rotation_generator {n : ℕ} (hn : 0 < n) (w : Amb n) :
    (1 / (2 * (n : ℝ))) •
        (∑ i, ∑ j, planeKilling (EuclideanSpace.basisFun _ ℝ i) (EuclideanSpace.basisFun _ ℝ j)
          (planeKilling (EuclideanSpace.basisFun (Fin (n+2)) ℝ i)
            (EuclideanSpace.basisFun _ ℝ j) w)) =
      (-(((n : ℝ) + 1) / (n : ℝ))) • w := by
  rw [sum_coordinate_plane_squared (EuclideanSpace.basisFun (Fin (n+2)) ℝ), smul_smul,
    Fintype.card_fin]
  congr 1
  field_simp
  push_cast
  ring

/-- The scalar heat coordinate ODE, with the true value at the initial time.
This is the first-moment identity needed for the movement estimate. -/
theorem rotation_coordinate_moment_of_ode
    (m : ℝ → ℝ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (h0 : m 0 = 1)
    (hcont : ContinuousOn m (Icc 0 t))
    (hderiv : ∀ u ∈ Ico 0 t, HasDerivWithinAt m (-a * m u) (Ici u) u) :
    m t = Real.exp (-(a*t)) := by
  let f := fun u : ℝ ↦ Real.exp (a*u) * m u
  have hconst : ∀ u ∈ Ico 0 t, HasDerivWithinAt f ((fun _ : ℝ ↦ 0) u) (Ici u) u := by
    intro u hu
    have hExp : HasDerivAt (fun x : ℝ ↦ Real.exp (a*x)) (Real.exp (a*u) * a) u := by
      have ha : HasDerivAt (fun x : ℝ ↦ a*x) a u := by
        simpa only [mul_one, id_eq] using (hasDerivAt_id u).const_mul a
      exact (Real.hasDerivAt_exp (a*u)).comp u ha
    have h := hExp.hasDerivWithinAt.mul (hderiv u hu)
    change HasDerivWithinAt f _ _ _ at h
    convert h using 1
    ring
  have hExp : Continuous (fun x : ℝ ↦ Real.exp (a*x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hcf : ContinuousOn f (Icc 0 t) := hExp.continuousOn.mul hcont
  have h1 : f 0 = 1 := by simp [f, h0]
  have hh := eq_of_has_deriv_right_eq hconst
    (fun u _ ↦ (hasDerivAt_const u (1 : ℝ)).hasDerivWithinAt) hcf
    continuousOn_const h1 t ⟨ht, le_rfl⟩
  rw [Real.exp_neg, ← one_div (Real.exp (a*t))]
  change Real.exp (a*t) * m t = 1 at hh
  apply (eq_div_iff (Real.exp_ne_zero _)).2
  rw [mul_comm, hh]

end YauGap
