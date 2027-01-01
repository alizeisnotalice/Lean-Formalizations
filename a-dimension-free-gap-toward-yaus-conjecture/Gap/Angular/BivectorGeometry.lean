module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct

open TensorProduct
open scoped RealInnerProductSpace

@[expose] public section

namespace YauGap

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The isometric antisymmetric-tensor realization of the exterior square.
For a sphere point of radius `sqrt n`, input its unit radial vector. -/
noncomputable def bivector (x v : H) : H ⊗[ℝ] H :=
  ((Real.sqrt 2)⁻¹ : ℝ) • (x ⊗ₜ[ℝ] v - v ⊗ₜ[ℝ] x)

theorem inner_bivector_bivector (x v y w : H) :
    ⟪bivector x v, bivector y w⟫ =
      ⟪x, y⟫ * ⟪v, w⟫ - ⟪x, w⟫ * ⟪v, y⟫ := by
  have expansion {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (a b c d : F) (k : ℝ) :
      ⟪k • (a - b), k • (c - d)⟫ =
        k ^ 2 * (⟪a, c⟫ - ⟪a, d⟫ - ⟪b, c⟫ + ⟪b, d⟫) := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
    ring
  have hs : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  calc
    _ = (Real.sqrt 2)⁻¹ ^ 2 *
        (⟪x ⊗ₜ[ℝ] v, y ⊗ₜ[ℝ] w⟫ - ⟪x ⊗ₜ[ℝ] v, w ⊗ₜ[ℝ] y⟫ -
          ⟪v ⊗ₜ[ℝ] x, y ⊗ₜ[ℝ] w⟫ + ⟪v ⊗ₜ[ℝ] x, w ⊗ₜ[ℝ] y⟫) :=
      expansion (x ⊗ₜ[ℝ] v) (v ⊗ₜ[ℝ] x) (y ⊗ₜ[ℝ] w) (w ⊗ₜ[ℝ] y) _
    _ = _ := by
      simp only [hs, TensorProduct.inner_tmul]
      ring

theorem norm_bivector_le (x v : H) : ‖bivector x v‖ ≤ ‖x‖ * ‖v‖ := by
  have h := inner_bivector_bivector x v x v
  simp only [real_inner_self_eq_norm_sq, real_inner_comm v x] at h
  have ht := real_inner_self_eq_norm_sq (bivector x v)
  change ⟪bivector x v, bivector x v⟫ = _ at ht
  rw [ht] at h
  nlinarith [norm_nonneg (bivector x v), norm_nonneg x, norm_nonneg v,
    mul_nonneg (norm_nonneg x) (norm_nonneg v), sq_nonneg ⟪x, v⟫]

theorem norm_bivector_of_unit_orthogonal {x v : H}
    (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (h : ⟪x, v⟫ = 0) :
    ‖bivector x v‖ = 1 := by
  have eq := inner_bivector_bivector x v x v
  simp only [real_inner_self_eq_norm_sq, hx, hv, h] at eq
  have ht := real_inner_self_eq_norm_sq (bivector x v)
  change ⟪bivector x v, bivector x v⟫ = _ at ht
  rw [ht] at eq
  nlinarith [norm_nonneg (bivector x v)]

theorem bivector_sub (x v y w : H) :
    bivector x v - bivector y w = bivector (x - y) v + bivector y (v - w) := by
  simp only [bivector, sub_tmul, tmul_sub, smul_sub]
  abel

theorem norm_bivector_sub_le {x v y w : H} (hv : ‖v‖ = 1) (hy : ‖y‖ = 1) :
    ‖bivector x v - bivector y w‖ ≤ ‖x - y‖ + ‖v - w‖ := by
  rw [bivector_sub]
  calc
    _ ≤ ‖bivector (x - y) v‖ + ‖bivector y (v - w)‖ := norm_add_le _ _
    _ ≤ _ := by
      simpa only [hv, hy, mul_one, one_mul] using
        add_le_add (norm_bivector_le (x - y) v) (norm_bivector_le y (v - w))

/-- Hilbert-tensor coordinates of the projector onto a unit vector. -/
noncomputable def lineTensor (v : H) : H ⊗[ℝ] H := v ⊗ₜ[ℝ] v

/-- Angular discrepancy of two unoriented unit lines. -/
noncomputable def lineGap (v w : H) : ℝ := 1 - ⟪v, w⟫ ^ 2

theorem lineGap_comm (v w : H) : lineGap v w = lineGap w v := by
  rw [lineGap, lineGap, real_inner_comm v w]

theorem norm_lineTensor_sub_sq {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖lineTensor v - lineTensor w‖ ^ 2 = 2 * lineGap v w := by
  rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self]
  simp [lineTensor, lineGap, hv, hw, pow_two]
  ring

theorem lineGap_nonneg {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    0 ≤ lineGap v w := by
  nlinarith [norm_lineTensor_sub_sq hv hw, sq_nonneg ‖lineTensor v - lineTensor w‖]

theorem norm_lineTensor_sub_le {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖lineTensor v - lineTensor w‖ ≤ 2 * ‖v - w‖ := by
  have h : lineTensor v - lineTensor w = (v - w) ⊗ₜ[ℝ] v + w ⊗ₜ[ℝ] (v - w) := by
    simp only [lineTensor, sub_tmul, tmul_sub]
    abel
  rw [h]
  calc
    _ ≤ ‖(v - w) ⊗ₜ[ℝ] v‖ + ‖w ⊗ₜ[ℝ] (v - w)‖ := norm_add_le _ _
    _ = _ := by simp [hv, hw, two_mul]

theorem lineGap_triangle {u v w : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    lineGap u w ≤ 2 * lineGap u v + 2 * lineGap v w := by
  have hnorm := norm_sub_le_norm_sub_add_norm_sub (lineTensor u) (lineTensor v) (lineTensor w)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [norm_lineTensor_sub_sq hu hv, norm_lineTensor_sub_sq hv hw,
    norm_lineTensor_sub_sq hu hw, sq_nonneg (‖lineTensor u - lineTensor v‖ -
      ‖lineTensor v - lineTensor w‖)]

/-- The bivector realization preserves all pairwise angles in a single tangent space. -/
theorem bivector_lineGap_at {x v w : H} (hx : ‖x‖ = 1)
    (hw : ⟪x, w⟫ = 0) :
    lineGap (bivector x v) (bivector x w) = lineGap v w := by
  simp [lineGap, inner_bivector_bivector, hx, hw]

/-- Pointwise movement error in (6.1), with the smaller of the two endpoint errors. -/
theorem bivector_lineGap_rotation_le
    (g : H ≃ₗᵢ[ℝ] H) {x u v : H}
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hxu : ⟪x, u⟫ = 0) (hxv : ⟪g x, v⟫ = 0) :
    lineGap (bivector x u) (bivector (g x) v) ≤ 2 * lineGap (g u) v +
      8 * min (‖x - g x‖ ^ 2 + ‖u - g u‖ ^ 2)
        (‖g x - x‖ ^ 2 + ‖v - g.symm v‖ ^ 2) := by
  have step {x' u' v' : H} (g' : H ≃ₗᵢ[ℝ] H)
      (hx' : ‖x'‖ = 1) (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1)
      (hxu' : ⟪x', u'⟫ = 0) (hxv' : ⟪g' x', v'⟫ = 0) :
      lineGap (bivector x' u') (bivector (g' x') v') ≤ 2 * lineGap (g' u') v' +
        8 * (‖x' - g' x'‖ ^ 2 + ‖u' - g' u'‖ ^ 2) := by
    have hgx : ‖g' x'‖ = 1 := by simpa
    have hgu : ‖g' u'‖ = 1 := by simpa
    have hgxu : ⟪g' x', g' u'⟫ = 0 := by simpa
    have h1 := norm_bivector_of_unit_orthogonal hx' hu' hxu'
    have h2 := norm_bivector_of_unit_orthogonal hgx hgu hgxu
    have h3 := norm_bivector_of_unit_orthogonal hgx hv' hxv'
    have htri := lineGap_triangle h1 h2 h3
    rw [bivector_lineGap_at hgx hxv'] at htri
    have hmove := norm_bivector_sub_le (x := x') (w := g' u') hu' hgx
    have hproj := norm_lineTensor_sub_le h1 h2
    have hcomp := hproj.trans (mul_le_mul_of_nonneg_left hmove (by norm_num : 0 ≤ (2 : ℝ)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcomp 2
    nlinarith [norm_lineTensor_sub_sq h1 h2, sq_nonneg (‖x' - g' x'‖ - ‖u' - g' u'‖)]
  rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (8 : ℝ)), ← min_add_add_left]
  refine le_min (step g hx hu hv hxu hxv) ?_
  have h := step g.symm (x' := g x) (u' := v) (v' := u) (by simpa) hv hu hxv (by simpa)
  have hangle : lineGap (g.symm v) u = lineGap (g u) v := by
    rw [lineGap_comm (g.symm v) u]
    have hinner : ⟪u, g.symm v⟫ = ⟪g u, v⟫ := by
      simpa using (g.toLinearIsometry.inner_map_map u (g.symm v)).symm
    simp only [lineGap, hinner]
  simpa only [LinearIsometryEquiv.symm_apply_apply, hangle,
    lineGap_comm (bivector (g x) v) (bivector x u)] using h

end YauGap
