module

public import Gap.Moving.WeightedInverse
public import Gap.Geometry.ChargeExtension

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Limit

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

private theorem hsSq_strict (hn : 0 < n) (h : SmoothPair ρ A)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) : hsSq (complement A x) < 1 := by
  have hA := (h.2.2.2 x hx).2.1
  have hpos := (h.2.2.2 x hx).2.2
  let B := complement A x
  have hsym : B.toLinearMap.IsSymmetric := complement_symmetric hA
  have hdim : Module.finrank ℝ (Amb n) = n + 2 := by simp
  let e := hsym.eigenvectorBasis hdim
  let d := hsym.eigenvalues hdim
  have hBe (i : Fin (n + 2)) : B (e i) = d i • e i := hsym.apply_eigenvectorBasis hdim i
  have hen (i : Fin (n + 2)) : ‖e i‖ = 1 := e.orthonormal.norm_eq_one i
  have hi (i : Fin (n + 2)) : ⟪e i, e i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hen, one_pow]
  have hnonneg (i : Fin (n + 2)) : 0 ≤ d i := by
    have hp : 0 ≤ ⟪B (e i), e i⟫_ℝ := complement_pos hn hx hA (e i)
    simpa only [hBe, real_inner_smul_left, hi, mul_one] using hp
  have hsum : (∑ i, d i) = 1 := by
    have htrace : LinearMap.trace ℝ (Amb n) B.toLinearMap = 1 := trace_complement hn hx hA
    rw [trace_in_orthonormal_basis e] at htrace
    simpa only [hBe, real_inner_smul_right, hi, mul_one] using htrace
  have hlt (i : Fin (n + 2)) : d i < 1 := by
    by_contra! hn₁
    have hBx : ⟪B (e i), x⟫_ℝ = 0 := by
      change ⟪proj x (e i) - A x (e i), x⟫_ℝ = 0
      rw [inner_sub_left, proj_tangent hn hx, hA.2.1, hA.1, inner_zero_right, sub_zero]
    rw [hBe, real_inner_smul_left] at hBx
    have ht : ⟪e i, x⟫_ℝ = 0 := (mul_eq_zero.mp hBx).resolve_left (by linarith)
    have hPe : proj x (e i) = e i := by
      rw [proj_apply, real_inner_comm, ht, zero_smul, smul_zero, sub_zero]
    have hAv : ⟪A x (e i), e i⟫_ℝ = 1 - d i := by
      have he := hBe i
      change proj x (e i) - A x (e i) = d i • e i at he
      have hit := congrArg (fun v => ⟪v, e i⟫_ℝ) he
      rw [hPe, inner_sub_left, real_inner_smul_left, hi, mul_one] at hit
      linarith
    have hev : e i ≠ 0 := by
      intro hzero
      have h := hen i
      simp [hzero] at h
    have hpositive := hpos (e i) ht hev
    linarith
  have hk : ∃ i, 0 < d i := by
    by_contra! h
    have hzero : ∑ i, d i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  obtain ⟨k, hk⟩ := hk
  calc
    hsSq B = ∑ i, ⟪e i, B (B (e i))⟫_ℝ := by
      rw [tensor_norm_sq_eq_trace B hsym, trace_in_orthonormal_basis e]
      rfl
    _ = ∑ i, d i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [hBe, map_smul, real_inner_smul_right, hi, mul_one, pow_two]
    _ < ∑ i, d i := by
      apply Finset.sum_lt_sum
      · intro i _
        nlinarith only [mul_nonneg (hnonneg i) (sub_nonneg.mpr (hlt i).le)]
      · exact ⟨k, Finset.mem_univ k, by
          nlinarith only [mul_pos hk (sub_pos.mpr (hlt k))]⟩
    _ = 1 := hsum

/-- Strict tangent ellipticity gives a positive fixed-input lower bound for
the defect coefficient, on the whole compact sphere. -/
theorem uniform_normalDefect_lower (hn : 0 < n) (h : SmoothPair ρ A) :
    ∃ δ > 0, ∀ x, ‖x‖ = Real.sqrt n → δ ≤ 1 - hsSq (complement A x) := by
  let e := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  have hS : (sphere (0 : Amb n) (Real.sqrt n)).Nonempty := by
    refine ⟨Real.sqrt n • e 0, ?_⟩
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), e.orthonormal.norm_eq_one, mul_one]
  let b (x : Amb n) : ℝ := 1 - hsSq (complement A x)
  have hcomp : Continuous (complement A) := continuous_proj.sub h.2.1.continuous
  have hcont : Continuous b :=
    continuous_const.sub (((LinearMap.continuous_of_finiteDimensional tensorCoordinates).comp hcomp).norm.pow 2)
  obtain ⟨x₀, hx₀, hmin⟩ :=
    (isCompact_sphere (0 : Amb n) _).exists_isMinOn hS hcont.continuousOn
  exact ⟨b x₀, sub_pos.mpr (hsSq_strict hn h (by simpa using hx₀)),
    fun x hx => hmin (by simpa using hx)⟩

end YauGap.Moving
