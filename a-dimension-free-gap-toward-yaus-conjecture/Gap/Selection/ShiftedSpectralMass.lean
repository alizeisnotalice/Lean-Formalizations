module

public import Gap.Selection.ShiftedBeta
public import Gap.Selection.LogScale

@[expose] public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace YauGap.Selection

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem shifted_response_coeff (T : Compact.PositiveCompact H) {r : ℝ} (hr : 0 < r)
    (p : ℕ) (k : ℤ) (u : H) (i : T.SpectralIndex) :
    (T.spectralBasis).repr (normalChainResolventFilter T r⁻¹ p k u) i =
      shiftedScalarFilter p ((p : ℤ)-k).toNat ((p : ℤ)+k).toNat (i.1⁻¹ / r) *
        (T.spectralBasis).repr u i := by
  let z : ℝ := i.1⁻¹ / r
  have hi := T.spectralValue_pos i
  have hz : 0 < z := div_pos (inv_pos.mpr hi) hr
  have hrel : z * i.1 = r⁻¹ := by dsimp [z]; field_simp [hi.ne', hr.ne']
  have hden : (1 + z) * i.1 = i.1 + r⁻¹ := by rw [add_mul, one_mul, hrel]
  have hA : i.1 / (i.1 + r⁻¹) = 1 / (1 + z) := by
    rw [← hden]
    field_simp [(add_pos zero_lt_one hz).ne', hi.ne']
  have hB : r⁻¹ / (i.1 + r⁻¹) = z / (1 + z) := by
    rw [← hden, ← hrel]
    field_simp [(add_pos zero_lt_one hz).ne', hi.ne']
  rw [normalChainResolventFilter, normal_chain_balanced_coefficient T (inv_pos.mpr hr), hA, hB]
  rfl

/-- Logarithmic integration of a shifted response gives its scalar Beta
mass times the norm squared of the input, by Parseval and Tonelli. -/
theorem shifted_response_log_mass (T : Compact.PositiveCompact H)
    (u : H) (p : ℕ) (k : ℤ) (ha : 1 ≤ ((p : ℤ)-k).toNat) (hb : 1 ≤ ((p : ℤ)+k).toNat) :
    let W (t : ℝ) := ‖normalChainResolventFilter T (Real.exp t)⁻¹ p k u‖^2
    Integrable W ∧ (∫ t, W t) =
      (∫ z in Ioi (0 : ℝ),
        (shiftedScalarFilter p ((p : ℤ)-k).toNat ((p : ℤ)+k).toNat z)^2 / z) * ‖u‖^2 := by
  let a := ((p : ℤ)-k).toNat
  let b := ((p : ℤ)+k).toNat
  let K (z : ℝ) := (shiftedScalarFilter p a b z)^2
  let v (r : ℝ) := normalChainResolventFilter T r⁻¹ p k u
  have hK : Measurable K := by
    unfold K shiftedScalarFilter
    fun_prop
  have hMass : 0 < ∫ z in Ioi (0 : ℝ), K z / z := integral_shiftedScalarFilter_pos p a b ha hb
  have hJ : 0 < ∫ z in Ioi (0 : ℝ), z⁻¹ * K z := by
    simpa only [div_eq_mul_inv, mul_comm] using hMass
  have hCoeff (r : ℝ) (hr : 0 < r) (i : T.SpectralIndex) :
      ‖⟪T.spectralBasis i, v r⟫_ℝ‖^2 =
        K (i.1⁻¹ / r) * ‖⟪T.spectralBasis i, u⟫_ℝ‖^2 := by
    rw [← HilbertBasis.repr_apply_apply, show v r = _ from rfl, shifted_response_coeff T hr,
      norm_mul, mul_pow, HilbertBasis.repr_apply_apply, Real.norm_eq_abs (shiftedScalarFilter _ _ _ _),
      sq_abs]
  have h := normal_chain_spectral_parseval_integral T u v K hK (fun _ _ => sq_nonneg _) hJ hCoeff
  have hNorm : Measurable (fun t => ‖v (Real.exp t)‖^2) :=
    ((normal_chain_filter_continuous_log T p k u).norm.pow (2 : ℕ)).measurable
  have hEq : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * ‖v r‖^2)) =
      ENNReal.ofReal ((∫ z in Ioi (0 : ℝ), K z / z) * ‖u‖^2) := by
    rw [ENNReal.ofReal_mul hMass.le]
    simpa only [div_eq_mul_inv, mul_comm] using h
  exact normal_chain_log_integral_of_lintegral (fun r => ‖v r‖^2) (fun _ => sq_nonneg _)
    hNorm (mul_nonneg hMass.le (sq_nonneg _)) hEq

theorem shifted_response_log_mass_le (T : Compact.PositiveCompact H)
    (u : H) (p : ℕ) (k : ℤ) (hp : 4 ≤ p) (hk₁ : -2 ≤ k) (hk₂ : k ≤ 2) :
    let W (t : ℝ) := ‖normalChainResolventFilter T (Real.exp t)⁻¹ p k u‖^2
    Integrable W ∧ (∫ t, W t) ≤ 81 * normalChainBetaMass p * ‖u‖^2 := by
  obtain ⟨hI, hEq⟩ := shifted_response_log_mass T u p k (by omega) (by omega)
  refine ⟨hI, ?_⟩
  rw [hEq]
  exact mul_le_mul_of_nonneg_right (integral_shiftedScalarFilter_le p k hp hk₁ hk₂) (sq_nonneg _)

end YauGap.Selection
