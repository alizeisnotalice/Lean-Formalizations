module

public import Gap.Selection.BetaMoment

@[expose] public section

open MeasureTheory Set

namespace YauGap.Selection

/-- Integer Beta moments are invariant under interchange of the parameters. -/
theorem integral_betaMoment_symm (a b : ℕ) :
    (∫ z in Ioi (0 : ℝ), betaMoment a b z) =
      ∫ z in Ioi (0 : ℝ), betaMoment b a z := by
  rw [integral_betaMoment, integral_betaMoment, mul_comm (a.factorial : ℝ),
    add_comm a b]

private noncomputable def shiftedBetaIntegral (n k : ℕ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), betaMoment (n + k) (n - k) z

/-- Four shifts of the Beta parameters cost at most a factor `3^k`, uniformly
in the filter power. -/
theorem integral_betaMoment_shift_le (n k : ℕ) (hn : 7 ≤ n) (hk : k ≤ 4) :
    (∫ z in Ioi (0 : ℝ), betaMoment (n + k) (n - k) z) ≤
      (3 : ℝ)^k * (∫ z in Ioi (0 : ℝ), betaMoment n n z) := by
  change shiftedBetaIntegral n k ≤ (3 : ℝ)^k * _
  induction k with
  | zero => simp [shiftedBetaIntegral]
  | succ k ih =>
      have hsub : n - (k + 1) + 1 = n - k := by omega
      have hpos : 0 < ((n-k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-k by omega)
      have hrec : ((n-k : ℕ) : ℝ) * shiftedBetaIntegral n (k+1) =
          (((n+k+1 : ℕ) : ℝ)) * shiftedBetaIntegral n k := by
        have h := integral_betaMoment_step (n+k) (n-(k+1))
        have hsub' : ((n-(k+1) : ℕ) : ℝ) + 1 = ((n-k : ℕ) : ℝ) := by
          exact_mod_cast hsub
        have hadd : ((n+k : ℕ) : ℝ) + 1 = ((n+k+1 : ℕ) : ℝ) := by
          push_cast
          rfl
        rw [hsub', hadd, hsub] at h
        simpa only [shiftedBetaIntegral, Nat.add_assoc] using h
      have hcoef : (((n+k+1 : ℕ) : ℝ)) ≤ 3 * ((n-k : ℕ) : ℝ) := by
        exact_mod_cast (show n + k + 1 ≤ 3 * (n-k) by omega)
      have hnonneg : 0 ≤ shiftedBetaIntegral n k := by
        unfold shiftedBetaIntegral
        rw [integral_betaMoment]
        positivity
      have hstep : shiftedBetaIntegral n (k+1) ≤ 3 * shiftedBetaIntegral n k := by
        apply le_of_mul_le_mul_left _ hpos
        rw [hrec, ← mul_assoc, mul_comm ((n-k : ℕ) : ℝ) (3 : ℝ)]
        exact mul_le_mul_of_nonneg_right hcoef hnonneg
      calc
        _ ≤ 3 * shiftedBetaIntegral n k := hstep
        _ ≤ 3 * ((3 : ℝ)^k * (∫ z in Ioi (0 : ℝ), betaMoment n n z)) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = _ := by rw [pow_succ']; ring

/-- Two independent positive powers of the resolvent multiplier and its
complement, in the relative frequency variable. -/
noncomputable def shiftedScalarFilter (p a b : ℕ) (z : ℝ) : ℝ :=
  (4 : ℝ)^p * (1 / (1 + z))^a * (z / (1 + z))^b

theorem shiftedScalarFilter_density (p a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {z : ℝ} (hz : 0 < z) :
    (shiftedScalarFilter p a b z)^2 / z =
      (16 : ℝ)^p * betaMoment (2*b-1) (2*a-1) z := by
  have hz' : 1 + z ≠ 0 := by linarith
  have h16 : ((4 : ℝ)^p)^2 = (16 : ℝ)^p := by rw [pow_right_comm]; norm_num
  simp only [shiftedScalarFilter, betaMoment, mul_pow, div_pow, one_pow, h16, ← pow_mul]
  rw [show b * 2 = (2*b-1) + 1 by omega, pow_succ z (2*b-1),
    show (2*b-1)+(2*a-1)+2 = a*2+((2*b-1)+1) by omega, pow_add (1+z)]
  field_simp [hz.ne', hz']
  rw [pow_add, pow_succ]
  ring

/-- The exact normalization of any endpoint-shifted squared response. -/
theorem integral_shiftedScalarFilter (p a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∫ z in Ioi (0 : ℝ), (shiftedScalarFilter p a b z)^2 / z) =
      (16 : ℝ)^p * (∫ z in Ioi (0 : ℝ), betaMoment (2*b-1) (2*a-1) z) := by
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hz => shiftedScalarFilter_density p a b ha hb hz)

theorem integral_shiftedScalarFilter_pos (p a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < ∫ z in Ioi (0 : ℝ), (shiftedScalarFilter p a b z)^2 / z := by
  rw [integral_shiftedScalarFilter p a b ha hb, integral_betaMoment]
  positivity

/-- Each of the four responses in §4 has integrated mass at most 81 times
that of the centered response. -/
theorem integral_shiftedScalarFilter_le (p : ℕ) (k : ℤ)
    (hp : 4 ≤ p) (hk₁ : -2 ≤ k) (hk₂ : k ≤ 2) :
    (∫ z in Ioi (0 : ℝ),
      (shiftedScalarFilter p ((p : ℤ)-k).toNat ((p : ℤ)+k).toNat z)^2 / z) ≤
      81 * (∫ z in Ioi (0 : ℝ), (scalarFilter p z)^2 / z) := by
  let n := 2*p-1
  let a := ((p : ℤ)-k).toNat
  let b := ((p : ℤ)+k).toNat
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hn : 7 ≤ n := by dsimp [n]; omega
  have hc : (∫ z in Ioi (0 : ℝ), (scalarFilter p z)^2 / z) =
      (16 : ℝ)^p * ∫ z in Ioi (0 : ℝ), betaMoment n n z := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ hz => scalarFilter_density p (by omega) hz)
  change (∫ z in Ioi (0 : ℝ), (shiftedScalarFilter p a b z)^2 / z) ≤ _
  rw [integral_shiftedScalarFilter p a b ha hb, hc, ← mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hnonneg : 0 ≤ ∫ z in Ioi (0 : ℝ), betaMoment n n z := by
    rw [integral_betaMoment]
    positivity
  have hshift (j : ℕ) (hj : j ≤ 4) :
      (∫ z in Ioi (0 : ℝ), betaMoment (n+j) (n-j) z) ≤
        81 * (∫ z in Ioi (0 : ℝ), betaMoment n n z) := by
    apply (integral_betaMoment_shift_le n j hn hj).trans
    apply mul_le_mul_of_nonneg_right _ hnonneg
    calc
      (3 : ℝ)^j ≤ (3 : ℝ)^4 := pow_le_pow_right₀ (by norm_num) hj
      _ = 81 := by norm_num
  by_cases h : 0 ≤ k
  · let j := (2*k).toNat
    have hj : j ≤ 4 := by dsimp [j]; omega
    have hplus : 2*b-1 = n + j := by dsimp [b,n,j]; omega
    have hminus : 2*a-1 = n - j := by dsimp [a,n,j]; omega
    rw [hplus, hminus]
    exact hshift j hj
  · let j := (-2*k).toNat
    have hj : j ≤ 4 := by dsimp [j]; omega
    have hplus : 2*a-1 = n + j := by dsimp [a,n,j]; omega
    have hminus : 2*b-1 = n - j := by dsimp [b,n,j]; omega
    rw [hplus, hminus, integral_betaMoment_symm]
    exact hshift j hj

end YauGap.Selection
