module

public import Gap.Geometry.TensorHeatMomentControl

/-! # Extending the rotation generator from a polynomial Taylor probe -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.L2Operator

namespace YauGap.Geometry

variable {n : ℕ}

private theorem ici_zero_diff_zero : Ici (0 : ℝ) \ {0} = Ioi 0 := by
  ext t
  simp only [Set.mem_sdiff,mem_Ici,mem_singleton_iff,mem_Ioi]
  exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le,h.ne'⟩⟩

private theorem hasDerivWithinAt_zero_iff_right_quotient {f : ℝ → ℝ} {d : ℝ} :
    HasDerivWithinAt f d (Ici 0) 0 ↔
      Tendsto (fun t => (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
  rw [hasDerivWithinAt_iff_tendsto_slope,ici_zero_diff_zero]
  have he : slope f 0 = fun t => (f t - f 0) / t := funext fun t => by
    rw [slope_def_field,sub_zero]
  rw [he]

theorem rotationHeat_second_displacement_derivative (hn : 0 < n) :
    ∃ c : ℝ,
    HasDerivWithinAt
      (fun t : ℝ => ∫ g, rotationDisplacementSquared n g ∂tensorHeatLaw n hn (Real.toNNReal t))
      c (Ici 0) 0 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have h := rotationMoment_hasDerivWithinAt e (show 0 < (n : ℝ) by exact_mod_cast hn)
    (rotationDisplacementSquared_polynomial n) (show (0 : ℝ) ≤ 0 from le_rfl)
  exact ⟨_,h⟩

/-- A continuous group probe whose difference from a polynomial probe is
little-oh of the squared displacement at the identity has the same
infinitesimal average. Finite fourth moments discard the complement of the
neighborhood where the quadratic remainder is small. -/
theorem rotationHeat_derivative_of_quadratic_match (hn : 0 < n)
    {F Q : TensorRotationGroup n → ℝ} (hF : Continuous F)
    (hQ : Q ∈ RotationPolynomial (EuclideanSpace.basisFun (Fin (n+2)) ℝ))
    (hMatch : ∀ ε > 0, ∃ δ > 0, ∀ g, rotationDisplacementSquared n g < δ →
      |F g - Q g| ≤ ε * rotationDisplacementSquared n g) :
    HasDerivWithinAt (fun t : ℝ => ∫ g, F g ∂tensorHeatLaw n hn (Real.toNNReal t))
      (rotationLaplacian (EuclideanSpace.basisFun (Fin (n+2)) ℝ) n Q (1 : TensorRotationGroup n))
      (Ici 0) 0 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let D := rotationDisplacementSquared n
  let μ := fun t : ℝ => tensorHeatLaw n hn (Real.toNNReal t)
  let M2 := fun t => ∫ g, D g ∂μ t
  let M4 := fun t => ∫ g, D g ^ 2 ∂μ t
  let R := fun t => ∫ g, F g - Q g ∂μ t
  have hQc : Continuous Q := (rotationPolynomial_regular e hQ).1
  have hDc : Continuous D := (rotationPolynomial_regular e (rotationDisplacementSquared_polynomial n)).1
  have hμ0 : μ 0 = Measure.dirac (1 : TensorRotationGroup n) := by
    unfold μ
    rw [Real.toNNReal_zero,tensorHeatLaw_zero hn]
  have hD0 : D 1 = 0 := rotationDisplacementSquared_one n
  have hM20 : M2 0 = 0 := by unfold M2; rw [hμ0,integral_dirac,hD0]
  have hM40 : M4 0 = 0 := by unfold M4; rw [hμ0,integral_dirac,hD0]; norm_num
  have hR0 : R 0 = 0 := by
    obtain ⟨δ,hδ,hδ'⟩ := hMatch 1 zero_lt_one
    have hh := hδ' 1 (show D 1 < δ from hD0.symm ▸ hδ)
    change |F 1 - Q 1| ≤ 1 * D 1 at hh
    rw [hD0,mul_zero, abs_nonpos_iff] at hh
    unfold R
    rw [hμ0,integral_dirac,hh]
  obtain ⟨d,hd⟩ := rotationHeat_second_displacement_derivative hn
  have hM2 : Tendsto (fun t => M2 t / t) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    have he := hasDerivWithinAt_zero_iff_right_quotient.mp
      (show HasDerivWithinAt M2 d (Ici 0) 0 from hd)
    simpa only [hM20,sub_zero] using he
  have hM4 : Tendsto (fun t => M4 t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have he := hasDerivWithinAt_zero_iff_right_quotient.mp
      (show HasDerivWithinAt M4 0 (Ici 0) 0 from rotationHeat_fourth_displacement_derivative_zero hn)
    simpa only [hM40,sub_zero] using he
  obtain ⟨B,hB⟩ := (isCompact_univ (X := TensorRotationGroup n)).exists_bound_of_continuousOn
    (hF.sub hQc).continuousOn
  let B' := max 0 B
  let C := |d|+1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hlim : Tendsto (fun t => R t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let a := ε/(2*C)
    have ha : 0 < a := div_pos hε (by positivity)
    obtain ⟨δ,hδ,hδ'⟩ := hMatch a ha
    let c := B'/δ^2
    have hc : 0 ≤ c := div_nonneg (le_max_left _ _) (sq_nonneg _)
    have hBound (g : TensorRotationGroup n) : |F g - Q g| ≤ a*D g + c*D g^2 := by
      have hD : 0 ≤ D g := rotationDisplacementSquared_nonneg g
      by_cases hg : D g < δ
      · exact (hδ' g hg).trans (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _)))
      · have hb : |F g - Q g| ≤ B' := (hB g (mem_univ _)).trans (le_max_right _ _)
        have hP := pow_le_pow_left₀ hδ.le (le_of_not_gt hg) 2
        have hh := mul_le_mul_of_nonneg_left hP hc
        have he : c * δ^2 = B' := div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')
        rw [he] at hh
        exact hb.trans (hh.trans (le_add_of_nonneg_left (mul_nonneg ha.le hD)))
    have hQBound : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (M2 t/t) d < 1 :=
      (Metric.tendsto_nhds.mp hM2) 1 zero_lt_one
    have hProd : Tendsto (fun t => c*(M4 t/t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hM4
    have hNear : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [hQBound, (Metric.tendsto_nhds.mp hProd) (ε/2) (half_pos hε),hNear] with t h₂ h₄ ht
    have he : (∫ g, a * D g + c * D g ^ 2 ∂μ t) = a*M2 t+c*M4 t := by
      have hI : Integrable (D : TensorRotationGroup n → ℝ) (μ t) :=
        hDc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hJ : Integrable (fun g : TensorRotationGroup n => D g ^ 2) (μ t) :=
        (hDc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_add (hI.const_mul a) (hJ.const_mul c),integral_const_mul,integral_const_mul]
    have hi : Integrable (fun g : TensorRotationGroup n => |F g - Q g|) (μ t) :=
      (hF.sub hQc).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun g : TensorRotationGroup n => a*D g+c*D g^2) (μ t) :=
      ((hDc.const_mul a).add ((hDc.pow 2).const_mul c)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hA : |R t| ≤ a*M2 t+c*M4 t := by
      exact (abs_integral_le_integral_abs).trans ((integral_mono hi hj hBound).trans_eq he)
    have h₂' : M2 t/t ≤ C := by
      rw [Real.dist_eq] at h₂
      have h := abs_sub_le (M2 t/t) d 0
      simp only [sub_zero] at h
      linarith only [h₂,h,le_abs_self (M2 t/t)]
    have h₄' : c*(M4 t/t) < ε/2 := by
      rw [dist_zero_right,Real.norm_eq_abs] at h₄
      exact (le_abs_self _).trans_lt h₄
    have haC : a*C = ε/2 := by
      dsimp only [a]
      field_simp
    rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos ht]
    calc
      _ ≤ a*(M2 t/t)+c*(M4 t/t) := by
        rw [← mul_div_assoc,← mul_div_assoc,← add_div]
        exact (div_le_div_iff_of_pos_right ht).2 hA
      _ < ε := by linarith only [mul_le_mul_of_nonneg_left h₂' ha.le,h₄',haC]
  have hRD : HasDerivWithinAt R 0 (Ici 0) 0 := by
    apply hasDerivWithinAt_zero_iff_right_quotient.mpr
    simpa only [hR0,sub_zero] using hlim
  have hQD := rotationMoment_hasDerivWithinAt e (show 0 < (n : ℝ) by exact_mod_cast hn)
    hQ (show (0 : ℝ) ≤ 0 from le_rfl)
  have hQ0 : (∫ g, rotationLaplacian e n Q g ∂μ 0) =
      rotationLaplacian e n Q (1 : TensorRotationGroup n) := by rw [hμ0,integral_dirac]
  change HasDerivWithinAt (fun t => ∫ g, Q g ∂μ t)
    (∫ g, rotationLaplacian e n Q g ∂μ 0) (Ici 0) 0 at hQD
  rw [hQ0] at hQD
  have hSum : (fun t => ∫ g, F g ∂μ t) = fun t => R t + ∫ g, Q g ∂μ t := by
    funext t
    have hF' : Integrable F (μ t) := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hQ' : Integrable Q (μ t) := hQc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold R
    rw [integral_sub hF' hQ',sub_add_cancel]
  rw [hSum]
  have h := hRD.add hQD
  change HasDerivWithinAt (fun t => R t + ∫ g, Q g ∂μ t)
    (0 + rotationLaplacian e n Q (1 : TensorRotationGroup n)) (Ici 0) 0 at h
  rwa [zero_add] at h

end YauGap.Geometry
