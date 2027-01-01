module

public import Gap.Angular.AtomicRotationSteps
public import Gap.Angular.CenteredExponential

open Filter MeasureTheory NormedSpace
open scoped Topology

@[expose] public section

namespace YauGap

variable {Γ ι E : Type*} [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  [MeasurableSingletonClass Γ] [Monoid Γ] [Fintype ι] [Nonempty ι]
  [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

/-- The rescaled generator of the signed rotation step has the correct
second-order limit in each finite continuous representation. -/
theorem symmetricAtomicStep_generator_limit
    (step : ι → ℝ → Γ) (m : Γ →* E) (hm : Continuous m) (D : ι → E) {n : ℝ} (hn : 0 < n)
    (hD : ∀ i s, m (step i s) = exp (s • D i)) :
    Tendsto
      (fun h : ℝ ↦ ((Fintype.card ι : ℝ) / (n*h^2)) •
        ((∫ g, m g ∂symmetricAtomicStep step h) - 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((1/(2*n)) • ∑ i, (D i)^2)) := by
  let count : ℝ := Fintype.card ι
  have hc : 0 < count := by
    dsimp [count]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hCoeff (h : ℝ) (hh : h ≠ 0) :
      count / (n*h^2) * (1 / (2*count)) = (1 / (2*n)) * (h^2)⁻¹ := by
    field_simp
  have hOne : (∑ _ : ι, (2 : E)) = (2*count) • (1 : E) := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    change count • (2 : E) = _
    rw [show (2 : E) = (2 : ℝ) • (1 : E) by simp [two_smul, one_add_one_eq_two],
      smul_smul, mul_comm count]
  have hNormalize : (1 / (2*count)) • ((2*count) • (1 : E)) = 1 := by
    rw [smul_smul, one_div, inv_mul_cancel₀ (by positivity : 2*count ≠ 0), one_smul]
  have hEq (h : ℝ) (hh : h ≠ 0) :
      (count / (n*h^2)) • ((∫ g, m g ∂symmetricAtomicStep step h) - 1) =
      (1/(2*n)) • ∑ i, (h^2)⁻¹ • (exp (h • D i) + exp (-h • D i) - 2) := by
    rw [integral_symmetricAtomicStep step h m hm]
    simp only [hD]
    change (count / (n*h^2)) • ((1 / (2*count)) • _ - _) = _
    rw [← hNormalize, ← smul_sub, smul_smul, hCoeff h hh, ← smul_smul,
      ← Finset.smul_sum, Finset.sum_sub_distrib, hOne]
  have hv : Tendsto (fun h : ℝ ↦ ∑ i, (h^2)⁻¹ • (exp (h • D i) + exp (-h • D i) - 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (∑ i, (D i)^2)) :=
    tendsto_finsetSum _ (fun i _ ↦ centered_exp_tendsto (D i))
  refine (hv.const_smul (1 / (2*n))).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ))] with h hh
  exact (hEq h hh).symm

end YauGap
