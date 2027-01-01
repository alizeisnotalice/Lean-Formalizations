module

public import Gap.Angular.DyadicPairingAssembly

open MeasureTheory Filter InnerProductSpace Set
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap

theorem cutoffMultiplier_sum_sq_le {χ : ℝ → ℝ}
    (hsupp : ∀ u, 2 < |u| → χ u = 0) (hc : ∀ u, |χ u| ≤ 1) {j : ℕ} (hj : 0 < j)
    (S : Finset ℤ) (v : ℝ) :
    (∑ l ∈ S, (cutoffMultiplier χ j l v)^2) ≤ 4*(j : ℝ)+1 := by
  classical
  let U := maskIndices j (Real.logb 2 |v|)
  let cost l := (cutoffMultiplier χ j l v)^2
  have hZero (l : ℤ) (hl : l ∉ U) : cost l = 0 := by
    change (cutoffMultiplier χ j l v)^2 = 0
    rw [show cutoffMultiplier χ j l v = 0 from cutoff_zero_outside_maskIndices hsupp hj hl]
    norm_num
  have hEq : (∑ l ∈ S ∩ U, cost l) = ∑ l ∈ S, cost l := by
    apply Finset.sum_subset Finset.inter_subset_left
    exact fun l hl ho ↦ hZero l (fun hh ↦ ho (Finset.mem_inter.mpr ⟨hl,hh⟩))
  rw [← hEq]
  calc
    _ ≤ ∑ _l ∈ S ∩ U, (1 : ℝ) := Finset.sum_le_sum (fun l _ ↦ by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hc ((Real.logb 2 |v|-(l : ℝ))/j)) 2
      simpa only [sq_abs,one_pow,cutoffMultiplier,cost] using hh)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      have hh := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := U))
      rw [show U.card = 4*j+1 from card_maskIndices j _] at hh
      exact_mod_cast hh

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem amplitudeMaskAggregate_norm_le (u aS : Lp ℝ 2 μ) {χ : ℝ → ℝ}
    (hsupp : ∀ u, 2 < |u| → χ u = 0) (hc : ∀ u, |χ u| ≤ 1) {j : ℕ} (hj : 0 < j)
    (S : Finset ℤ) (hA : aS =ᵐ[μ] fun x ↦ amplitudeMaskAggregate χ j S (u x)) :
    ‖aS‖ ≤ (4*(j : ℝ)+1)*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hA] with x hx
  change ‖aS x‖ ≤ _
  rw [hx,amplitudeMaskAggregate,norm_mul,Real.norm_eq_abs,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (cutoffMultiplier_sum_sq_le hsupp hc hj S (u x)) (abs_nonneg _)

theorem amplitudeMasks_mass_pairing (u aS : Lp ℝ 2 μ) (z : ℤ → Lp ℝ 2 μ) {χ : ℝ → ℝ}
    {j : ℕ} (S : Finset ℤ) (hA : aS =ᵐ[μ] fun x ↦ amplitudeMaskAggregate χ j S (u x))
    (hZ : ∀ l, z l =ᵐ[μ] fun x ↦ amplitudeMask χ j l (u x)) :
    (∑ l ∈ S, ‖z l‖^2) = ⟪aS,u⟫_ℝ := by
  have hIntegrable (l : ℤ) : Integrable (fun x ↦ (z l x)^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (Lp.memLp (z l)).integrable_norm_pow (p := 2) (by simp)
  have hNorm (l : ℤ) : ‖z l‖^2 = ∫ x, (z l x)^2 ∂μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      Selection.lp_norm_sq_eq_of_ae (z l) _ (EventuallyEq.rfl : z l =ᵐ[μ] (z l : X → ℝ))
  simp only [hNorm]
  rw [← integral_finsetSum S (fun l _ ↦ hIntegrable l),L2.inner_def]
  apply integral_congr_ae
  have hAll := (ae_ball_iff S.finite_toSet.countable).mpr (fun l _ ↦ hZ l)
  filter_upwards [hA,hAll] with x hx hX
  change (∑ l ∈ S, (z l x)^2) = u x * aS x
  rw [hx,amplitudeMaskAggregate,← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [hX l hl,amplitudeMask_eq_mul]
  ring

end YauGap
