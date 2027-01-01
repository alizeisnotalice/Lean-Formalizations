module
public import Gap.Core.Heat

/-! # Proposition 2.2. Absolute heat density for singular stationary stresses -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace YauGap.Paper
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Recovery

variable {n : ℕ}

def heatMass (τ : Measure (Amb n)) (t : ℝ) (x : Amb n) : ℝ :=
  ∫ y, kernel n t x y ∂τ

theorem heatMass_weighted {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {t : ℝ} (ht : 0 < t) (x : Amb n) :
    heatMass (weighted ρ) t x = heatApply (kernel n) t ρ x := by
  rw [heatMass, weighted_integral_eq_mul h, heatApply, ite_eq_right ht.ne']
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem scaled_order {τ : Measure (Amb n)} {A : Amb n → End n} (hn : 0 < n) (h : IsStress τ A)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {t v : ℝ} (ht : 0 < t) (hv : t ≤ v) :
    heatMass τ t x ≤ Real.sqrt (v/t) * heatMass τ v x := by
  have he : Real.sqrt t * heatMass τ t x ≤ Real.sqrt v * heatMass τ v x :=
    mass_monotone hn h hx (mem_Ioi.mpr ht) (mem_Ioi.mpr (ht.trans_le hv)) hv
  rw [Real.sqrt_div (ht.trans_le hv).le, div_mul_eq_mul_div,
    le_div_iff₀ (Real.sqrt_pos.mpr ht), mul_comm]
  exact he

/-- The numerical constant 3 is independent of n, of the probability and
of the endomorphism field. The density here uses the initial measure itself. -/
theorem proposition_2_2 :
    ∀ n : ℕ, 2 ≤ n →
      IsRoundHeatKernel (kernel n) ∧ RoundHeatJointLaplacian (kernel n) ∧
      ∀ (τ : Measure (Amb n)) (A : Amb n → End n), IsStress τ A →
      ∀ x : Amb n, ‖x‖ = Real.sqrt n →
        (∀ t : ℝ, 0 < t → t ≤ 2 → |heatMass τ t x| ≤ 3 / Real.sqrt t) ∧
        MonotoneOn (fun t => Real.sqrt t * heatMass τ t x) (Ioi 0) ∧
        ∀ t v : ℝ, 0 < t → t ≤ v → heatMass τ t x ≤ Real.sqrt (v/t) * heatMass τ v x := by
  intro n hn
  have hn' : 0 < n := by omega
  refine ⟨actual_heat_kernel hn',joint_laplacian hn',?_⟩
  intro τ A h x hx
  refine ⟨?_,mass_monotone hn' h hx, fun _ _ ht hv => scaled_order hn' h hx ht hv⟩
  intro t ht ht2
  rw [heatMass,abs_of_nonneg (mass_nonneg hn' h hx ht)]
  exact mass_upper hn' h hx ht ht2

end YauGap.Paper
