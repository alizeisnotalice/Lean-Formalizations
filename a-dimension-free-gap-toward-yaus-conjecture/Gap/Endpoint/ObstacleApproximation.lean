module

public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace YauGap.Endpoint

/-- Pointwise clipping for the two obstacle signs, before the common
resolvent is applied. -/
theorem two_sign_obstacle_clipping {q positiveError negativeError θ : ℝ}
    (hp : 0 ≤ positiveError) (hn : 0 ≤ negativeError) (hθ : 0 ≤ θ) :
    let plus := max (q - positiveError - 2 * θ) 0
    let minus := max (-q - negativeError - 2 * θ) 0
    plus * minus = 0 ∧ plus + minus ≤ |q| ∧
      |plus - minus - q| ≤ positiveError + negativeError + 2 * θ := by
  dsimp only
  by_cases hq : 0 ≤ q
  · rw [max_eq_right (show -q - negativeError - 2 * θ ≤ 0 by linarith),
      abs_of_nonneg hq, mul_zero, add_zero, sub_zero]
    have hhi : max (q - positiveError - 2 * θ) 0 ≤ q := max_le (by linarith) hq
    have hlo := le_max_left (q - positiveError - 2 * θ) 0
    rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
    exact ⟨rfl, hhi, by linarith⟩
  · have hq' := le_of_not_ge hq
    rw [max_eq_right (show q - positiveError - 2 * θ ≤ 0 by linarith),
      abs_of_nonpos hq', zero_mul, zero_add, zero_sub]
    have hhi : max (-q - negativeError - 2 * θ) 0 ≤ -q := max_le (by linarith) (by linarith)
    have hlo := le_max_left (-q - negativeError - 2 * θ) 0
    rw [abs_of_nonneg (show 0 ≤ -max (-q - negativeError - 2 * θ) 0 - q by linarith)]
    exact ⟨rfl, hhi, by linarith⟩

open scoped ContinuousMap

/-- The obstacle residual inequality before applying the positive resolvent
implies `P e ≤ 2 e`, the factor used in (P:8). -/
theorem resolvent_residual_le_twice {Ω : Type*} [TopologicalSpace Ω]
    (P : C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ)) (hP : Monotone P)
    {residual precursor : C(Ω, ℝ)}
    (hprecursor : P precursor = residual) (horder : (1 / 2 : ℝ) • residual ≤ precursor) :
    P residual ≤ (2 : ℝ) • residual := by
  have h := hP horder
  rw [map_smul, hprecursor] at h
  intro x
  have hpoint := h x
  change (1 / 2 : ℝ) * P residual x ≤ residual x at hpoint
  change P residual x ≤ 2 * residual x
  linarith

/-- Applying the common positive, constant-preserving resolvent to the
clipped signed obstacle gives the pointwise estimate (P:8), with an explicit
allowance for the action of the resolvent on the original approximation. -/
theorem signed_obstacle_resolvent_error {Ω : Type*} [TopologicalSpace Ω]
    (P : C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ)) (hP : Monotone P)
    (hconst : ∀ c : ℝ, P (ContinuousMap.const Ω c) = ContinuousMap.const Ω c)
    {positiveError negativeError G q : C(Ω, ℝ)} {θ perturbation : ℝ}
    (hclip : ∀ x, |G x - q x| ≤ positiveError x + negativeError x + 2 * θ)
    (hplus : P positiveError ≤ (2 : ℝ) • positiveError)
    (hminus : P negativeError ≤ (2 : ℝ) • negativeError)
    (hperturb : ∀ x, |P q x - q x| ≤ perturbation) :
    ∀ x, |P G x - q x| ≤ 2 * (positiveError x + negativeError x) + 2 * θ + perturbation := by
  let C := ContinuousMap.const Ω (2 * θ)
  have hupper : G - q ≤ positiveError + negativeError + C := fun x =>
    (abs_le.mp (hclip x)).2
  have hlower : q - G ≤ positiveError + negativeError + C := by
    intro x
    have h := (abs_le.mp (hclip x)).1
    change q x - G x ≤ positiveError x + negativeError x + 2 * θ
    linarith
  have hu := hP hupper
  have hl := hP hlower
  rw [map_sub, map_add, map_add, hconst] at hu hl
  intro x
  have hux := hu x
  have hlx := hl x
  change P G x - P q x ≤ P positiveError x + P negativeError x + 2 * θ at hux
  change P q x - P G x ≤ P positiveError x + P negativeError x + 2 * θ at hlx
  have hp := hplus x
  have hn := hminus x
  change P positiveError x ≤ 2 * positiveError x at hp
  change P negativeError x ≤ 2 * negativeError x at hn
  have hcomparison : |P G x - P q x| ≤ 2 * (positiveError x + negativeError x) + 2 * θ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |P G x - q x| ≤ |P G x - P q x| + |P q x - q x| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (P G x - P q x) (P q x - q x)
    _ ≤ 2 * (positiveError x + negativeError x) + 2 * θ + perturbation :=
      add_le_add hcomparison (hperturb x)

/-- The positive tail marker dominates the absolute value of every high
resolvent in its list. This is the positivity step ruling out the return of
high-amplitude inputs to the support of a coefficient in (P:12). -/
theorem resolvent_tail_marker_dominates {Ω ι : Type*} [TopologicalSpace Ω]
    (P : C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ)) (hP : Monotone P)
    (high : Finset ι) (G : ι → C(Ω, ℝ)) {i : ι} (hi : i ∈ high) :
    let absolute (j : ι) : C(Ω, ℝ) := ⟨fun x => |G j x|, (G j).continuous.abs⟩
    ∀ x, |P (G i) x| ≤ P (∑ j ∈ high, absolute j) x := by
  let absolute (j : ι) : C(Ω, ℝ) := ⟨fun x => |G j x|, (G j).continuous.abs⟩
  change ∀ x, |P (G i) x| ≤ P (∑ j ∈ high, absolute j) x
  classical
  have hSingle : absolute i ≤ ∑ j ∈ high, absolute j := by
    intro x
    change (ContinuousMap.evalAlgHom ℝ ℝ x) (absolute i) ≤
      (ContinuousMap.evalAlgHom ℝ ℝ x) (∑ j ∈ high, absolute j)
    rw [map_sum]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (G j x)) hi
  have hpos : G i ≤ absolute i := fun x => le_abs_self (G i x)
  have hneg : -G i ≤ absolute i := fun x => neg_le_abs (G i x)
  have hposP := hP (hpos.trans hSingle)
  have hnegP := hP (hneg.trans hSingle)
  rw [map_neg] at hnegP
  intro x
  have h := hnegP x
  change -P (G i) x ≤ P (∑ j ∈ high, absolute j) x at h
  exact abs_le.mpr ⟨by linarith, hposP x⟩

/-- Choose one positive coefficient per approximation order, independent of
the final truncation order, controlling both the budget and the summed norm
requirements in (P:9). -/
theorem exists_summable_order_coefficients (budget : ℕ → ℝ) (hbudget : ∀ j, 0 ≤ budget j) :
    ∃ c : ℕ → ℝ, ∀ j, 0 < c j ∧ c j ≤ 1 ∧
      c j * budget j ≤ (1 / 2 : ℝ) ^ j ∧
      Real.sqrt (c j) * budget j ≤ (1 / 2 : ℝ) ^ j := by
  let b (j : ℕ) := (1 / 2 : ℝ) ^ j / (1 + budget j)
  have hpos (j : ℕ) : 0 < b j := div_pos (by positivity) (by linarith [hbudget j])
  have hbOne (j : ℕ) : b j ≤ 1 := by
    have hpow : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    apply (div_le_iff₀ (by linarith [hbudget j] : 0 < 1 + budget j)).2
    rw [one_mul]
    linarith [hbudget j]
  have hbudget' (j : ℕ) : b j * budget j ≤ (1 / 2 : ℝ) ^ j := by
    change ((1 / 2 : ℝ) ^ j / (1 + budget j)) * budget j ≤ _
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith [hbudget j] : 0 < 1 + budget j)).2
    exact mul_le_mul_of_nonneg_left (by linarith [hbudget j]) (by positivity)
  refine ⟨fun j => b j ^ 2, fun j => ⟨sq_pos_of_pos (hpos j), ?_, ?_, ?_⟩⟩
  · exact pow_le_one₀ (hpos j).le (hbOne j)
  · have hsq : b j ^ 2 ≤ b j := by
      rw [pow_two]
      exact mul_le_of_le_one_right (hpos j).le (hbOne j)
    exact (mul_le_mul_of_nonneg_right hsq (hbudget j)).trans (hbudget' j)
  · rw [Real.sqrt_sq (hpos j).le]
    exact hbudget' j

end YauGap.Endpoint
