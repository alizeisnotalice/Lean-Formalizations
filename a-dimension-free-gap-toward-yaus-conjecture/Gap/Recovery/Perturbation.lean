module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

namespace YauGap.Recovery

open BoundedContinuousFunction Set
open scoped NNReal

/-- Positive perturbation equation of §9.5 on the actual Banach space of
bounded continuous real functions. The positive operator is the integrated
heat operator on the density, divided by the scale. -/
theorem positivePerturbation_fixedPoint {M : Type*} [TopologicalSpace M]
    (J : (M →ᵇ ℝ) →L[ℝ] (M →ᵇ ℝ)) (V : M →ᵇ ℝ) (κ q : ℝ)
    (hMonotone : ∀ f g : M →ᵇ ℝ, (∀ x, f x ≤ g x) → ∀ x, J f x ≤ J g x)
    (hV : ∀ x, 0 ≤ V x) (hκ : 0 ≤ κ) (hq : 0 ≤ q)
    (hSmall : κ * q ≤ 1 / 2) (hPotential : ∀ x, J V x ≤ q) :
    ∃ U : M →ᵇ ℝ, U = J (V * (1 + κ • U)) ∧
      (∀ x, 0 ≤ U x ∧ U x ≤ 2 * q) ∧
      ∀ x, V x ≤ (V * (1 + κ • U)) x ∧ (V * (1 + κ • U)) x ≤ 2 * V x := by
  have hPositive (f : M →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (x : M) : 0 ≤ J f x := by
    simpa using hMonotone 0 f (by simpa using hf) x
  have hNorm (f : M →ᵇ ℝ) : ‖J (V * f)‖ ≤ q * ‖f‖ := by
    rw [BoundedContinuousFunction.norm_le (mul_nonneg hq (norm_nonneg _))]
    intro x
    have hAbove : J (V * f) x ≤ ‖f‖ * J V x := by
      simpa using hMonotone (V * f) (‖f‖ • V) (fun y => by
        change V y * f y ≤ ‖f‖ * V y
        rw [mul_comm ‖f‖]
        exact mul_le_mul_of_nonneg_left (apply_le_norm f y) (hV y)) x
    have hBelow : -‖f‖ * J V x ≤ J (V * f) x := by
      simpa using hMonotone ((-‖f‖) • V) (V * f) (fun y => by
        change -‖f‖ * V y ≤ V y * f y
        rw [mul_comm (-‖f‖)]
        exact mul_le_mul_of_nonneg_left (neg_norm_le_apply f y) (hV y)) x
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · calc
        _ = -‖f‖ * q := by ring
        _ ≤ _ := mul_le_mul_of_nonpos_left (hPotential x) (neg_nonpos.mpr (norm_nonneg f))
        _ ≤ _ := hBelow
    · exact hAbove.trans (by
        rw [mul_comm q]
        exact mul_le_mul_of_nonneg_left (hPotential x) (norm_nonneg f))
  let D : Set (M →ᵇ ℝ) := {f | ∀ x, 0 ≤ f x ∧ f x ≤ 2 * q}
  let F : (M →ᵇ ℝ) → (M →ᵇ ℝ) := fun f => J (V * (1 + κ • f))
  have hDClosed : IsClosed D := by
    have hD : D = ⋂ x : M, (fun f : M →ᵇ ℝ => f x) ⁻¹' Set.Icc 0 (2 * q) := by
      ext f
      simp [D]
    rw [hD]
    exact isClosed_iInter fun x => isClosed_Icc.preimage (lipschitz_eval_const x).continuous
  have hCharge (f : M →ᵇ ℝ) (hf : f ∈ D) (x : M) :
      V x ≤ (V * (1 + κ • f)) x ∧ (V * (1 + κ • f)) x ≤ 2 * V x := by
    have hfx : 0 ≤ f x ∧ f x ≤ 2 * q := hf x
    have hLo : 0 ≤ κ * f x := mul_nonneg hκ hfx.1
    have hUp : κ * f x ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hfx.2 hκ
      nlinarith only [h, hSmall]
    change V x ≤ V x * (1 + κ * f x) ∧ V x * (1 + κ * f x) ≤ 2 * V x
    constructor <;> nlinarith [mul_nonneg (hV x) hLo,
      mul_nonneg (hV x) (sub_nonneg.mpr hUp)]
  have hMaps : MapsTo F D D := by
    intro f hf x
    constructor
    · exact hPositive _ (fun y => (hV y).trans (hCharge f hf y).1) x
    · have h := hMonotone (V * (1 + κ • f)) ((2 : ℝ) • V)
        (fun y => (hCharge f hf y).2) x
      change J (V * (1 + κ • f)) x ≤ 2 * q
      have h2 : J ((2 : ℝ) • V) x = 2 * J V x := by simp
      rw [h2] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hPotential x) (by norm_num))
  have hContract : ContractingWith (1 / 2 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro f g
    rw [dist_eq_norm, dist_eq_norm]
    change ‖J (V * (1 + κ • f)) - J (V * (1 + κ • g))‖ ≤ (1 / 2 : ℝ) * ‖f - g‖
    have hDiff : V * (1 + κ • f) - V * (1 + κ • g) = κ • (V * (f - g)) := by
      ext x
      change V x * (1 + κ * f x) - V x * (1 + κ * g x) = κ * (V x * (f x - g x))
      ring
    rw [← map_sub, hDiff, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ]
    calc
      _ ≤ κ * (q * ‖f - g‖) := mul_le_mul_of_nonneg_left (hNorm _) hκ
      _ = (κ * q) * ‖f - g‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)
  have hRestrict : ContractingWith (1 / 2 : ℝ≥0) (hMaps.restrict F D D) :=
    ⟨hContract.1, LipschitzWith.of_dist_le_mul fun x y => hContract.2.dist_le_mul x.val y.val⟩
  have hZero : (0 : M →ᵇ ℝ) ∈ D := by
    intro x
    simpa using hq
  obtain ⟨U, hU, hFixed, -, -⟩ :=
    hRestrict.exists_fixedPoint' hDClosed.isComplete hMaps hZero (edist_ne_top _ _)
  exact ⟨U, hFixed.symm, hU, hCharge U hU⟩

/-- The favourable intrinsic gradient term in the positive-perturbation
argument. The numbers are evaluations of the same positive bilinear form
on dU and dV, so the only required pointwise information is its
Cauchy–Schwarz inequality. -/
theorem positivePerturbation_energy_cross
    (κ V c uEnergy vEnergy mixed : ℝ) (hκ : 0 < κ) (hV : 0 ≤ V)
    (hc : 0 ≤ c ∧ c ≤ 2) (hu : 0 ≤ uEnergy) (hv : 0 ≤ vEnergy)
    (hCS : mixed ^ 2 ≤ uEnergy * vEnergy)
    (hZero : V = 0 → mixed = 0) :
    -2 * (c * mixed + κ * V * uEnergy) ≤
      -(κ * V * uEnergy) + (4 / κ) * (vEnergy / V) := by
  by_cases h : V = 0
  · simp [h, hZero h]
  have hV' : 0 < V := lt_of_le_of_ne hV (Ne.symm h)
  have hκV : 0 < κ * V := mul_pos hκ hV'
  have hSquare :
      (-(c * mixed)) ^ 2 ≤ (κ * V * uEnergy) * (c ^ 2 * vEnergy / (κ * V)) := by
    rw [neg_sq, mul_pow]
    calc
      _ ≤ c ^ 2 * (uEnergy * vEnergy) := mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ = _ := by field_simp
  have hYoung := two_mul_le_add_of_sq_le_mul
    (mul_nonneg hκV.le hu) (div_nonneg (mul_nonneg (sq_nonneg c) hv) hκV.le) hSquare
  have hcSq : c ^ 2 ≤ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc.2)
      (add_nonneg hc.1 (show (0 : ℝ) ≤ 2 by norm_num))]
  have hUpper : c ^ 2 * vEnergy / (κ * V) ≤ (4 / κ) * (vEnergy / V) := by
    rw [show (4 / κ) * (vEnergy / V) = 4 * vEnergy / (κ * V) by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcSq hv) hκV.le
  linarith

/-- The absorption needed in (M.39), after the angular energy and curl
estimates. The output constant is uniform for every 0 < q ≤ 1. -/
theorem positivePerturbation_absorption
    (q C I D M E : ℝ) (T : ℝ → ℝ) (hq : 0 < q) (hqLe : q ≤ 1) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hT : ∀ κ > 0, 0 ≤ T κ)
    (hBound : ∀ κ > 0, κ * q ≤ 1 / 2 →
      I ≤ C * D + C * q * M + (C * q * κ ^ 2 - κ) * T κ + 4 / κ * E) :
    I ≤ C * D + (16 * (C + 1)) * Real.sqrt q * (M + E) := by
  let r := Real.sqrt q
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hrSq : r ^ 2 = q := Real.sq_sqrt hq.le
  have hrLe : r ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by simpa using hqLe⟩
  let κ := 1 / (4 * (C + 1) * r)
  have hDen : 0 < 4 * (C + 1) * r := by positivity
  have hκ : 0 < κ := by unfold κ; positivity
  have hκq : κ * q ≤ 1 / 2 := by
    unfold κ
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hDen]
    rw [← hrSq]
    nlinarith [mul_nonneg hC hr.le, mul_nonneg hr.le (sub_nonneg.mpr hrLe)]
  have hAbsorb : C * q * κ ^ 2 - κ ≤ 0 := by
    have hκqC : C * q * κ ≤ 1 := by
      unfold κ
      rw [← mul_div_assoc, div_le_iff₀ hDen, ← hrSq]
      nlinarith only [mul_nonneg (mul_nonneg hC hr.le) (sub_nonneg.mpr hrLe),
        mul_nonneg hC hr.le, hr.le]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hκqC) hκ.le]
  have hV0 : (C * q * κ ^ 2 - κ) * T κ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hAbsorb (hT κ hκ)
  have hInv : 4 / κ = 16 * (C + 1) * r := by
    unfold κ
    field_simp
    ring
  have hM' : C * q * M ≤ 16 * (C + 1) * r * M := by
    apply mul_le_mul_of_nonneg_right _ hM
    rw [← hrSq]
    nlinarith only [mul_nonneg (mul_nonneg hC hr.le) (sub_nonneg.mpr hrLe),
      mul_nonneg hC hr.le, hr.le]
  have h := hBound κ hκ hκq
  rw [hInv] at h
  change I ≤ C * D + 16 * (C + 1) * r * (M + E)
  nlinarith only [h, hV0, hM']

end YauGap.Recovery
