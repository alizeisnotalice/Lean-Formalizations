module

public import Gap.Recovery.Perturbation
public import Gap.Endpoint.ActualRoundHeatMaps
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public noncomputable section

namespace YauGap.Recovery

open Endpoint Metric Set BoundedContinuousFunction
open scoped ContinuousMap

theorem positiveBoundedMap_norm_le {M : Type*} [TopologicalSpace M]
    (J : (M →ᵇ ℝ) →ₗ[ℝ] (M →ᵇ ℝ))
    (hMono : ∀ f g : M →ᵇ ℝ, (∀ x, f x ≤ g x) → ∀ x, J f x ≤ J g x)
    (f : M →ᵇ ℝ) : ‖J f‖ ≤ ‖J 1‖ * ‖f‖ := by
  rw [BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro x
  have hUp := hMono f (‖f‖ • (1 : M →ᵇ ℝ))
    (fun y => by simpa using BoundedContinuousFunction.apply_le_norm f y) x
  have hDown := hMono ((-‖f‖) • (1 : M →ᵇ ℝ)) f
    (fun y => by simpa using BoundedContinuousFunction.neg_norm_le_apply f y) x
  simp only [map_smul, smul_apply, smul_eq_mul] at hUp hDown
  have hJ := BoundedContinuousFunction.apply_le_norm (J 1) x
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have h := mul_le_mul_of_nonpos_left hJ (neg_nonpos.mpr (norm_nonneg f))
    linarith only [h, hDown]
  · have h := mul_le_mul_of_nonneg_left hJ (norm_nonneg f)
    linarith only [h, hUp]

theorem roundSupport_compactSpace (n : ℕ) : CompactSpace (RoundSupport n) := by
  change CompactSpace (↑{x : Amb n | ‖x‖ = Real.sqrt n})
  apply isCompact_iff_compactSpace.mp
  have hS : {x : Amb n | ‖x‖ = Real.sqrt n} = sphere 0 (Real.sqrt n) := by
    ext x
    exact mem_sphere_zero_iff_norm.symm
  rw [hS]
  exact isCompact_sphere _ _

def roundWeightedPrimitive {n : ℕ} (hn : 0 < n) {l : ℝ} (hl : 0 ≤ l) (s : ℝ)
    (ρ : C(RoundSupport n, ℝ)) : C(RoundSupport n, ℝ) →ₗ[ℝ] C(RoundSupport n, ℝ) where
  toFun u := s⁻¹ • roundHeatPrimitiveMap hn hl (ρ * u)
  map_add' u v := by rw [mul_add, map_add, smul_add]
  map_smul' a u := by
    have he : ρ * (a • u) = a • (ρ * u) := by
      ext x
      change ρ x * (a * u x) = a * (ρ x * u x)
      ring
    change s⁻¹ • roundHeatPrimitiveMap hn hl (ρ * (a • u)) =
      a • (s⁻¹ • roundHeatPrimitiveMap hn hl (ρ * u))
    rw [he, map_smul, smul_smul, smul_smul, mul_comm (s⁻¹) a]

theorem roundWeightedPrimitive_monotone {n : ℕ} (hn : 0 < n) {l : ℝ} (hl : 0 ≤ l)
    {s : ℝ} (hs : 0 ≤ s) {ρ : C(RoundSupport n, ℝ)} (hρ : ∀ x, 0 ≤ ρ x) :
    Monotone (roundWeightedPrimitive hn hl s ρ) := by
  intro u v huv x
  have hMul : ρ * u ≤ ρ * v := fun y => mul_le_mul_of_nonneg_left (huv y) (hρ y)
  exact mul_le_mul_of_nonneg_left (roundHeatPrimitiveMap_monotone hn hl hMul x) (inv_nonneg.mpr hs)

/-- The positive perturbation equation is solved for the actual scalar
heat integral on the compact physical sphere using the density ρ. -/
theorem actual_round_positivePerturbation {n : ℕ} (hn : 0 < n) {l s : ℝ}
    (hl : 0 ≤ l) (hs : 0 < s) (ρ V : C(RoundSupport n, ℝ)) (κ q : ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (hV : ∀ x, 0 ≤ V x) (hκ : 0 ≤ κ) (hq : 0 ≤ q)
    (hSmall : κ * q ≤ 1 / 2) (hPotential : ∀ x, roundWeightedPrimitive hn hl s ρ V x ≤ q) :
    ∃ U : C(RoundSupport n, ℝ), U = roundWeightedPrimitive hn hl s ρ (V * (1 + κ • U)) ∧
      (∀ x, 0 ≤ U x ∧ U x ≤ 2 * q) ∧
      ∀ x, V x ≤ (V * (1 + κ • U)) x ∧ (V * (1 + κ • U)) x ≤ 2 * V x := by
  let _ := roundSupport_compactSpace n
  let e := (ContinuousMap.linearIsometryBoundedOfCompact (RoundSupport n) ℝ ℝ).toLinearEquiv
  let T := roundWeightedPrimitive hn hl s ρ
  let J := e.toLinearMap.comp (T.comp e.symm.toLinearMap)
  have hJ (u : RoundSupport n →ᵇ ℝ) (x : RoundSupport n) : J u x = T (e.symm u) x := rfl
  have hMono (u v : RoundSupport n →ᵇ ℝ) (huv : ∀ x, u x ≤ v x) (x : RoundSupport n) :
      J u x ≤ J v x := by
    rw [hJ, hJ]
    exact roundWeightedPrimitive_monotone hn hl hs.le hρ huv x
  let P : (RoundSupport n →ᵇ ℝ) →L[ℝ] (RoundSupport n →ᵇ ℝ) :=
    J.mkContinuous ‖J 1‖ (positiveBoundedMap_norm_le J hMono)
  have hP (u : RoundSupport n →ᵇ ℝ) (x : RoundSupport n) : P u x = T (e.symm u) x := rfl
  have hPot : ∀ x, P (e V) x ≤ q := by
    intro x
    rw [hP, e.symm_apply_apply]
    exact hPotential x
  obtain ⟨u, hu, hBounds, hCharge⟩ := positivePerturbation_fixedPoint P (e V) κ q hMono hV hκ hq hSmall hPot
  let U := e.symm u
  have hConvert : e.symm (e V * (1 + κ • u)) = V * (1 + κ • U) := by
    ext x
    rfl
  refine ⟨U, ?_, hBounds, hCharge⟩
  ext x
  change u x = T (V * (1 + κ • U)) x
  rw [← hConvert, ← hP]
  exact DFunLike.congr_fun hu x

end YauGap.Recovery
