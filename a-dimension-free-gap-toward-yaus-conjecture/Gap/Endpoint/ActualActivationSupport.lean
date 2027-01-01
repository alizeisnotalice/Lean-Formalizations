module

public import Gap.Endpoint.CommonPhysicalDensity
public import Gap.Endpoint.ActivationCutoffs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery
open scoped ContDiff Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- In the actual common weight, the chosen constituent gives a lower
bound on any positive level of its same obstacle value. -/
theorem CommonPhysicalSources.weight_ge_component (S : CommonPhysicalSources hn p h s ι)
    {i : ι} (hi : i ∈ S.indices) (x : Amb n) {a : ℝ} (ha : 0 ≤ a)
    (hx : (S.component i).b + a ≤ weightedH2Value p (S.component i).u x) :
    S.c i * a^4 ≤ S.weight x := by
  have hOne : a ≤ max (weightedH2Value p (S.component i).u x-(S.component i).b) 0 :=
    le_max_of_le_left (by linarith only [hx])
  have hPart := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hOne 4) (S.positive i hi).le
  apply hPart.trans
  unfold CommonPhysicalSources.weight commonWeight obstacleWeight
  exact Finset.single_le_sum
    (f := fun j => S.c j*max (weightedH2Value p (S.component j).u x-(S.component j).b) 0 ^ 4)
    (fun j hj => mul_nonneg (S.positive j hj).le (pow_nonneg (le_max_right _ 0) 4)) hi

/-- Zero common weight forces each of its constituent obstacles below its
own threshold. This holds for the chosen representatives of the weak
obstacles and the actual source. -/
theorem CommonPhysicalSources.component_below_at_weight_zero (S : CommonPhysicalSources hn p h s ι)
    {i : ι} (hi : i ∈ S.indices) {x : Amb n} (hx : S.weight x = 0) :
    weightedH2Value p (S.component i).u x ≤ (S.component i).b := by
  by_contra! h
  let a := weightedH2Value p (S.component i).u x - (S.component i).b
  have ha : 0 < a := sub_pos.mpr h
  have hb := S.weight_ge_component hi x ha.le (by dsimp [a]; linarith)
  rw [hx] at hb
  exact (not_le_of_gt (mul_pos (S.positive i hi) (pow_pos ha 4))) hb

/-- Both the activation cutoff and its derivative vanish when its positive
obstacle coordinate lies below the lower activation level. The zero of the
derivative includes the boundary because the cutoff is smooth and nonnegative. -/
theorem activation_weight_value_and_derivative_zero {K : ℝ} {z : Fin 5 → ℝ}
    (hz : z 2 ≤ 7/16) :
    activationWeight K z = 0 ∧ fderiv ℝ (activationWeight K) z = 0 := by
  have h0 : activationWeight K z = 0 := by
    unfold activationWeight
    rw [risingCutoff_zero (by norm_num) hz]
    simp
  refine ⟨h0,IsLocalMin.fderiv_eq_zero ?_⟩
  show ∀ᶠ y in 𝓝 z, activationWeight K z ≤ activationWeight K y
  exact Eventually.of_forall (fun y => by rw [h0]; exact (activationWeight_le_one K y).1)

/-- The phase multiplier built from the actual common activation has both
value and outer derivative supported where the common physical weight is
positive, including when the coordinate tangents are those of weak fields. -/
theorem CommonPhysicalSources.activation_supported (S : CommonPhysicalSources hn p h s ι)
    {i : ι} (hi : i ∈ S.indices) (hb : (S.component i).b ≤ 7/16)
    {x : Amb n} {K : ℝ} {z : Fin 5 → ℝ}
    (hCoord : z 2 = weightedH2Value p (S.component i).u x) (hx : S.weight x = 0) :
    activationWeight K z = 0 ∧ fderiv ℝ (activationWeight K) z = 0 :=
  activation_weight_value_and_derivative_zero
    (hCoord.le.trans ((S.component_below_at_weight_zero hi hx).trans hb))

theorem CommonPhysicalSources.activated_factor_supported (S : CommonPhysicalSources hn p h s ι)
    {i : ι} (hi : i ∈ S.indices) (hb : (S.component i).b ≤ 7/16)
    {x : Amb n} {K : ℝ} {z : Fin 5 → ℝ}
    (hCoord : z 2 = weightedH2Value p (S.component i).u x) (hx : S.weight x = 0) :
    activatedFactor K z = 0 ∧ fderiv ℝ (activatedFactor K) z = 0 := by
  have hW := S.activation_supported hi hb hCoord hx (K := K)
  have h0 : activatedFactor K z = 0 := by
    rw [activatedFactor,hW.1,risingCutoff_zero (by norm_num) (by norm_num)]
  refine ⟨h0,IsLocalMin.fderiv_eq_zero ?_⟩
  show ∀ᶠ y in 𝓝 z, activatedFactor K z ≤ activatedFactor K y
  exact Eventually.of_forall (fun y => by rw [h0]; exact risingCutoff_nonneg _ _ _)

end YauGap.Endpoint
