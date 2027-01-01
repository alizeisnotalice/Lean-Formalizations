module

public import Gap.Geometry.LocalSourceMeasurability
public import Gap.Geometry.LocalScalarPrimitiveMeasurable

/-! # Measurability of the true normalized local corrected tensor mass -/

@[expose] public noncomputable section

open MeasureTheory YauGap.Selection
open scoped ContDiff
namespace YauGap.Geometry

variable {n : ℕ} {X : Type*} [MeasurableSpace X]
  {g : X → Amb n → ℝ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {s : ℝ} {L : X → ℝ}

set_option maxHeartbeats 1200000 in
theorem local_corrected_mass_measurable (hn : 0 < n) (pair : SmoothPair ρ A)
    (hm : Measurable (Function.uncurry g)) (hg : ∀ r, ContDiff ℝ ∞ (g r))
    (hs : 0 < s) (hmL : Measurable L) (hL : ∀ r, 0 < L r) :
    Measurable (fun r => ∫ x, hsSq (localHeatCorrectedTensor hn pair (hg r) hs (hL r) x) ∂round n) := by
  let F (r : X) := ρ * g r
  let P (r : X) := normalChargeTensor ρ A (g r)
  let J (r : X) := s⁻¹ • scalarRotationPrimitive hn (L r) (F r)
  let D (r : X) := RankOne.derivative (gradS (J r))
  let T (r : X) := tensorRotationHeat hn (L r).toNNReal (P r)
  let C : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  have hFm : Measurable (Function.uncurry F) :=
    (pair.1.continuous.measurable.comp measurable_snd).mul hm
  have hJm : Measurable (Function.uncurry J) :=
    (measurable_const (a := s⁻¹)).smul
      (scalar_rotation_primitive_measurable hn hmL (fun r => (hL r).le) hFm)
  have hF (r : X) : ContDiff ℝ ∞ (F r) := pair.1.mul (hg r)
  have hJ (r : X) : ContDiff ℝ ∞ (J r) :=
    (scalar_rotation_primitive_smooth hn (hL r).le (hF r)).const_smul s⁻¹
  let G (r : X) : Amb n → Amb n := gradS (J r)
  have hGm : Measurable (Function.uncurry G) := gradS_parameter_measurable (g := J) hJm hJ
  have hG (r : X) : ContDiff ℝ ∞ (G r) := contDiff_gradS (hJ r)
  have hD : Measurable (Function.uncurry D) := RankOne.derivative_measurable (U := G) hGm hG
  have hP : Measurable (Function.uncurry P) := normal_charge_measurable pair hm
  have hT : Measurable (Function.uncurry T) := by
    apply Transfer.moving_tensor hn (V := fun q : X × Amb n => P q.1)
      (hmL.comp measurable_fst) measurable_snd
    exact hP.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hh : Measurable (fun q : X × Amb n =>
      ‖s • D q.1 q.2 + C (P q.1 q.2) - C (T q.1 q.2)‖^2) :=
    ((((measurable_const (a := s)).smul hD).add
      (C.continuous.measurable.comp hP)).sub (C.continuous.measurable.comp hT)).norm.pow_const (2 : ℕ)
  have heq (r : X) :
      (∫ x, hsSq (localHeatCorrectedTensor hn pair (hg r) hs (hL r) x) ∂round n) =
      ∫ x, ‖s • D r x + C (P r x) - C (T r x)‖^2 ∂round n := by
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    have he (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
        Transfer.primitiveAt hn (hF r) hs (hL r) y = J r y := by
      rw [Transfer.primitiveAt_value hn (hF r) hs (hL r) hy]
      change _ = s⁻¹ * scalarRotationPrimitive hn (L r) (F r) y
      rw [scalar_rotation_primitive_eq hn (hF r).continuous (hL r).le hy]
    have hE := hessS_eqOn_round hn (Transfer.smooth_primitiveAt hn (hF r) hs (hL r)) (hJ r) he hx
    change ‖C (s • hessS (Transfer.primitiveAt hn (hF r) hs (hL r)) x + P r x - T r x)‖^2 =
      ‖s • C (hessS (J r) x) + C (P r x) - C (T r x)‖^2
    rw [hE,map_sub,map_add,map_smul]
  have hfun : (fun r => ∫ x, hsSq (localHeatCorrectedTensor hn pair (hg r) hs (hL r) x) ∂round n) =
      fun r => ∫ x, ‖s • D r x + C (P r x) - C (T r x)‖^2 ∂round n := funext heq
  rw [hfun]
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

end YauGap.Geometry
