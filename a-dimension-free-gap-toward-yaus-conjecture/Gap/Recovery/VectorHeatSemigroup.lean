module

public import Gap.Recovery.VectorHeatGenerator
public import Gap.Geometry.TensorHeatSemigroup

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem vectorRotationHeat_semigroup (hn : 0 < n) (s t : NNReal)
    {Y : Amb n → Amb n} (hY : Continuous Y) (x : Amb n) :
    vectorRotationHeat hn (s+t) Y x = vectorRotationHeat hn t (vectorRotationHeat hn s Y) x := by
  let μ := tensorHeatLaw n hn s
  let ν := tensorHeatLaw n hn t
  let _ : IsProbabilityMeasure μ := tensorHeatLaw_probability hn s
  let _ : IsProbabilityMeasure ν := tensorHeatLaw_probability hn t
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let _ : SFinite μ := inferInstance
  let _ : SFinite ν := inferInstance
  have he : tensorHeatLaw n hn (s+t) = μ ∗ₘ ν := rotationHeatProbability_convolution
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (show 0 < (n : ℝ) by exact_mod_cast hn) s t
  have hi : Integrable (fun g : TensorRotationGroup n => rotateVector g Y x)
      (μ ∗ₘ ν) := by
    rw [← he]
    exact rotateVector_integrable hn (s+t) hY x
  unfold vectorRotationHeat
  rw [he,integral_mconv hi]
  let F := fun p : TensorRotationGroup n × TensorRotationGroup n => rotateVector (p.1*p.2) Y x
  have hF : Continuous F := (continuous_rotateVector hY x).comp continuous_mul
  let _ : IsFiniteMeasure (μ.prod ν) := by infer_instance
  let _ : IsFiniteMeasureOnCompacts (μ.prod ν) := ⟨fun _ _ => measure_lt_top _ _⟩
  have hFn : Integrable F (μ.prod ν) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ h, ∫ g, F (h,g) ∂ν ∂μ) = _
  rw [integral_integral_swap hFn]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro g
  let L : End n := (star g : End n)
  change (∫ h, rotateVector (h*g) Y x ∂μ) = L (∫ h, rotateVector h Y ((g : End n) x) ∂μ)
  rw [← L.integral_comp_comm (rotateVector_integrable hn s hY ((g : End n) x))]
  apply integral_congr_ae
  exact Eventually.of_forall fun h => (rotateVector_comp g h Y x).symm

theorem vectorRotationHeat_tangent (hn : 0 < n) (t : NNReal)
    {Y : Amb n → Amb n} (hY : Continuous Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    ⟪vectorRotationHeat hn t Y x,x⟫_ℝ = 0 := by
  let L := innerSL ℝ x
  rw [real_inner_comm]
  change L (∫ g, rotateVector g Y x ∂tensorHeatLaw n hn t) = 0
  rw [← L.integral_comp_comm (rotateVector_integrable hn t hY x)]
  have he : (fun g : TensorRotationGroup n => L (rotateVector g Y x)) = fun _ => (0 : ℝ) := by
    funext g
    have hg := tangent_rotateVector g hTan hx
    change ⟪x,rotateVector g Y x⟫_ℝ = 0
    rw [real_inner_comm]
    exact hg
  rw [he,integral_zero]

theorem round_vector_heat_derivative_right (hn : 0 < n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (x v : Amb n) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt
      (fun t : ℝ => ⟪v,vectorRotationHeat hn (Real.toNNReal t) Y x⟫_ℝ)
      ⟪v,vectorCasimirField (vectorRotationHeat hn (Real.toNNReal s) Y) x⟫_ℝ
      (Ici s) s := by
  let W := vectorRotationHeat hn (Real.toNNReal s) Y
  have hW : ContDiff ℝ ∞ W := vectorRotationHeat_contDiff hn _ hY
  have hd := round_vector_heat_derivative_at_zero hn hW x v
  have hInner : HasDerivAt (fun t : ℝ => t-s) (1-0) s :=
    (hasDerivAt_id s).sub (hasDerivAt_const s s)
  have hMap : MapsTo (fun t => t-s) (Ici s) (Ici 0) := fun t ht => sub_nonneg.mpr ht
  have hC := hd.scomp_of_eq s hInner.hasDerivWithinAt hMap (sub_self s).symm
  simp only [sub_zero,one_smul] at hC
  have he : EqOn
      ((fun t : ℝ => ⟪v,vectorRotationHeat hn (Real.toNNReal t) W x⟫_ℝ) ∘ (fun t => t-s))
      (fun t : ℝ => ⟪v,vectorRotationHeat hn (Real.toNNReal t) Y x⟫_ℝ) (Ici s) := by
    intro t ht
    have ht' : 0 ≤ t-s := sub_nonneg.mpr ht
    have h := vectorRotationHeat_semigroup hn (Real.toNNReal s) (Real.toNNReal (t-s)) hY.continuous x
    rw [← Real.toNNReal_add hs ht',show s+(t-s)=t by ring] at h
    change ⟪v,vectorRotationHeat hn (Real.toNNReal (t-s)) (vectorRotationHeat hn (Real.toNNReal s) Y) x⟫_ℝ =
      ⟪v,vectorRotationHeat hn (Real.toNNReal t) Y x⟫_ℝ
    rw [h]
  exact hC.congr he.symm (he self_mem_Ici).symm

end YauGap.Recovery
