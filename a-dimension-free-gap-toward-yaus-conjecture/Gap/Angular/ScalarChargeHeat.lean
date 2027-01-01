module

public import Gap.Angular.ChargeTensorAdjoint
public import Gap.Geometry.RoundHeatGradient
public import Gap.Endpoint.ActualRoundHeat
public import Gap.Endpoint.RealHeatPairing

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Selection

variable {n : ℕ}

theorem scalarRotationHeat_preserves_constant (hn : 0 < n) (t : NNReal) (c : ℝ) (x : Amb n) :
    scalarRotationHeat hn t (fun _ ↦ c) x = c := by
  have := tensorHeatLaw_probability hn t
  simp [scalarRotationHeat]

theorem scalarRotationHeat_mean (hn : 0 < n) (t : NNReal) {f : Amb n → ℝ} (hf : Continuous f) :
    (∫ x, scalarRotationHeat hn t f x ∂round n) = ∫ x, f x ∂round n := by
  let μ := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  let F := fun q : Amb n × TensorRotationGroup n ↦ f ((q.2 : End n) q.1)
  have hF : Continuous F := hf.comp ((continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst)
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : IsCompact S := isCompact_sphere _ _
  have he : ∀ᵐ p ∂(round n).prod μ, p ∈ S ×ˢ (univ : Set (TensorRotationGroup n)) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.measurableSet.prod MeasurableSet.univ)).mpr
      ((round_support n).mono fun _ hx => ae_of_all _ fun g => ⟨mem_sphere_zero_iff_norm.mpr hx, mem_univ g⟩)
  have hi := hF.continuousOn.integrableOn_compact (μ := (round n).prod μ)
    (hS.prod isCompact_univ)
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem he] at hi
  change (∫ x, ∫ g, F (x,g) ∂μ ∂round n) = _
  rw [integral_integral_swap hi]
  have hf' (g : TensorRotationGroup n) : (∫ x, F (x,g) ∂round n) = ∫ x, f x ∂round n := by
    let G := Unitary.linearIsometryEquiv g
    exact (measurePreserving_unitary_round g).integral_comp G.toHomeomorph.measurableEmbedding f
  simp_rw [hf']
  simp

theorem scalarRotationHeat_solution_lap (hn : 0 < n) (t : NNReal)
    {u f : Amb n → ℝ} {c : ℝ} (hu : ContDiff ℝ ∞ u) (hf : Continuous f)
    (hEq : ∀ x, ‖x‖ = Real.sqrt n → lapS u x = c - f x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    lapS (scalarRotationHeat hn t u) x = c - scalarRotationHeat hn t f x := by
  have hμ := tensorHeatLaw_probability hn t
  rw [lapS_rotationHeat hn t hu]
  unfold scalarRotationHeat
  have heq : (fun g : TensorRotationGroup n ↦ lapS u ((g : End n) x)) =
      fun g : TensorRotationGroup n ↦ c - f ((g : End n) x) :=
    funext (fun g ↦ hEq _ (by rwa [Unitary.norm_map]))
  rw [heq, integral_sub (integrable_const c) ?_, integral_const]
  · simp
  · have hC : Continuous (fun g : TensorRotationGroup n ↦ f ((g : End n) x)) :=
      hf.comp (continuous_subtypeVal.clm_apply continuous_const)
    exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem round_heat_primitive_charge (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {u f : Amb n → ℝ} {c : ℝ} (hu : ContDiff ℝ ∞ u) (hf : Continuous f)
    (hEq : ∀ x, ‖x‖ = Real.sqrt n → lapS u x = c - f x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    roundHeatPrimitive n t f x = u x - scalarRotationHeat hn (Real.toNNReal t) u x + t*c := by
  have hL := round_heat_primitive_lapS hn ht.le hu hx
  have hS : ∀ y, ‖y‖ = Real.sqrt n → lapS u y = (fun _ ↦ c) y + ((-1 : ℝ) • f) y := by
    intro y hy
    rw [hEq y hy]
    simp [sub_eq_add_neg]
  rw [round_heat_primitive_congr hn ht.le (contDiff_lapS hu).continuous
    (continuous_const.add (hf.const_smul (-1 : ℝ))) hS hx,
    round_heat_primitive_add hn ht.le continuous_const (hf.const_smul (-1 : ℝ)) hx,
    round_heat_primitive_smul, ← scalarRotationHeat_eq_heatApply hn ht hu.continuous hx] at hL
  have hc : roundHeatPrimitive n t (fun _ ↦ c) x = t*c := by
    unfold roundHeatPrimitive
    have hE : EqOn (fun r ↦ heatApply (Heat.kernel n) r (fun _ ↦ c) x)
        (fun _ ↦ c) (Set.uIcc 0 t) := by
      intro r hr
      rw [uIcc_of_le ht.le] at hr
      exact round_heat_apply_const hn hr.1 hx c
    rw [intervalIntegral.integral_congr hE]
    simp [smul_eq_mul]
  linarith only [hL,hc]

end YauGap.Geometry
