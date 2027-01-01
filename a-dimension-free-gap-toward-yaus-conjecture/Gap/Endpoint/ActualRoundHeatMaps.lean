module

public import Gap.Endpoint.ActualRoundHeat
public import Mathlib.Topology.TietzeExtension

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Selection Heat
open scoped ContDiff ContinuousMap Topology

variable {n : ℕ}

def roundExtension (f : C(RoundSupport n, ℝ)) : C(Amb n, ℝ) :=
  (f.exists_restrict_eq (isClosed_eq continuous_norm continuous_const)).choose

theorem roundExtension_apply (f : C(RoundSupport n, ℝ)) (x : RoundSupport n) :
    roundExtension f x.1 = f x :=
  DFunLike.congr_fun
    (f.exists_restrict_eq (isClosed_eq continuous_norm continuous_const)).choose_spec x

theorem roundExtension_on_sphere (f : C(RoundSupport n, ℝ)) {y : Amb n}
    (hy : ‖y‖ = Real.sqrt n) : roundExtension f y = f ⟨y,hy⟩ :=
  roundExtension_apply f ⟨y,hy⟩

theorem heat_apply_add (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f g : Amb n → ℝ} (hf : Continuous f) (hg : Continuous g) (x : Amb n) :
    heatApply (Heat.kernel n) t (f + g) x =
      heatApply (Heat.kernel n) t f x + heatApply (Heat.kernel n) t g x := by
  rcases ht.eq_or_lt with he | ht
  · subst t
    simp [heatApply]
  simp only [heatApply, ite_eq_right ht.ne', Pi.add_apply, mul_add]
  exact integral_add
    ((Geometry.isotropic_round_stress hn).integrable ((kernel_slice hn ht x).continuous.mul hf))
    ((Geometry.isotropic_round_stress hn).integrable ((kernel_slice hn ht x).continuous.mul hg))

theorem heat_apply_smul (t : ℝ) (f : Amb n → ℝ) (x : Amb n) (c : ℝ) :
    heatApply (Heat.kernel n) t (c • f) x = c * heatApply (Heat.kernel n) t f x := by
  by_cases ht : t = 0
  · simp [heatApply, ht, Pi.smul_apply, smul_eq_mul]
  simp only [heatApply, ite_eq_right ht, Pi.smul_apply, smul_eq_mul, mul_left_comm (Heat.kernel n t x _)]
  rw [integral_const_mul]

theorem heat_apply_congr (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f g : Amb n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ y, ‖y‖ = Real.sqrt n → f y = g y) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    heatApply (Heat.kernel n) t f x = heatApply (Heat.kernel n) t g x :=
  le_antisymm (round_heat_apply_mono hn ht hf hg (fun y hy => (hfg y hy).le) hx)
    (round_heat_apply_mono hn ht hg hf (fun y hy => (hfg y hy).ge) hx)

theorem continuous_heat_apply_restrict (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f : Amb n → ℝ} (hf : Continuous f) :
    Continuous (fun x : RoundSupport n => heatApply (Heat.kernel n) t f x.1) := by
  rcases ht.eq_or_lt with he | ht
  · subst t
    simpa [heatApply, Function.comp_def] using
      hf.comp (continuous_subtypeVal (p := fun x : Amb n => ‖x‖ = Real.sqrt n))
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [heatApply_eq ht]
  exact (flow_continuousAt hn 0 ht hf x.1).comp
    (f := fun y : RoundSupport n => (t, y.1))
    (continuous_const.prodMk continuous_subtypeVal).continuousAt

theorem continuous_round_heat_primitive_restrict (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f : Amb n → ℝ} (hf : Continuous f) :
    Continuous (fun x : RoundSupport n => roundHeatPrimitive n t f x.1) := by
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hf.continuousOn
  apply continuous_iff_continuousAt.mpr
  intro x
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B)
  · rw [uIoc_of_le ht]
    exact Eventually.of_forall fun y =>
      (intervalIntegrable_round_heat_apply hn ht hf (x := y.1) y.property).1.aestronglyMeasurable
  · apply Eventually.of_forall
    intro y
    apply Eventually.of_forall
    intro r hr
    rw [uIoc_of_le ht] at hr
    apply Recovery.round_heatKernel_apply_abs_le (actual_heat_kernel hn) hf B _ hr.1.le y.property
    intro z hz
    exact hB z (by simpa [Metric.mem_sphere] using hz)
  · exact intervalIntegrable_const
  · apply Eventually.of_forall
    intro r hr
    rw [uIoc_of_le ht] at hr
    exact (continuous_heat_apply_restrict hn hr.1.le hf).continuousAt

/-- Classical heat applied to a continuous function on the physical
sphere. Its integral uses only the values on that sphere. -/
def roundHeatMap (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    C(RoundSupport n, ℝ) →ₗ[ℝ] C(RoundSupport n, ℝ) where
  toFun f := ⟨fun x => heatApply (Heat.kernel n) t (roundExtension f) x.1,
    continuous_heat_apply_restrict hn ht (roundExtension f).continuous⟩
  map_add' f g := by
    ext x
    change heatApply (Heat.kernel n) t (roundExtension (f + g)) x.1 =
      heatApply (Heat.kernel n) t (roundExtension f) x.1 +
        heatApply (Heat.kernel n) t (roundExtension g) x.1
    rw [← heat_apply_add hn ht (roundExtension f).continuous (roundExtension g).continuous]
    exact heat_apply_congr hn ht (roundExtension (f + g)).continuous
      ((roundExtension f).continuous.add (roundExtension g).continuous) (fun y hy => by
        simp only [Pi.add_apply, roundExtension_on_sphere _ hy,
          add_apply]) x.property
  map_smul' c f := by
    ext x
    change heatApply (Heat.kernel n) t (roundExtension (c • f)) x.1 =
      c * heatApply (Heat.kernel n) t (roundExtension f) x.1
    rw [← heat_apply_smul]
    exact heat_apply_congr hn ht (roundExtension (c • f)).continuous
      ((roundExtension f).continuous.const_smul c) (fun y hy => by
        simp only [Pi.smul_apply, roundExtension_on_sphere _ hy,
          smul_apply]) x.property

/-- Finite-time positive primitive of the actual Markov heat operators. -/
def roundHeatPrimitiveMap (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    C(RoundSupport n, ℝ) →ₗ[ℝ] C(RoundSupport n, ℝ) where
  toFun f := ⟨fun x => roundHeatPrimitive n t (roundExtension f) x.1,
    continuous_round_heat_primitive_restrict hn ht (roundExtension f).continuous⟩
  map_add' f g := by
    ext x
    change roundHeatPrimitive n t (roundExtension (f + g)) x.1 =
      roundHeatPrimitive n t (roundExtension f) x.1 +
        roundHeatPrimitive n t (roundExtension g) x.1
    rw [← round_heat_primitive_add hn ht (roundExtension f).continuous (roundExtension g).continuous x.property]
    exact round_heat_primitive_congr hn ht (roundExtension (f + g)).continuous
      ((roundExtension f).continuous.add (roundExtension g).continuous) (fun y hy => by
        simp only [Pi.add_apply, roundExtension_on_sphere _ hy,
          add_apply]) x.property
  map_smul' c f := by
    ext x
    change roundHeatPrimitive n t (roundExtension (c • f)) x.1 =
      c * roundHeatPrimitive n t (roundExtension f) x.1
    rw [← round_heat_primitive_smul]
    exact round_heat_primitive_congr hn ht (roundExtension (c • f)).continuous
      ((roundExtension f).continuous.const_smul c) (fun y hy => by
        simp only [Pi.smul_apply, roundExtension_on_sphere _ hy,
          smul_apply]) x.property

theorem roundHeatMap_apply_restrict (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f : Amb n → ℝ} (hf : Continuous f) (x : RoundSupport n) :
    roundHeatMap hn ht (restrictRound f hf) x = heatApply (Heat.kernel n) t f x.1 :=
  heat_apply_congr hn ht (roundExtension (restrictRound f hf)).continuous hf
    (fun y hy => roundExtension_apply _ (⟨y,hy⟩ : RoundSupport n)) x.property

theorem roundHeatPrimitiveMap_apply_restrict (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f : Amb n → ℝ} (hf : Continuous f) (x : RoundSupport n) :
    roundHeatPrimitiveMap hn ht (restrictRound f hf) x = roundHeatPrimitive n t f x.1 :=
  round_heat_primitive_congr hn ht (roundExtension (restrictRound f hf)).continuous hf
    (fun y hy => roundExtension_apply _ (⟨y,hy⟩ : RoundSupport n)) x.property

theorem roundHeatMap_monotone (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    Monotone (roundHeatMap hn ht) := by
  intro f g hfg x
  exact round_heat_apply_mono hn ht (roundExtension f).continuous (roundExtension g).continuous
    (fun y hy => by
      rw [roundExtension_on_sphere _ hy, roundExtension_on_sphere _ hy]
      exact hfg (⟨y,hy⟩ : RoundSupport n)) x.property

theorem roundHeatPrimitiveMap_monotone (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    Monotone (roundHeatPrimitiveMap hn ht) := by
  intro f g hfg x
  exact round_heat_primitive_mono hn ht (roundExtension f).continuous (roundExtension g).continuous
    (fun y hy => by
      rw [roundExtension_on_sphere _ hy, roundExtension_on_sphere _ hy]
      exact hfg (⟨y,hy⟩ : RoundSupport n)) x.property

theorem roundHeatMap_const (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    roundHeatMap hn ht (ContinuousMap.const _ c) = ContinuousMap.const _ c := by
  ext x
  change roundHeatMap hn ht (restrictRound (fun _ => c) continuous_const) x = c
  rw [roundHeatMap_apply_restrict hn ht continuous_const]
  exact round_heat_apply_const hn ht x.property c

theorem roundHeatPrimitiveMap_const (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    roundHeatPrimitiveMap hn ht (ContinuousMap.const _ c) = ContinuousMap.const _ (t * c) := by
  ext x
  change roundHeatPrimitiveMap hn ht (restrictRound (fun _ => c) continuous_const) x = t * c
  rw [roundHeatPrimitiveMap_apply_restrict hn ht continuous_const, roundHeatPrimitive]
  have hc : (∫ r in 0..t, heatApply (Heat.kernel n) r (fun _ => c) x.1) = ∫ _ in 0..t, c := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht] at hr
    exact round_heat_apply_const hn hr.1 x.property c
  rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem roundHeatPrimitiveMap_lapS (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    roundHeatPrimitiveMap hn ht (restrictRound (lapS f) (Geometry.contDiff_lapS hf).continuous) =
      roundHeatMap hn ht (restrictRound f hf.continuous) - restrictRound f hf.continuous := by
  ext x
  rw [sub_apply, roundHeatPrimitiveMap_apply_restrict, roundHeatMap_apply_restrict]
  exact round_heat_primitive_lapS hn ht hf x.property

end YauGap.Endpoint
