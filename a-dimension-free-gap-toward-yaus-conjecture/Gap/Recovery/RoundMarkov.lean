module

public import Gap.Recovery.MarkovL2
public import Gap.Recovery.RoundClassicalHeat
public import Gap.Recovery.SmoothKernelIntegral
public import Mathlib.Probability.Kernel.Composition.WithDensity

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric ProbabilityTheory Selection
open scoped ENNReal ProbabilityTheory InnerProductSpace ContDiff

/-- The density of the actual kernel on the round law. The arbitrary
off-sphere starting points carry the uniform probability and are
discarded by every physical initial law. -/
def roundMarkovDensity {n : ℕ} (K : RoundKernel n) (t : ℝ) (x y : Amb n) : ℝ≥0∞ :=
  if ‖x‖ = Real.sqrt n then ENNReal.ofReal (K t x y) else 1

theorem roundMarkovDensity_measurable {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {t : ℝ} (ht : 0 < t) : Measurable (Function.uncurry (roundMarkovDensity K t)) := by
  have hs : MeasurableSet {p : Amb n × Amb n | ‖p.1‖ = Real.sqrt n} :=
    (isClosed_eq continuous_fst.norm continuous_const).measurableSet
  exact (hK.1 t ht).continuous.measurable.ennreal_ofReal.ite hs measurable_const

def roundMarkovKernel {n : ℕ} (K : RoundKernel n) (t : ℝ) : Kernel (Amb n) (Amb n) :=
  (Kernel.const (Amb n) (round n)).withDensity (roundMarkovDensity K t)

theorem roundMarkovKernel_apply {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {t : ℝ} (ht : 0 < t) (x : Amb n) :
    roundMarkovKernel K t x = (round n).withDensity (roundMarkovDensity K t x) := by
  rw [roundMarkovKernel, Kernel.withDensity_apply _ (roundMarkovDensity_measurable hK ht),
    Kernel.const_apply]

theorem roundMarkovKernel_isMarkov {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {t : ℝ} (ht : 0 < t) : IsMarkovKernel (roundMarkovKernel K t) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [roundMarkovKernel_apply hK ht, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  by_cases hx : ‖x‖ = Real.sqrt n
  · simp only [roundMarkovDensity, hx, ite_true]
    have hCont : Continuous (K t x) := (hK.1 t ht).continuous.comp (continuous_const.prodMk continuous_id)
    have hNonneg : 0 ≤ᵐ[round n] K t x :=
      (round_support n).mono fun y hy => (hK.2.1 t ht x y hx hy).1.le
    rw [← ofReal_integral_eq_lintegral_ofReal (round_integrable_of_continuous hCont) hNonneg,
      hK.2.2.1 t ht x hx, ENNReal.ofReal_one]
  · simp [roundMarkovDensity, hx]

theorem roundMarkovKernel_balance {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {t : ℝ} (ht : 0 < t) :
    ((round n) ⊗ₘ roundMarkovKernel K t).map Prod.swap = (round n) ⊗ₘ roundMarkovKernel K t := by
  let := roundMarkovKernel_isMarkov hK ht
  have hDensity : (round n) ⊗ₘ roundMarkovKernel K t =
      ((round n).prod (round n)).withDensity (Function.uncurry (roundMarkovDensity K t)) := by
    let : IsSFiniteKernel ((Kernel.const (Amb n) (round n)).withDensity (roundMarkovDensity K t)) :=
      (inferInstance : IsSFiniteKernel (roundMarkovKernel K t))
    unfold roundMarkovKernel
    rw [Measure.compProd_withDensity (κ := Kernel.const (Amb n) (round n))
      (roundMarkovDensity_measurable hK ht), Measure.compProd_const]
    rfl
  rw [hDensity]
  refine map_prodSwap_withDensity_of_ae_symm _ (roundMarkovDensity_measurable hK ht) ?_
  have hSupp : ∀ᵐ p ∂((round n).prod (round n)),
      ‖p.1‖ = Real.sqrt n ∧ ‖p.2‖ = Real.sqrt n :=
    (Measure.ae_prod_iff_ae_ae ((isClosed_eq continuous_fst.norm continuous_const).measurableSet.inter
      (isClosed_eq continuous_snd.norm continuous_const).measurableSet)).2
        ((round_support n).mono fun x hx => (round_support n).mono fun y hy => ⟨hx, hy⟩)
  filter_upwards [hSupp] with p hp
  change roundMarkovDensity K t p.1 p.2 = roundMarkovDensity K t p.2 p.1
  simp only [roundMarkovDensity, hp.1, hp.2, ite_true]
  rw [(hK.2.1 t ht _ _ hp.1 hp.2).2]

theorem roundMarkovKernel_stationary {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {t : ℝ} (ht : 0 < t) : roundMarkovKernel K t ∘ₘ round n = round n := by
  let := roundMarkovKernel_isMarkov hK ht
  exact stationary_of_joint_swap (roundMarkovKernel K t) (roundMarkovKernel_balance hK ht)

/-- The actual positive-time round kernel action as a contraction on
physical L². -/
def roundHeatL2 {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {t : ℝ} (ht : 0 < t) : Lp ℝ 2 (round n) →L[ℝ] Lp ℝ 2 (round n) :=
  let := roundMarkovKernel_isMarkov hK ht
  markovL2 (roundMarkovKernel K t) (roundMarkovKernel_stationary hK ht)

theorem roundHeatL2_contraction {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {t : ℝ} (ht : 0 < t) : ‖roundHeatL2 hK ht‖ ≤ 1 := by
  let := roundMarkovKernel_isMarkov hK ht
  exact markovL2_norm_le (roundMarkovKernel K t) (roundMarkovKernel_stationary hK ht)

theorem roundHeatL2_symmetric {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {t : ℝ} (ht : 0 < t) (f g : Lp ℝ 2 (round n)) :
    ⟪roundHeatL2 hK ht f, g⟫_ℝ = ⟪f, roundHeatL2 hK ht g⟫_ℝ := by
  let := roundMarkovKernel_isMarkov hK ht
  exact markovL2_symmetric (roundMarkovKernel K t) (roundMarkovKernel_stationary hK ht)
    (roundMarkovKernel_balance hK ht) f g

theorem roundHeatL2_nonneg {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {t : ℝ} (ht : 0 < t) {f : Lp ℝ 2 (round n)} (hf : ∀ᵐ x ∂round n, 0 ≤ f x) :
    ∀ᵐ x ∂round n, 0 ≤ roundHeatL2 hK ht f x := by
  let := roundMarkovKernel_isMarkov hK ht
  exact markovL2_nonneg (roundMarkovKernel K t) (roundMarkovKernel_stationary hK ht) f hf

theorem roundHeatL2_le_const {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {t : ℝ} (ht : 0 < t) {f : Lp ℝ 2 (round n)} (C : ℝ)
    (hf : ∀ᵐ x ∂round n, f x ≤ C) : ∀ᵐ x ∂round n, roundHeatL2 hK ht f x ≤ C := by
  let := roundMarkovKernel_isMarkov hK ht
  exact markovL2_le_const (roundMarkovKernel K t) (roundMarkovKernel_stationary hK ht) f C hf

/-- The L² operator action is the actual kernel integral on the sphere. -/
theorem roundHeatL2_ae {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (round n)) :
    roundHeatL2 hK ht f =ᵐ[round n] heatApply K t f := by
  let := roundMarkovKernel_isMarkov hK ht
  have hRep := markovL2_ae (roundMarkovKernel K t) (roundMarkovKernel_stationary hK ht) f
  filter_upwards [hRep, round_support n] with x hx hs
  change markovL2 (roundMarkovKernel K t) (roundMarkovKernel_stationary hK ht) f x =
    heatApply K t f x
  rw [hx, markovAverage, roundMarkovKernel_apply hK ht,
    heatApply, ite_eq_right ht.ne']
  have hDen : roundMarkovDensity K t x = fun y => ENNReal.ofReal (K t x y) := by
    funext y
    simp [roundMarkovDensity, hs]
  have hMeas : Measurable (fun y => ENNReal.ofReal (K t x y)) :=
    ((hK.1 t ht).continuous.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [hDen, integral_withDensity_eq_integral_toReal_smul hMeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun y => f y)]
  apply integral_congr_ae
  exact (round_support n).mono fun y hy => by
    change (ENNReal.ofReal (K t x y)).toReal • f y = K t x y * f y
    rw [ENNReal.toReal_ofReal (hK.2.1 t ht x y hs hy).1.le, smul_eq_mul]

/-- Every positive-time L² output possesses the actual smooth ambient
representative obtained by integrating the classical kernel against the
input. No continuity of the L² datum is required. -/
theorem roundHeatL2_smooth {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (round n)) :
    ContDiff ℝ ∞ (heatApply K t f) := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hs : ∀ᵐ x ∂round n, x ∈ S := by
    simpa only [S, mem_sphere, dist_zero_right] using round_support n
  have hSmooth : ContDiffOn ℝ ∞ (Function.uncurry (K t)) (univ ×ˢ S) :=
    (hK.1 t ht).contDiffOn
  rw [show heatApply K t f = (fun x => ∫ y, K t x y * f y ∂round n) by
    funext x
    simp [heatApply, ht.ne']]
  apply contDiffOn_univ.mp
  exact contDiffOn_weighted_integral_compact_support (round n)
    (isCompact_sphere (0 : Amb n) _) hs isOpen_univ hSmooth
    ((Lp.memLp f).integrable (by norm_num)) (Lp.stronglyMeasurable f).measurable

theorem roundHeatL2_eq_toLp {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (round n)) :
    roundHeatL2 hK ht f =
      (Moving.memLp_roundSupport (round_support n) (roundHeatL2_smooth hK ht f).continuous).toLp
        (heatApply K t f) := by
  apply Lp.ext
  exact (roundHeatL2_ae hK ht f).trans (MemLp.coeFn_toLp _).symm

end YauGap.Recovery
