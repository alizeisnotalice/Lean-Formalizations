module

public import Gap.Geometry.HeatTraceSummation
public import Gap.Geometry.RoundStokes
public import Gap.Selection.HeatTargets
public import Gap.Recovery.LpHeatContinuity
public import Gap.Core.Integrability
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Trace estimates for the actual positive scalar kernel -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

open YauGap.Selection

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}

theorem weighted_square_jensen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k f : Ω → ℝ} (hk : Integrable k μ) (hknonneg : 0 ≤ᵐ[μ] k)
    (hkone : ∫ y, k y ∂μ = 1) (h1 : Integrable (fun y => k y * f y) μ)
    (h2 : Integrable (fun y => k y * f y ^ 2) μ) :
    (∫ y, k y * f y ∂μ) ^ 2 ≤ ∫ y, k y * f y ^ 2 ∂μ := by
  let m := ∫ y, k y * f y ∂μ
  have he (y : Ω) : k y * (f y - m) ^ 2 =
      (k y * f y ^ 2 - (2 * m) * (k y * f y)) + m ^ 2 * k y := by ring
  have hp : 0 ≤ ∫ y, k y * (f y - m) ^ 2 ∂μ :=
    integral_nonneg_of_ae (hknonneg.mono fun y hy => mul_nonneg hy (sq_nonneg _))
  have hi : Integrable (fun y => k y * f y ^ 2 - (2 * m) * (k y * f y)) μ :=
    h2.sub (h1.const_mul _)
  simp_rw [he] at hp
  rw [integral_add hi (hk.const_mul _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, integral_const_mul, hkone, mul_one] at hp
  change 0 ≤ (∫ y, k y * f y ^ 2 ∂μ) - (2 * m) * m + m ^ 2 at hp
  linarith

/-- Positive heat averaging maps the round (L²) norm to the stress (L²) norm,
with the squared estimate controlled directly by the transported density. -/
theorem scalar_heat_trace_smoothing (hn : 0 < n) (hA : IsStress τ A) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) {t : ℝ} (ht : 0 < t) {C : ℝ}
    (hDensity : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → (∫ x, K t x y ∂τ) ≤ C)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, heatApply K t f x ^ 2 ∂τ) ≤ C * ∫ x, f x ^ 2 ∂round n := by
  have hJoint := (hK.1 t ht).continuous
  have hSlice (x : Amb n) : Continuous (K t x) :=
    hJoint.comp (continuous_const.prodMk continuous_id)
  have hRound := isotropic_round_stress hn
  have hJ (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
      heatApply K t f x ^ 2 ≤ ∫ y, K t x y * f y ^ 2 ∂round n := by
    rw [heatApply, ite_eq_right ht.ne']
    exact weighted_square_jensen (hRound.integrable (hSlice x))
      ((round_support n).mono fun y hy => (hK.2.1 t ht x y hx hy).1.le)
      (hK.2.2.1 t ht x hx) (hRound.integrable ((hSlice x).mul hf.continuous))
      (hRound.integrable ((hSlice x).mul (hf.continuous.pow 2)))
  let : IsProbabilityMeasure τ := hA.1
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : MeasurableSet S := isClosed_sphere.measurableSet
  have hτS : ∀ᵐ x ∂τ, x ∈ S := hA.2.1.mono fun x hx => mem_sphere_zero_iff_norm.mpr hx
  have hωS : ∀ᵐ x ∂round n, x ∈ S :=
    (round_support n).mono fun x hx => mem_sphere_zero_iff_norm.mpr hx
  have hSup : ∀ᵐ p ∂τ.prod (round n), p ∈ S ×ˢ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.prod hS)).mpr
      (hτS.mono fun x hx => hωS.mono fun y hy => show (x,y) ∈ S ×ˢ S from ⟨hx,hy⟩)
  have hC : Continuous (fun p : Amb n × Amb n => K t p.1 p.2 * f p.2 ^ 2) :=
    hJoint.mul ((hf.continuous.comp continuous_snd).pow 2)
  have hSc : IsCompact S := isCompact_sphere _ _
  have hPair := hC.continuousOn.integrableOn_compact (μ := τ.prod (round n)) (hSc.prod hSc)
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hSup] at hPair
  have hfHeat : ContDiff ℝ ∞ (heatApply K t f) := (hK.2.2.2 f hf).2.1 t ht
  have hFirst : Integrable (fun x => heatApply K t f x ^ 2) τ :=
    hA.integrable (hfHeat.continuous.pow 2)
  have hLeft := integral_mono_ae hFirst hPair.integral_prod_left (hA.2.1.mono hJ)
  apply hLeft.trans
  rw [integral_integral_swap hPair]
  simp_rw [integral_mul_const]
  rw [← integral_const_mul]
  have hf2 : Integrable (fun y => C * f y ^ 2) (round n) :=
    (hRound.integrable (hf.continuous.pow 2)).const_mul C
  have hi : Integrable (fun y => (∫ x, K t x y ∂τ) * f y ^ 2) (round n) := by
    simpa only [integral_mul_const] using hPair.integral_prod_right
  exact integral_mono_ae hi hf2 ((round_support n).mono
    fun y hy => mul_le_mul_of_nonneg_right (hDensity y hy) (sq_nonneg _))

end YauGap.Geometry
