module

public import Gap.Recovery.RecoveryFractionScaling
public import Gap.Recovery.ActualClippedCancellation

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint InnerProductSpace TensorProduct
open scoped ENNReal ContDiff InnerProductSpace TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance recoveryBracketCancellationMeasurableSpace : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := borel _
local instance recoveryBracketCancellationBorelSpace : BorelSpace (Amb n ⊗[ℝ] Amb n) := ⟨rfl⟩

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

omit [Countable ι] [MeasurableSingletonClass ι] in
theorem observationLaw_ae_sphere (h u : ℝ) :
    ∀ᵐ p ∂L.observationLaw h u, ‖p.2.2.2‖ = Real.sqrt n := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact recoveryBracketAreaLaw_ae _ _ _ _ _
    ((isClosed_eq continuous_norm continuous_const).measurableSet.preimage measurable_snd.snd.snd)
    (fun i hi => ae_of_all _ fun _ => ae_of_all _ fun _ => round_support n)

def scaledGradient (p : Sample n ι) : Amb n ⊗[ℝ] Amb n :=
  Real.sqrt p.2.1 • sphereBivector n p.2.2.2 (gradS (L.f p.1) p.2.2.2)

theorem scaledGradient_measurable : Measurable L.scaledGradient :=
  measurable_from_prod_countable_right fun i =>
    (Real.continuous_sqrt.measurable.comp measurable_fst).smul
      ((sphereBivector_continuous continuous_id (contDiff_gradS (L.f_smooth i)).continuous).measurable.comp
        measurable_snd.snd)

theorem scaledGradient_norm (hn : 0 < n) (h u : ℝ) :
    ∀ᵐ p ∂L.observationLaw h u, ‖L.scaledGradient p‖ =
      Real.sqrt p.2.1*‖gradS (L.f p.1) p.2.2.2‖ := by
  filter_upwards [L.observationLaw_ae_sphere h u] with p hp
  have hTan : ⟪gradS (L.f p.1) p.2.2.2,p.2.2.2⟫_ℝ = 0 := proj_tangent hn hp _
  have hS := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sphereBivector_norm_sq_tangent hn hp hTan)
  simp only [scaledGradient,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hS]

/-- Integrated (M:36) cancellation before taking the input limit.
Cauchy–Schwarz is on the whole law carrying the row, log time and
heat fraction, so the total cost uses the single bracket L² budget. -/
theorem observationLaw_clipped_cancellation (hn : 0 < n) {h u : ℝ} (hh : 0 < h) (hu : 0 < u)
    (hMass : L.mass ≠ (⊤ : ℝ≥0∞)) {β : Sample n ι → ℝ}
    (hβ : Measurable β) (hβ₁ : ∀ᵐ p ∂L.observationLaw h u, 0 ≤ β p ∧ β p ≤ 1)
    {z : Sample n ι → Amb n ⊗[ℝ] Amb n} (hz : MemLp z 2 (L.observationLaw h u))
    {K ε : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (hεK : ε ≤ K/2) :
    let ν := L.observationLaw h u
    let Y := fun p => β p • radialDetector K (L.scaledGradient p-z p)
    let B := {p | β p ≠ 1} ∪ {p | ε < Real.sqrt p.2.1*‖gradS (L.f p.1) p.2.2.2‖}
    (∫ p,‖Y p+z p‖ ∂ν) ≤ ε*L.mass.toReal + (10/K)*(∫ p,‖z p‖^2 ∂ν) +
      (2*K)*ν.real B + Real.sqrt (ν.real B)*Real.sqrt (∫ p,‖z p‖^2 ∂ν) := by
  let ν := L.observationLaw h u
  let _ : IsFiniteMeasure ν := ⟨(L.observationLaw_univ hn hh hu).trans_lt (lt_top_iff_ne_top.2 hMass)⟩
  let y := fun p => L.scaledGradient p-z p
  let B := {p | β p ≠ 1} ∪ {p | ε < Real.sqrt p.2.1*‖gradS (L.f p.1) p.2.2.2‖}
  have hTail : MeasurableSet {p : Sample n ι | ε < Real.sqrt p.2.1*‖gradS (L.f p.1) p.2.2.2‖} :=
    measurableSet_lt measurable_const (measurable_from_prod_countable_right fun i =>
      (Real.continuous_sqrt.measurable.comp measurable_fst).mul
        ((contDiff_gradS (L.f_smooth i)).continuous.norm.measurable.comp measurable_snd.snd))
  have hB : MeasurableSet B := ((measurableSet_eq_fun hβ measurable_const).compl).union hTail
  have hy : AEStronglyMeasurable y ν := L.scaledGradient_measurable.aestronglyMeasurable.sub hz.aestronglyMeasurable
  have hGood : ∀ᵐ p ∂ν, p ∉ B → β p = 1 ∧ ‖y p+z p‖ ≤ ε := by
    filter_upwards [L.scaledGradient_norm hn h u] with p hp hb
    have h : β p = 1 ∧ Real.sqrt p.2.1*‖gradS (L.f p.1) p.2.2.2‖ ≤ ε := by
      simpa only [B,mem_union,not_or,mem_ofPred_eq,not_not,not_lt] using hb
    refine ⟨h.1,?_⟩
    dsimp only [y]
    rw [sub_add_cancel,hp]
    exact h.2
  have hC := charge_clipped_cancellation ν hB hβ.aestronglyMeasurable hy hz hβ₁ hK hε hεK hGood
  dsimp only at hC ⊢
  have hν : ν univ = L.mass := L.observationLaw_univ hn hh hu
  simpa only [Measure.real,hν,y,B] using hC

end RecoveryGradientList

end YauGap.Recovery
