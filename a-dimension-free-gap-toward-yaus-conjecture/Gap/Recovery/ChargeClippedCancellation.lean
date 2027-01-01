module

public import Gap.Recovery.RadialDetector
public import Gap.Angular.AngularIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory
open scoped ENNReal

variable {Ω V : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A finite-measure cancellation estimate for the clipped vector plus the
local potential. The terms are the large-potential tail and the two costs
on the discarded set in (M:36). -/
theorem charge_clipped_cancellation (μ : Measure Ω) [IsFiniteMeasure μ]
    {β : Ω → ℝ} {y z : Ω → V} {B : Set Ω} (hB : MeasurableSet B)
    (hβ : AEStronglyMeasurable β μ) (hy : AEStronglyMeasurable y μ) (hz : MemLp z 2 μ)
    (hβBound : ∀ᵐ x ∂μ, 0 ≤ β x ∧ β x ≤ 1)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (hεK : ε ≤ K/2)
    (hGood : ∀ᵐ x ∂μ, x ∉ B → β x = 1 ∧ ‖y x+z x‖ ≤ ε) :
    let Y := fun x => β x • radialDetector K (y x)
    (∫ x, ‖Y x+z x‖ ∂μ) ≤
      ε*(μ.real univ) + (10/K)*(∫ x, ‖z x‖^2 ∂μ) +
        (2*K)*(μ.real B) + Real.sqrt (μ.real B)*Real.sqrt (∫ x, ‖z x‖^2 ∂μ) := by
  let Y := fun x => β x • radialDetector K (y x)
  have hY_bound : ∀ᵐ x ∂μ, ‖Y x‖ ≤ 2*K := hβBound.mono fun x hx => by
    change ‖β x • radialDetector K (y x)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans (radialDetector_norm_le hK _)
  have hY : Integrable Y μ := (integrable_const (2*K)).mono'
    (hβ.smul ((radialDetector_contDiff hK).continuous.comp_aestronglyMeasurable hy)) hY_bound
  have hI := (hY.add (hz.integrable (by norm_num))).norm
  have hzn : MemLp (fun x => ‖z x‖) 2 μ := hz.norm
  have hz₂ : Integrable (fun x => ‖z x‖^2) μ :=
    (memLp_two_iff_integrable_sq hzn.aestronglyMeasurable).1 hzn
  have hzI : Integrable (fun x => ‖z x‖) μ := hz.norm.integrable (by norm_num)
  have hBadPt : ∀ᵐ x ∂μ, ‖Y x+z x‖ ≤ 2*K+‖z x‖ := hY_bound.mono fun x hx =>
    (norm_add_le _ _).trans (add_le_add_left hx _)
  have hGoodPt : ∀ᵐ x ∂μ.restrict Bᶜ, ‖Y x+z x‖ ≤ ε+(10/K)*‖z x‖^2 := by
    have hBe : ∀ᵐ x ∂μ.restrict Bᶜ, x ∈ Bᶜ := ae_restrict_mem hB.compl
    filter_upwards [ae_restrict_of_ae hGood,ae_restrict_of_ae hBadPt,hBe] with x hx hg hb
    obtain ⟨hβx,hSum⟩ := hx hb
    by_cases hyx : ‖y x‖ ≤ K
    · change ‖β x • radialDetector K (y x)+z x‖ ≤ _
      rw [hβx,one_smul,radialDetector_eq_self hK hyx]
      exact hSum.trans (le_add_of_nonneg_right (by positivity))
    have ht : K/2 ≤ ‖z x‖ := by
      have hTri := norm_sub_le (y x+z x) (z x)
      rw [add_sub_cancel_right] at hTri
      linarith only [not_le.mp hyx,hεK,hSum,hTri]
    have hMul := mul_le_mul_of_nonneg_right ht (show 0 ≤ (10/K)*‖z x‖ by positivity)
    have hCancel : (K/2)*((10/K)*‖z x‖) = 5*‖z x‖ := by field_simp <;> ring
    rw [hCancel] at hMul
    exact hg.trans (by nlinarith only [hMul,ht,hε])
  have hGoodMass : (∫ x in Bᶜ, ‖Y x+z x‖ ∂μ) ≤
      ε*(μ.real univ)+(10/K)*(∫ x, ‖z x‖^2 ∂μ) := by
    have hR : Integrable (fun x => ε+(10/K)*‖z x‖^2) μ :=
      (integrable_const ε).add (hz₂.const_mul _)
    refine (integral_mono_ae hI.restrict hR.restrict hGoodPt).trans ?_
    refine (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => by positivity) hR).trans_eq ?_
    rw [integral_add (integrable_const ε) (hz₂.const_mul (10/K)),integral_const,integral_const_mul]
    ring
  have hBadMass : (∫ x in B, ‖Y x+z x‖ ∂μ) ≤
      (2*K)*(μ.real B)+Real.sqrt (μ.real B)*Real.sqrt (∫ x, ‖z x‖^2 ∂μ) := by
    have hR : Integrable (fun x => 2*K+‖z x‖) (μ.restrict B) := (integrable_const _).add hzI.restrict
    refine (integral_mono_ae hI.restrict hR (ae_restrict_of_ae hBadPt)).trans ?_
    rw [integral_add (integrable_const (2*K)) (hzI.restrict (s := B)),integral_const]
    have hMass : (μ.restrict B).real univ = μ.real B := by simp [measureReal_def]
    rw [hMass,smul_eq_mul,mul_comm (μ.real B) (2*K)]
    apply add_le_add_right
    have hCS := integral_abs_mul_le_sqrt_mul_sqrt
      (memLp_const (1:ℝ) (μ := μ.restrict B) (p := 2)) (hz.norm.restrict B)
    simp only [abs_one,one_mul,abs_norm,one_pow,integral_const,smul_eq_mul,mul_one,hMass] at hCS
    refine hCS.trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => sq_nonneg _) hz₂
  change (∫ x, ‖Y x+z x‖ ∂μ) ≤ _
  have hSum := integral_add_compl hB hI
  simp only [Pi.add_apply] at hSum
  rw [← hSum]
  linarith only [hGoodMass,hBadMass]

end YauGap.Recovery
