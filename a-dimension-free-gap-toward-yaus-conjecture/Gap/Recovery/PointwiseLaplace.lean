module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

/-- A jointly measurable heat field with an integrable uniform envelope
has the same Laplace integral as its Bochner L² orbit, in actual
almost-everywhere scalar values. The proof uses Fubini against arbitrary
L² tests rather than point evaluation on equivalence classes. -/
theorem ae_lp_integral_eq_pointwise {T M : Type*} [MeasurableSpace T] [MeasurableSpace M]
    (ν : Measure T) [SFinite ν] (μ : Measure M) [IsFiniteMeasure μ]
    (u : T → Lp ℝ 2 μ) (g : T × M → ℝ) (B : T → ℝ)
    (hu : Integrable u ν) (hg : Measurable g) (hB : Integrable B ν)
    (hEnvelope : ∀ t x, |g (t, x)| ≤ B t)
    (hRep : ∀ᵐ t ∂ν, u t =ᵐ[μ] fun x => g (t, x)) :
    (∫ t, u t ∂ν : Lp ℝ 2 μ) =ᵐ[μ] fun x => ∫ t, g (t, x) ∂ν := by
  let G : M → ℝ := fun x => ∫ t, g (t, x) ∂ν
  have hG : MemLp G 2 μ := by
    refine MemLp.of_bound hg.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (∫ t, B t ∂ν) (Filter.Eventually.of_forall fun x => ?_)
    have hi : Integrable (fun t => g (t, x)) ν :=
      hB.mono' (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => hEnvelope t x)
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hi.norm hB (fun t => hEnvelope t x))
  let v := hG.toLp G
  let w := ∫ t, u t ∂ν
  have hEq (φ : Lp ℝ 2 μ) : ⟪φ, w⟫_ℝ = ⟪φ, v⟫_ℝ := by
    have hφ : Integrable φ μ := (Lp.memLp φ).integrable (by norm_num)
    have hProd : Integrable (fun p : T × M => g p * φ p.2) (ν.prod μ) := by
      refine (hB.mul_prod hφ.norm).mono'
        (hg.aestronglyMeasurable.mul hφ.aestronglyMeasurable.comp_snd) ?_
      exact Filter.Eventually.of_forall fun p => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hEnvelope p.1 p.2) (norm_nonneg _)
    calc
      _ = ∫ t, ⟪φ, u t⟫_ℝ ∂ν := ((innerSL ℝ φ).integral_comp_comm hu).symm
      _ = ∫ t, ∫ x, g (t, x) * φ x ∂μ ∂ν := by
        apply integral_congr_ae
        filter_upwards [hRep] with t ht
        rw [L2.inner_def]
        apply integral_congr_ae
        exact ht.mono fun x hx => by
          change u t x * φ x = g (t, x) * φ x
          rw [hx]
      _ = ∫ x, ∫ t, g (t, x) * φ x ∂ν ∂μ := integral_integral_swap hProd
      _ = ⟪φ, v⟫_ℝ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hG.coeFn_toLp] with x hx
        change (∫ t, g (t, x) * φ x ∂ν) = v x * φ x
        rw [integral_mul_const, hx]
  have hZero : ⟪w - v, w - v⟫_ℝ = 0 := by
    rw [inner_sub_right, hEq, sub_self]
  have hE : w = v := sub_eq_zero.mp (inner_self_eq_zero.mp hZero)
  change w =ᵐ[μ] G
  rw [hE]
  exact hG.coeFn_toLp

end YauGap.Recovery
