module

public import Gap.Recovery.LpHeatContinuity
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ProbabilityTheory
open scoped ENNReal

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem measure_integral_comp {N : Type*} [MeasurableSpace N] (K : Kernel M N) [IsSFiniteKernel K]
    {f : N → ℝ} (hf : Integrable f (K ∘ₘ μ)) :
    (∫ y, f y ∂(K ∘ₘ μ)) = ∫ x, ∫ y, f y ∂K x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

theorem square_average_le {ν : Measure M} [IsProbabilityMeasure ν] {f : M → ℝ}
    (hf : Integrable f ν) (hSq : Integrable (fun x => f x ^ 2) ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  have hc : ConvexOn ℝ (univ : Set ℝ) (fun x : ℝ => x ^ (2 : ℕ)) :=
    Even.convexOn_pow (by decide : Even (2 : ℕ))
  exact hc.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) hf hSq

def markovAverage (K : Kernel M M) (f : Lp ℝ 2 μ) (x : M) : ℝ :=
  ∫ y, f y ∂K x

theorem markovAverage_square_le (K : Kernel M M) [IsMarkovKernel K]
    (hStat : K ∘ₘ μ = μ) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (markovAverage K f x) ^ 2 ≤ ∫ y, f y ^ 2 ∂K x := by
  have hi : Integrable f (K ∘ₘ μ) := hStat.symm ▸ (Lp.memLp f).integrable (by norm_num)
  have hSq : Integrable (fun y => f y ^ 2) (K ∘ₘ μ) := hStat.symm ▸ (Lp.memLp f).integrable_sq
  filter_upwards [Measure.ae_integrable_of_integrable_comp hi,
    Measure.ae_integrable_of_integrable_comp hSq] with x hx hs
  exact square_average_le hx hs

theorem markovAverage_memLp (K : Kernel M M) [IsMarkovKernel K]
    (hStat : K ∘ₘ μ = μ) (f : Lp ℝ 2 μ) : MemLp (markovAverage K f) 2 μ := by
  have hM := (Lp.stronglyMeasurable f).integral_kernel (κ := K)
  apply (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).2
  have hSq : Integrable (fun y => f y ^ 2) (K ∘ₘ μ) := hStat.symm ▸ (Lp.memLp f).integrable_sq
  have hInt := Measure.integrable_integral_norm_of_integrable_comp hSq
  simp only [Real.norm_of_nonneg (sq_nonneg _)] at hInt
  apply hInt.mono' (hM.aestronglyMeasurable.pow 2)
  filter_upwards [markovAverage_square_le K hStat f] with x hx
  change ‖(markovAverage K f x) ^ 2‖ ≤ _
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- The actual Markov integral action on L², with norm at most one. -/
def markovL2 (K : Kernel M M) [IsMarkovKernel K] (hStat : K ∘ₘ μ = μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  let P : Lp ℝ 2 μ → Lp ℝ 2 μ := fun f => (markovAverage_memLp K hStat f).toLp (markovAverage K f)
  have hRep (f : Lp ℝ 2 μ) : P f =ᵐ[μ] markovAverage K f := MemLp.coeFn_toLp _
  have hI (f : Lp ℝ 2 μ) : Integrable f (K ∘ₘ μ) := hStat.symm ▸ (Lp.memLp f).integrable (by norm_num)
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := P
      map_add' := by
        intro f g
        apply Lp.ext
        have hEq : (f + g : Lp ℝ 2 μ) =ᵐ[K ∘ₘ μ] fun y => f y + g y :=
          hStat.symm ▸ Lp.coeFn_add f g
        filter_upwards [hRep (f+g), hRep f, hRep g, Lp.coeFn_add (P f) (P g),
          Measure.ae_ae_of_ae_comp hEq, Measure.ae_integrable_of_integrable_comp (hI f),
          Measure.ae_integrable_of_integrable_comp (hI g)] with x hfg hf hg hs he hfi hgi
        rw [hfg, hs, Pi.add_apply, hf, hg]
        unfold markovAverage
        rw [integral_congr_ae he, integral_add hfi hgi]
      map_smul' := by
        intro c f
        apply Lp.ext
        have hEq : (c • f : Lp ℝ 2 μ) =ᵐ[K ∘ₘ μ] fun y => c * f y :=
          hStat.symm ▸ Lp.coeFn_smul c f
        filter_upwards [hRep (c • f), hRep f, Lp.coeFn_smul c (P f),
          Measure.ae_ae_of_ae_comp hEq] with x hcf hf hs he
        change P (c • f) x = (c • P f) x
        rw [hcf, hs, Pi.smul_apply, smul_eq_mul, hf]
        unfold markovAverage
        rw [integral_congr_ae he, integral_const_mul] }
  refine L.mkContinuous 1 fun f => ?_
  simp only [one_mul]
  change ‖P f‖ ≤ ‖f‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [real_Lp_normSq, real_Lp_normSq]
  have hSq : Integrable (fun y => f y ^ 2) (K ∘ₘ μ) := hStat.symm ▸ (Lp.memLp f).integrable_sq
  have hInt := Measure.integrable_integral_norm_of_integrable_comp hSq
  simp only [Real.norm_of_nonneg (sq_nonneg _)] at hInt
  have hFub := measure_integral_comp K hSq
  calc
    _ ≤ ∫ x, ∫ y, f y ^ 2 ∂K x ∂μ := by
      apply integral_mono_ae (Lp.memLp (P f)).integrable_sq hInt
      filter_upwards [hRep f, markovAverage_square_le K hStat f] with x hx hj
      simpa only [hx] using hj
    _ = _ := by rw [← hFub, hStat]

theorem markovL2_ae (K : Kernel M M) [IsMarkovKernel K] (hStat : K ∘ₘ μ = μ) (f : Lp ℝ 2 μ) :
    markovL2 K hStat f =ᵐ[μ] markovAverage K f := by
  change (markovAverage_memLp K hStat f).toLp (markovAverage K f) =ᵐ[μ] _
  exact MemLp.coeFn_toLp _

theorem markovL2_norm_le (K : Kernel M M) [IsMarkovKernel K] (hStat : K ∘ₘ μ = μ) :
    ‖markovL2 K hStat‖ ≤ 1 := by
  unfold markovL2
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem markovL2_nonneg (K : Kernel M M) [IsMarkovKernel K] (hStat : K ∘ₘ μ = μ)
    (f : Lp ℝ 2 μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∀ᵐ x ∂μ, 0 ≤ markovL2 K hStat f x := by
  have hf' : ∀ᵐ x ∂(K ∘ₘ μ), 0 ≤ f x := hStat.symm ▸ hf
  filter_upwards [markovL2_ae K hStat f, Measure.ae_ae_of_ae_comp hf'] with x hx hfx
  rw [hx]
  exact integral_nonneg_of_ae hfx

theorem markovL2_le_const (K : Kernel M M) [IsMarkovKernel K] (hStat : K ∘ₘ μ = μ)
    (f : Lp ℝ 2 μ) (B : ℝ) (hf : ∀ᵐ x ∂μ, f x ≤ B) :
    ∀ᵐ x ∂μ, markovL2 K hStat f x ≤ B := by
  have hf' : ∀ᵐ x ∂(K ∘ₘ μ), f x ≤ B := hStat.symm ▸ hf
  have hi : Integrable f (K ∘ₘ μ) := hStat.symm ▸ (Lp.memLp f).integrable (by norm_num)
  filter_upwards [markovL2_ae K hStat f, Measure.ae_ae_of_ae_comp hf',
    Measure.ae_integrable_of_integrable_comp hi] with x hx hfx hxi
  rw [hx]
  simpa [markovAverage] using integral_mono_ae hxi (integrable_const B) hfx

private theorem markovL2_inner_joint (K : Kernel M M) [IsMarkovKernel K]
    (hStat : K ∘ₘ μ = μ) (f g : Lp ℝ 2 μ) :
    ⟪markovL2 K hStat f, g⟫_ℝ = ∫ p, g p.1 * f p.2 ∂(μ ⊗ₘ K) := by
  let Q := μ ⊗ₘ K
  have hFst : MeasurePreserving (Prod.fst : M × M → M) Q μ :=
    ⟨measurable_fst, Measure.fst_compProd μ K⟩
  have hSnd : MeasurePreserving (Prod.snd : M × M → M) Q μ :=
    ⟨measurable_snd, (Measure.snd_compProd μ K).trans hStat⟩
  have hg := (Lp.memLp g).comp_measurePreserving hFst
  have hf := (Lp.memLp f).comp_measurePreserving hSnd
  have hI : Integrable (fun p : M × M => g p.1 * f p.2) Q := hg.integrable_mul hf
  rw [L2.inner_def, Measure.integral_compProd hI]
  apply integral_congr_ae
  filter_upwards [markovL2_ae K hStat f] with x hx
  change g x * markovL2 K hStat f x = ∫ y, g x * f y ∂K x
  rw [hx, integral_const_mul]
  rfl

/-- Detailed balance gives self-adjointness on actual L², even with
singular transition measures. -/
theorem markovL2_symmetric (K : Kernel M M) [IsMarkovKernel K] (hStat : K ∘ₘ μ = μ)
    (hBalance : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K) (f g : Lp ℝ 2 μ) :
    ⟪markovL2 K hStat f, g⟫_ℝ = ⟪f, markovL2 K hStat g⟫_ℝ := by
  rw [real_inner_comm (markovL2 K hStat g) f,
    markovL2_inner_joint K hStat, markovL2_inner_joint K hStat]
  let F : M × M → ℝ := fun p => f p.1 * g p.2
  have hF : Measurable F :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  have hSwap := integral_map (μ := μ ⊗ₘ K) measurable_swap.aemeasurable
    (f := F) hF.aestronglyMeasurable
  rw [hBalance] at hSwap
  simpa [F, mul_comm] using hSwap.symm

/-- Symmetric densities produce a swap-invariant joint measure. The
symmetry may only hold almost everywhere on the actual product law. -/
theorem map_prodSwap_withDensity_of_ae_symm (d : M × M → ℝ≥0∞) (hd : Measurable d)
    (hSym : d =ᵐ[μ.prod μ] fun p => d p.swap) :
    ((μ.prod μ).withDensity d).map Prod.swap = (μ.prod μ).withDensity d := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hFSwap : Measurable (fun p : M × M => F p.swap) := hF.comp measurable_swap
  rw [lintegral_map hF measurable_swap,
    lintegral_withDensity_eq_lintegral_mul _ hd hFSwap,
    lintegral_withDensity_eq_lintegral_mul _ hd hF]
  have he : (fun p => d p * F p.swap) =ᵐ[μ.prod μ] fun p => d p.swap * F p.swap :=
    hSym.mono fun p hp => congrArg (· * F p.swap) hp
  change (∫⁻ p, d p * F p.swap ∂μ.prod μ) = ∫⁻ p, d p * F p ∂μ.prod μ
  rw [lintegral_congr_ae he]
  exact lintegral_prod_swap (μ := μ) (ν := μ) (fun p => d p * F p)

/-- Detailed balance also identifies the stationary first marginal. -/
theorem stationary_of_joint_swap (K : Kernel M M) [IsMarkovKernel K]
    (hBalance : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K) : K ∘ₘ μ = μ := by
  have h := congrArg Measure.fst hBalance
  simpa only [Measure.fst_map_swap, Measure.snd_compProd, Measure.fst_compProd] using h

end YauGap.Recovery
