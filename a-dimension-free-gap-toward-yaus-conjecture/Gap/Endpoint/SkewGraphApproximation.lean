module

public import Gap.Endpoint.BoundedHeatGraphApproximation
public import Gap.Angular.SobolevMultiplierLimit
public import Gap.Angular.WeakSobolevProduct
public import Gap.Endpoint.FourthProductContinuity

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ}

/-- The same positive-heat subsequence simultaneously approximates two
actual bounded response jets, with strong second-order convergence and
pointwise convergence of both values on the physical sphere. -/
theorem bounded_round_heat_graph_joint_approximation (hn : 0 < n)
    (u v : RoundDomain n) {B C : ℝ}
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C) :
    ∃ (f g : ℕ → Amb n → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hg : ∀ j, ContDiff ℝ ∞ (g j)),
      (∀ j x, ‖x‖ = Real.sqrt n → |f j x| ≤ B ∧ |g j x| ≤ C) ∧
      Tendsto (fun j => smoothRoundH2 (round n) (round_support n) (f j) (hf j)) atTop (𝓝 u) ∧
      Tendsto (fun j => smoothRoundH2 (round n) (round_support n) (g j) (hg j)) atTop (𝓝 v) ∧
      (∀ᵐ x ∂round n, Tendsto (fun j => f j x) atTop (𝓝 (roundH2Value u x))) ∧
      ∀ᵐ x ∂round n, Tendsto (fun j => g j x) atTop (𝓝 (roundH2Value v x)) := by
  let μ := round n
  obtain ⟨f,hf,hfb,hfl⟩ := bounded_round_heat_graph_approximation hn u hu
  obtain ⟨g,hg,hgb,hgl⟩ := bounded_round_heat_graph_approximation hn v hv
  let U j := smoothRoundH2 μ (round_support n) (f j) (hf j)
  let V j := smoothRoundH2 μ (round_support n) (g j) (hg j)
  have hUV : Tendsto (fun j => roundH2Value (U j)) atTop (𝓝 (roundH2Value u)) :=
    (roundH2Value.continuous.tendsto u).comp hfl
  obtain ⟨k,hk,hUp⟩ := (tendstoInMeasure_of_tendsto_Lp hUV).exists_seq_tendsto_ae
  have hVU : Tendsto (fun j => roundH2Value (V (k j))) atTop (𝓝 (roundH2Value v)) :=
    ((roundH2Value.continuous.tendsto v).comp hgl).comp hk.tendsto_atTop
  obtain ⟨l,hl,hVp⟩ := (tendstoInMeasure_of_tendsto_Lp hVU).exists_seq_tendsto_ae
  let b j := k (l j)
  have hbl : Tendsto b atTop atTop := hk.tendsto_atTop.comp hl.tendsto_atTop
  refine ⟨f ∘ b,g ∘ b,fun j => hf (b j),fun j => hg (b j),fun j x hx => ⟨hfb (b j) x hx,hgb (b j) x hx⟩,
    hfl.comp hbl,hgl.comp hbl,?_,?_⟩
  · have hEq (j : ℕ) : roundH2Value (U (b j)) =ᵐ[μ] f (b j) :=
      (memLp_roundSupport (round_support n) (hf (b j)).continuous).coeFn_toLp
    filter_upwards [hUp,(ae_all_iff).mpr hEq] with x hx he
    exact (hx.comp hl.tendsto_atTop).congr he
  · have hEq (j : ℕ) : roundH2Value (V (b j)) =ᵐ[μ] g (b j) :=
      (memLp_roundSupport (round_support n) (hg (b j)).continuous).coeFn_toLp
    filter_upwards [hVp,(ae_all_iff).mpr hEq] with x hx he
    exact hx.congr he

/-- Pointwise multiplication of a round L² jet by a fixed bounded
scalar representative. -/
def boundedRoundProduct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Amb n → ℝ) (hf : AEStronglyMeasurable f (round n))
    {M : ℝ} (hfB : ∀ᵐ x ∂round n, |f x| ≤ M) (u : Lp E 2 (round n)) : Lp E 2 (round n) :=
  (memLp_round_bdd_smul hf (Lp.memLp u) hfB).toLp (fun x => f x • u x)

theorem boundedRoundProduct_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Amb n → ℝ) (hf : AEStronglyMeasurable f (round n))
    {M : ℝ} (hfB : ∀ᵐ x ∂round n, |f x| ≤ M) (u : Lp E 2 (round n)) :
    boundedRoundProduct f hf hfB u =ᵐ[round n] fun x => f x • u x := MemLp.coeFn_toLp _

/-- Strong L² convergence of a bounded scalar product against a weak
Hilbert-valued jet, represented by the actual pointwise multiplication. -/
theorem bounded_round_product_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℕ → Amb n → ℝ} {u : Amb n → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ j, AEStronglyMeasurable (f j) (round n))
    (hu : AEStronglyMeasurable u (round n)) (hfB : ∀ j, ∀ᵐ x ∂round n, |f j x| ≤ M)
    (huB : ∀ᵐ x ∂round n, |u x| ≤ M)
    (hLim : ∀ᵐ x ∂round n, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    {V : ℕ → Lp E 2 (round n)} {v : Lp E 2 (round n)}
    (hV : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun j => boundedRoundProduct (f j) (hf j) (hfB j) (V j)) atTop
      (𝓝 (boundedRoundProduct u hu huB v)) := by
  have hErr := roundLp_sq_error_of_limit hV (fun _ => EventuallyEq.rfl) EventuallyEq.rfl
  have hProd := strongLTwo_smul_convergence hf hu hM hfB huB hLim
    (fun j => Lp.memLp (V j)) (Lp.memLp v) hErr
  exact tendsto_toLp_of_norm_sq_difference
    (fun j => memLp_round_bdd_smul (hf j) (Lp.memLp (V j)) (hfB j))
    (memLp_round_bdd_smul hu (Lp.memLp v) huB) hProd

end YauGap.Endpoint
