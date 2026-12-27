module

public import Mathlib

@[expose] public section

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal Classical

namespace PTZ.R132

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Approximate the indicator of an arbitrary open set pointwise by smooth compactly
supported functions taking values between zero and one. -/
lemma open_cutoffs {U : Set X} (hU : IsOpen U) :
    ∃ φ : ℕ → X → ℝ, (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n)) ∧
      (∀ n x, ‖φ n x‖ ≤ 1) ∧
      ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (U.indicator (fun _ => (1:ℝ)) x)) := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  let K (n : ℕ) := (thickening (ε n) Uᶜ)ᶜ ∩ closedBall (0:X) (n:ℝ)
  let V (n : ℕ) := U ∩ ball (0:X) ((n:ℝ) + 1)
  have hKV (n : ℕ) : K n ⊆ V n := by
    rintro x ⟨hx,hy⟩
    refine ⟨Classical.byContradiction fun h => hx (self_subset_thickening
      (show 0 < ε n by unfold ε; positivity) Uᶜ h), ?_⟩
    exact mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (by linarith))
  have hK (n : ℕ) : IsClosed (K n) :=
    isOpen_thickening.isClosed_compl.inter isClosed_closedBall
  have hV (n : ℕ) : IsOpen (V n) := hU.inter isOpen_ball
  choose φ hd hr hs he using fun n =>
    exists_contDiff_support_eq_eq_one_iff (n := (⊤:ℕ∞)) (hV n) (hK n) (hKV n)
  refine ⟨φ,fun n => ⟨hd n,?_⟩,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:X) ((n:ℝ) + 1))
    rw [hs n]
    exact fun _ h => ball_subset_closedBall h.2
  · intro n x
    have hx := hr n (mem_range_self (f := φ n) x)
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  · intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      obtain ⟨r,hr',hxr⟩ : ∃ r, 0 < r ∧ x ∉ thickening r Uᶜ := by
        have hn : x ∉ closure Uᶜ := by simpa [hU.isClosed_compl.closure_eq] using hx
        rw [closure_eq_iInter_thickening Uᶜ] at hn
        simpa using hn
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 r hr',
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (dist x 0))]
        with n hn hb
      exact ((he n x).mp ⟨fun h => hxr (thickening_mono hn.le Uᶜ h),
        mem_closedBall.mpr hb⟩).symm
    · rw [indicator_of_notMem hx]
      apply tendsto_const_nhds.congr'
      filter_upwards with n
      symm
      rw [← Function.notMem_support,hs n]
      exact fun h => hx h.1

/-- Smooth tests determine a vector measure of finite total variation on all Borel
sets, including sets of zero Lebesgue measure. -/
lemma vector_ext_test {μ ν : VectorMeasure X E} (hμ : μ.variation univ < ⊤)
    (hν : ν.variation univ < ⊤)
    (h : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ᵛ x, φ x ∂•μ) = ∫ᵛ x, φ x ∂•ν) : μ = ν := by
  have hopen (U : Set X) (hU : IsOpen U) : μ U = ν U := by
    obtain ⟨φ,hd,hb,ht⟩ := open_cutoffs hU
    have lim (σ : VectorMeasure X E) (hσ : σ.variation univ < ⊤) :
        Tendsto (fun n => ∫ᵛ x, φ n x ∂•σ) atTop (𝓝 (σ U)) := by
      letI : IsFiniteMeasure σ.variation := ⟨hσ⟩
      have L := VectorMeasure.tendsto_integral_of_dominated_convergence
        (μ := σ) (B := ContinuousLinearMap.lsmul ℝ ℝ)
        (f := U.indicator (fun _ => (1:ℝ))) (fun _ => (1:ℝ))
        (fun n => (hd n).1.continuous.aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall ht)
      rw [VectorMeasure.integral_indicator_const _ hU.measurableSet,
        ContinuousLinearMap.lsmul_apply,one_smul] at L
      exact L
    exact tendsto_nhds_unique ((lim μ hμ).congr' (Eventually.of_forall fun n =>
      h (φ n) (hd n).1 (hd n).2)) (lim ν hν)
  exact VectorMeasure.ext_of_generateFrom {s : Set X | IsOpen s} hopen
    BorelSpace.measurable_eq isPiSystem_isOpen (hopen univ isOpen_univ)

end PTZ.R132
