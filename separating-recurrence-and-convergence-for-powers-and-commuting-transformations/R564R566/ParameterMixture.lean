module
public import R564R566.ParameterCauchy
@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory

namespace PTZ.R564R566
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Genuine Bochner dominated convergence for mixtures, uniformly over arbitrary
finite terminal sets. The parameter may itself be a measurable auxiliary-path product. -/
theorem uniformTailCauchy_integral {P : Type*} [MeasurableSpace P]
    (μ : Measure P) [IsFiniteMeasure μ]
    (C : ℕ→Finset ℤ) (A : P→ℕ→ℤ→E)
    (hm : ∀ N t, AEStronglyMeasurable (fun u=>A u N t) μ)
    (B : ℝ) (hB : ∀ N t, ∀ᵐ u ∂μ, ‖A u N t‖ ≤ B)
    (h : ∀ᵐ u ∂μ, UniformTailCauchy C (A u)) :
    UniformTailCauchy C (fun N t=>∫ u,A u N t ∂μ) := by
  classical
  have hI : ∀ N t, Integrable (fun u=>A u N t) μ :=
    fun N t => (integrable_const B).mono' (hm N t) (hB N t)
  by_contra hn
  unfold UniformTailCauchy at hn
  push_neg at hn
  obtain ⟨ε,hε,hbad⟩ := hn
  choose N N' hN hN' t ht t' ht' he using hbad
  let F : ℕ→P→E := fun n u=> A u (N n) (t n)-A u (N' n) (t' n)
  have hFm : ∀ n,AEStronglyMeasurable (F n) μ :=
    fun n => (hm _ _).sub (hm _ _)
  have hFb : ∀ n,∀ᵐ u ∂μ,‖F n u‖ ≤ 2*B := by
    intro n
    filter_upwards [hB (N n) (t n),hB (N' n) (t' n)] with u hu hu'
    exact (norm_sub_le _ _).trans (by linarith)
  have hFlim : ∀ᵐ u ∂μ,Tendsto (fun n=>F n u) atTop (𝓝 (0:E)) := by
    filter_upwards [h] with u hu
    apply Metric.tendsto_atTop.mpr
    intro a ha
    obtain ⟨K,hK⟩ := hu a ha
    refine ⟨K,?_⟩
    intro n hn
    simpa [F,dist_zero_right] using hK (N n) (N' n) (hn.trans (hN n)) (hn.trans (hN' n)) (t n) (ht n) (t' n) (ht' n)
  have hLim := tendsto_integral_of_dominated_convergence (fun _ : P=>2*B) hFm
    (integrable_const _) hFb hFlim
  have H := Metric.tendsto_atTop.mp hLim ε hε
  obtain ⟨K,hK⟩ := H
  specialize hK K le_rfl
  simp only [integral_zero,dist_zero_right,F] at hK
  rw [integral_sub (hI _ _) (hI _ _)] at hK
  exact (not_lt_of_ge (he K)) hK

end PTZ.R564R566
