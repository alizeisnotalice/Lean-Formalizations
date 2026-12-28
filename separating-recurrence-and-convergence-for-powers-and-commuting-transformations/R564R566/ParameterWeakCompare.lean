module
public import R564R566.ParameterCompare
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566
theorem WeakVectorTendsto.clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {x:ℕ → E} {y:E} (h:WeakVectorTendsto x y) (A:E →L[ℂ]E) :
    WeakVectorTendsto (fun n=>A (x n)) (A y) := by
  intro z
  simp_rw [←ContinuousLinearMap.adjoint_inner_right]
  exact h (A.adjoint z)

theorem intAverage_tendsto {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w:IntWeights) {x:ℕ → ℤ → E} {y:ℤ → E} (h:∀ d∈w.coeff.support,Tendsto (fun n=>x n d) atTop (𝓝 (y d))) :
    Tendsto (fun n=>intAverage w (x n)) atTop (𝓝 (intAverage w y)) := by
  unfold intAverage Finsupp.sum
  exact tendsto_finsetSum _ (fun d hd=>tendsto_const_nhds.smul (h d hd))

variable {Ω G I:Type*} [MeasurableSpace Ω] [AddCommGroup G] [Countable G] [Fintype I]
variable (μ:Measure Ω) [IsProbabilityMeasure μ]
variable (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))
include hT hf

/-- Weakly convergent upper dual subsequence, actual law replacement, square Jensen,
and passage to the limit through weak lower semicontinuity. -/
theorem weakDual_compare_limit (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (a:I → G) (last:G) (α β β':IntWeights) (hα:IsFiniteProb α) (hβ:IsFiniteProb β) (hβ':IsFiniteProb β')
    (w:ℕ → IntWeights) (hw:∀ n,IsFiniteProb (w n)) (φ:ℕ → Ω → ComplexDisk) (hφ:∀ n,Measurable (φ n))
    (R:ParameterL2 μ) (hR:WeakVectorTendsto (fun n=>lastDualLp μ T f hT hf a last (w n) (hw n) (φ n) (hφ n)) R)
    (η δ:ℝ) (hη:0≤η) (hδ:0≤δ)
    (hAbs : ∀ᶠ n in atTop,∀ h∈β.coeff.support,lawL1 (lawTranslate h (w n)-w n) ≤ η)
    (hAbs' : ∀ᶠ n in atTop,∀ h∈β'.coeff.support,lawL1 (lawTranslate h (w n)-w n) ≤ η)
    (hErr : ∀ᶠ n in atTop,intAverage α (fun d=>intAverage (w n) (fun s=>
       ∫ x,pairedSquare T f a last d β β' s x ∂μ)) ≤ δ^2) :
    ‖lastAverageOp μ T f hT hf a last (α*β) R -
        lastAverageOp μ T f hT hf a last (α*β') R‖ ≤ 2*η+δ := by
  let A := lastAverageOp μ T f hT hf a last (α*β)-lastAverageOp μ T f hT hf a last (α*β')
  let Q := fun n=>lastDualLp μ T f hT hf a last (w n) (hw n) (φ n) (hφ n)
  have hnorm : ∀ᶠ n in atTop, ‖A (Q n)‖ ≤ 2*η+δ := by
    filter_upwards [hAbs,hAbs',hErr] with n hn hn' he
    let B := reducedLp μ T f hT hf a last α β (w n) hα hβ (hw n) (φ n) (hφ n)
    let B' := reducedLp μ T f hT hf a last α β' (w n) hα hβ' (hw n) (φ n) (hφ n)
    have h1 : ‖lastAverageOp μ T f hT hf a last (α*β) (Q n)-B‖ ≤ η :=
      lower_reduction_L2 μ T f hT hf hadd a last α β _ hα hβ (hw n) (φ n) (hφ n) η hη hn
    have h2 : ‖lastAverageOp μ T f hT hf a last (α*β') (Q n)-B'‖ ≤ η :=
      lower_reduction_L2 μ T f hT hf hadd a last α β' _ hα hβ' (hw n) (φ n) (hφ n) η hη hn'
    have h3 : ‖B-B'‖^2 ≤ δ^2 :=
      (reducedLp_difference_square μ T f hT hf a last α β β' _ hα hβ hβ' (hw n) (φ n) (hφ n)).trans he
    have h4 : ‖B-B'‖≤δ := by nlinarith [norm_nonneg (B-B')]
    have hdecomp : A (Q n) =
      (lastAverageOp μ T f hT hf a last (α*β) (Q n)-B)+(B-B')+
       (B'-lastAverageOp μ T f hT hf a last (α*β') (Q n)) := by simp [A]
    rw [hdecomp]
    have ht1 := norm_add_le ((lastAverageOp μ T f hT hf a last (α*β) (Q n)-B)+(B-B'))
      (B'-lastAverageOp μ T f hT hf a last (α*β') (Q n))
    have ht2 := norm_add_le (lastAverageOp μ T f hT hf a last (α*β) (Q n)-B) (B-B')
    rw [norm_sub_rev] at h2
    linarith
  exact weakVector_norm_bound (hR.clm A) (by positivity) hnorm

end PTZ.R564R566
