module
public import R564R566.ParameterTruncate
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566
variable {Ω G I:Type*} [MeasurableSpace Ω] [AddCommGroup G] [Countable G] [Fintype I]
variable (μ:Measure Ω) [IsProbabilityMeasure μ]
variable (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))
include hT hf

theorem lastAverage_congr_ae (a:I → G) (last:G) (w:IntWeights) {g g':Ω → ℂ}
    (hgg:g=ᵐ[μ]g') :
    lastAverage T f a last w g =ᵐ[μ] lastAverage T f a last w g' := by
  have H : ∀ᵐ x ∂μ,∀ n:ℤ,g (T (n • last) x)=g' (T (n • last) x) :=
    ae_all_iff.mpr (fun n=>(hT _).quasiMeasurePreserving.ae hgg)
  filter_upwards [H] with x hx
  unfold lastAverage
  congr 1
  funext n
  rw [hx n]

theorem reducedAverage_measurable (a:I → G) (last:G) (α β w:IntWeights) (φ:Ω → ComplexDisk)
    (hφ:Measurable φ) : Measurable (reducedAverage T f a last α β w φ) := by
  unfold reducedAverage intAverage Finsupp.sum
  apply Finset.measurable_sum
  intro d hd
  apply Measurable.const_smul
  apply Finset.measurable_sum
  intro s hs
  apply Measurable.const_smul
  apply Measurable.mul
  · exact measurable_subtypeVal.comp (hφ.comp (hT _).measurable)
  · exact (orderCylinderAverage_continuous a last d β).measurable.comp
      (orbitEncode_measurable T _ (fun g=>(hT g).measurable)
         (orbitPair_measurable T f (fun g=>(hT g).measurable) hf a last s))

omit hT hf in
theorem reducedAverage_norm_le (a:I → G) (last:G) (α β w:IntWeights)
    (hα:IsFiniteProb α) (hβ:IsFiniteProb β) (hw:IsFiniteProb w) (φ:Ω → ComplexDisk) (x:Ω) :
    ‖reducedAverage T f a last α β w φ x‖ ≤ 1 := by
  unfold reducedAverage
  apply intAverage_prob_norm_le α hα
  intro d
  apply intAverage_prob_norm_le w hw
  intro s
  rw [norm_mul]
  exact mul_le_one₀ (disk_norm_le _) (norm_nonneg _)
    (intAverage_prob_norm_le β hβ _ _ (fun h=>orderCylinder_norm_le a last d h _))

def reducedLp (a:I → G) (last:G) (α β w:IntWeights) (hα:IsFiniteProb α) (hβ:IsFiniteProb β)
    (hw:IsFiniteProb w) (φ:Ω → ComplexDisk) (hφ:Measurable φ) :
    ParameterL2 μ :=
  (MemLp.of_bound (reducedAverage_measurable μ T f hT hf a last α β w φ hφ).aestronglyMeasurable 1
    (ae_of_all μ (reducedAverage_norm_le T f a last α β w hα hβ hw φ))).toLp _

theorem reducedLp_coe (a:I → G) (last:G) (α β w:IntWeights) (hα:IsFiniteProb α) (hβ:IsFiniteProb β)
    (hw:IsFiniteProb w) (φ:Ω → ComplexDisk) (hφ:Measurable φ) :
    reducedLp μ T f hT hf a last α β w hα hβ hw φ hφ =ᵐ[μ] reducedAverage T f a last α β w φ :=
  MemLp.coeFn_toLp _

theorem lower_reduction_L2 (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (a:I → G) (last:G) (α β w:IntWeights) (hα:IsFiniteProb α) (hβ:IsFiniteProb β) (hw:IsFiniteProb w)
    (φ:Ω → ComplexDisk) (hφ:Measurable φ) (η:ℝ) (hη:0≤η)
    (herr:∀ h∈β.coeff.support,lawL1 (lawTranslate h w-w) ≤ η) :
    ‖lastAverageOp μ T f hT hf a last (α*β) (lastDualLp μ T f hT hf a last w hw φ hφ) -
       reducedLp μ T f hT hf a last α β w hα hβ hw φ hφ‖ ≤ η := by
  let L := lastAverageOp μ T f hT hf a last (α*β) (lastDualLp μ T f hT hf a last w hw φ hφ)
  let R := reducedLp μ T f hT hf a last α β w hα hβ hw φ hφ
  have h : ∀ᵐ x ∂μ,‖(L-R) x‖≤η := by
    filter_upwards [Lp.coeFn_sub L R,
      lastAverageOp_coe μ T f hT hf a last (α*β) (lastDualLp μ T f hT hf a last w hw φ hφ),
      lastAverage_congr_ae μ T f hT hf a last (α*β) (lastDualLp_coe μ T f hT hf a last w hw φ hφ),
      reducedLp_coe μ T f hT hf a last α β w hα hβ hw φ hφ] with x h1 h2 h3 h4
    simp only [h1,Pi.sub_apply]
    change ‖lastAverageOp μ T f hT hf a last (α*β) (lastDualLp μ T f hT hf a last w hw φ hφ) x -
      reducedLp μ T f hT hf a last α β w hα hβ hw φ hφ x‖ ≤ η
    rw [h2,h3,h4]
    exact lower_reduction_pointwise T f hadd a last α β w hα hβ hw φ η herr x
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hη h

def pairedSquare (a:I → G) (last:G) (d:ℤ) (β β':IntWeights) (s:ℤ) (x:Ω) : ℝ :=
  ‖orderCylinderAverage a last d β (orbitEncode T (orbitPair T f a last s) x) -
    orderCylinderAverage a last d β' (orbitEncode T (orbitPair T f a last s) x)‖^2

theorem pairedSquare_integrable (a:I → G) (last:G) (d:ℤ) (β β':IntWeights) (s:ℤ) :
    Integrable (pairedSquare T f a last d β β' s) μ := by
  let e := orbitEncode T (orbitPair T f a last s)
  have he := orbitEncode_measurable T _ (fun g=>(hT g).measurable)
    (orbitPair_measurable T f (fun g=>(hT g).measurable) hf a last s)
  have hi : IsProbabilityMeasure (μ.map e) := by
    constructor
    rw [Measure.map_apply he MeasurableSet.univ,preimage_univ,measure_univ]
  exact (integrable_map_measure (orderCylinderProbe a last d β β').continuous.aestronglyMeasurable
    he.aemeasurable).mp ((orderCylinderProbe a last d β β').integrable _)

theorem reducedLp_difference_square (a:I → G) (last:G) (α β β' w:IntWeights)
    (hα:IsFiniteProb α) (hβ:IsFiniteProb β) (hβ':IsFiniteProb β') (hw:IsFiniteProb w)
    (φ:Ω → ComplexDisk) (hφ:Measurable φ) :
    ‖reducedLp μ T f hT hf a last α β w hα hβ hw φ hφ -
        reducedLp μ T f hT hf a last α β' w hα hβ' hw φ hφ‖^2 ≤
    intAverage α (fun d=>intAverage w (fun s=>∫ x,pairedSquare T f a last d β β' s x ∂μ)) := by
  let R := reducedLp μ T f hT hf a last α β w hα hβ hw φ hφ
  let R' := reducedLp μ T f hT hf a last α β' w hα hβ' hw φ hφ
  let P := fun d s=>pairedSquare T f a last d β β' s
  have hp := pairedSquare_integrable μ T f hT hf a last
  have hiw : ∀ d,Integrable (fun x=>intAverage w (fun s=>P d s x)) μ := by
    intro d
    unfold intAverage Finsupp.sum
    apply integrable_finsetSum
    intro s hs
    exact (hp d β β' s).smul (w.coeff s)
  have hi : Integrable (fun x=>intAverage α (fun d=>intAverage w (fun s=>P d s x))) μ := by
    unfold intAverage Finsupp.sum
    apply integrable_finsetSum
    intro d hd
    exact (hiw d).smul (α.coeff d)
  have he : ∀ᵐ x ∂μ, ‖(R-R') x‖^2 ≤ intAverage α (fun d=>intAverage w (fun s=>P d s x)) := by
    filter_upwards [Lp.coeFn_sub R R',reducedLp_coe μ T f hT hf a last α β w hα hβ hw φ hφ,
      reducedLp_coe μ T f hT hf a last α β' w hα hβ' hw φ hφ] with x hx hr hr'
    rw [hx]
    change ‖R x-R' x‖^2≤_
    change ‖reducedLp μ T f hT hf a last α β w hα hβ hw φ hφ x -
      reducedLp μ T f hT hf a last α β' w hα hβ' hw φ hφ x‖^2≤_
    rw [hr,hr']
    exact reduced_difference_square T f a last α β β' w hα hw φ x
  have hI := integral_mono_ae ((Lp.memLp (R-R')).integrable_norm_pow (p:=2) (by decide)) hi he
  rw [←parameterL2_norm_sq μ, intAverage_integral μ α _ hiw] at hI
  refine hI.trans_eq ?_
  apply intAverage_congr_support
  intro d hd
  exact intAverage_integral μ w (P d) (fun s=>hp d β β' s)

end PTZ.R564R566
