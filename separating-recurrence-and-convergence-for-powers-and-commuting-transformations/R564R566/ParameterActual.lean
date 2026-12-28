module
public import R564R566.ParameterInduction
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

variable {Ω:Type*} [MeasurableSpace Ω] {G:Type} [AddCommGroup G] [Countable G] {k:ℕ}
variable (T : G → Ω → Ω) (f:Fin k → Ω → ComplexDisk)

def orbitOrigin (i:Fin k) (x:OrbitConfig G (Fin k)) : ComplexDisk := x 0 i

theorem orbitOrigin_continuous (i:Fin k) : Continuous (orbitOrigin (G:=G) i) :=
  (continuous_apply i).comp (continuous_apply 0)

theorem orbitOrigin_average (a:Fin k → G) (w:IntWeights) (x:Ω) :
    convolutionAverage (orbitShift (I:=Fin k)) orbitOrigin a w (orbitEncode T f x) =
      convolutionAverage T f a w x := by
  unfold convolutionAverage
  congr 1
  funext n
  unfold shiftedProduct
  simp [orbitOrigin,orbitShift,orbitEncode]

theorem convolutionAverage_measurable (μ:Measure Ω) (hT:∀ g,MeasurePreserving (T g) μ μ)
    (hf:∀ i,Measurable (f i)) (a:Fin k → G) (w:IntWeights) :
    Measurable (convolutionAverage T f a w) := by
  unfold convolutionAverage intAverage Finsupp.sum
  exact Finset.measurable_sum _ (fun n _=>
    (shiftedProduct_measurable μ T f hT hf a n).const_smul _)

/-- A genuine ergodic factor removes ANY separability assumption on the original
probability space.  The coding retains every integer orbit coordinate. -/
theorem parameterized_convolution_actual (P:IntegerParameterLaw) (μ:Measure Ω) [IsProbabilityMeasure μ]
    (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))
    (hadd:∀ h k x,T (h+k) x=T h (T k x)) (a:Fin k → G) :
    ∀ᵐ u ∂parameterMeasure,∀ r,ConvolutionSquareCauchy P μ T f a u r := by
  let E := orbitEncode T f
  have hE : Measurable E := orbitEncode_measurable T f (fun g=>(hT g).measurable) hf
  let ν : Measure (OrbitConfig G (Fin k)) := μ.map E
  letI : IsProbabilityMeasure ν := by
    constructor
    rw [show ν=μ.map E by rfl,Measure.map_apply hE MeasurableSet.univ,preimage_univ,measure_univ]
  have hν : ∀ g:G,MeasurePreserving (orbitShift (I:=Fin k) g) ν ν :=
    fun g=>orbitEncode_invariant T f μ hT hadd hf g
  letI : MeasurableSpace.CountablyGenerated (OrbitConfig G (Fin k)) := inferInstance
  letI : MeasureTheory.IsSeparable ν := inferInstance
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  letI : SecondCountableTopology (ParameterL2 ν) := by unfold ParameterL2; infer_instance
  letI : SeparableSpace (ParameterL2 ν) := inferInstance
  have hu := parameterized_convolution_separable P k _ ν (orbitShift (I:=Fin k))
    orbitOrigin hν (fun i=>(orbitOrigin_continuous i).measurable) orbitShift_zero orbitShift_add a
  filter_upwards [hu] with u hu
  intro r ε hε
  obtain ⟨K,hK⟩ := hu r ε hε
  refine ⟨K,?_⟩
  intro N N' hN hN' t ht t' ht'
  let w := P.sigma u r N t
  let w' := P.sigma u r N' t'
  let H := fun y:OrbitConfig G (Fin k)=>‖convolutionAverage (orbitShift (I:=Fin k)) orbitOrigin a w y-
      convolutionAverage (orbitShift (I:=Fin k)) orbitOrigin a w' y‖^2
  have hH : Measurable H := ((convolutionAverage_measurable (orbitShift (I:=Fin k)) orbitOrigin ν hν
      (fun i=>(orbitOrigin_continuous i).measurable) a w).sub
      (convolutionAverage_measurable (orbitShift (I:=Fin k)) orbitOrigin ν hν
      (fun i=>(orbitOrigin_continuous i).measurable) a w')).norm.pow_const 2
  have hm := integral_map_of_stronglyMeasurable (μ:=μ) hE hH.stronglyMeasurable
  change (∫ y,H y ∂ν)=(∫ x,H (E x) ∂μ) at hm
  have he : ∀ x, H (E x)=‖convolutionAverage T f a w x-convolutionAverage T f a w' x‖^2 := by
    intro x
    unfold H E
    simp_rw [orbitOrigin_average]
  rw [show (∫ x,‖convolutionAverage T f a (P.sigma u r N t) x -
      convolutionAverage T f a (P.sigma u r N' t') x‖^2 ∂μ) =
      ∫ x,H (E x) ∂μ from integral_congr_ae (ae_of_all μ (fun x=>(he x).symm)),←hm]
  exact hK N N' hN hN' t ht t' ht'

end PTZ.R564R566
