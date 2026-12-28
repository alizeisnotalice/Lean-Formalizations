module
public import R564R566.ParameterMeasurable
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

instance parameterMeasure_isProbabilityMeasure : IsProbabilityMeasure parameterMeasure := by
  constructor
  simp [parameterMeasure,Measure.restrict_apply_univ,Real.volume_Ioo]

/-- The pairwise-uniform Cauchy condition is measurable, with no measurability
requirement on an arbitrarily chosen limit or exceptional-set selector. -/
theorem uniformTailCauchy_measurable {P E:Type*} [MeasurableSpace P]
    [NormedAddCommGroup E]
    [NormedSpace ℂ E] (C:ℕ → Finset ℤ) (A:P → ℕ → ℤ → E)
    (hm:∀ N t,StronglyMeasurable (fun u=>A u N t)) :
    MeasurableSet {u:P | UniformTailCauchy C (A u)} := by
  let S := fun (n K N N':ℕ) (t t':ℤ)=>
    if K ≤ N ∧ K ≤ N' ∧ t∈C N ∧ t'∈C N' then
      {u:P | ‖A u N t-A u N' t'‖ < 1/((n:ℝ)+1)} else univ
  have he : {u:P | UniformTailCauchy C (A u)} =
      ⋂ n:ℕ,⋃ K:ℕ,⋂ N:ℕ,⋂ N':ℕ,⋂ t:ℤ,⋂ t':ℤ,S n K N N' t t' := by
    ext u
    simp only [mem_setOf_eq,mem_iInter,mem_iUnion]
    constructor
    · intro hu n
      obtain ⟨K,hK⟩ := hu (1/((n:ℝ)+1)) (by positivity)
      refine ⟨K,?_⟩
      intro N N' t t'
      unfold S
      split_ifs with h
      · exact hK N N' h.1 h.2.1 t h.2.2.1 t' h.2.2.2
      · exact mem_univ _
    · intro hu ε hε
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨K,hK⟩:=hu n
      refine ⟨K,?_⟩
      intro N N' hN hN' t ht t' ht'
      have h := hK N N' t t'
      have hp : K ≤ N ∧ K ≤ N' ∧ t∈C N ∧ t'∈C N' := ⟨hN,hN',ht,ht'⟩
      simpa [S,hp] using (show ‖A u N t-A u N' t'‖ < ε from by
        have h' : ‖A u N t-A u N' t'‖ < 1/((n:ℝ)+1) := by simpa [S,hp] using h
        exact h'.trans hn)
  rw [he]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro K
  apply MeasurableSet.iInter
  intro N
  apply MeasurableSet.iInter
  intro N'
  apply MeasurableSet.iInter
  intro t
  apply MeasurableSet.iInter
  intro t'
  unfold S
  split_ifs
  · exact measurableSet_lt ((hm N t).sub (hm N' t')).norm.measurable measurable_const
  · exact MeasurableSet.univ

variable {Ω:Type*} [MeasurableSpace Ω] {G:Type} [AddCommGroup G] [Countable G] {k:ℕ}
variable (μ:Measure Ω) [IsProbabilityMeasure μ] (T : G → Ω → Ω) (f:Fin k → Ω → ComplexDisk)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))

/-- Full auxiliary-path version of the theorem. It needs absorption for each
fixed path, not a bound uniform over paths. Jointly measurable law coefficients
give the actual product probability mixture and hence iterated integral. -/
theorem parameterized_convolution_path_actual {Path:Type*} [MeasurableSpace Path]
    (Q:Measure Path) [IsProbabilityMeasure Q] (P:Path → IntegerParameterLaw)
    (C:ℕ → Finset ℤ) (hC:∀ p,(P p).terminals=C)
    (hρ:∀ i n,Measurable (fun z:Path×ℝ=>((P z.1).rho z.2 i).coeff n))
    (hγ:∀ i n,Measurable (fun z:Path×ℝ=>((P z.1).gamma z.2 i).coeff n))
    (a:Fin k → G) (hadd:∀ h k x,T (h+k) x=T h (T k x)) (r:ℕ) :
    UniformTailCauchy C (fun N t=>∫ p,∫ u,convolutionAverageLp μ T f hT hf a ((P p).sigma u r N t)
      ∂parameterMeasure ∂Q) := by
  let A := fun (z:Path×ℝ) N t=>convolutionAverageLp μ T f hT hf a ((P z.1).sigma z.2 r N t)
  have hm : ∀ N t,StronglyMeasurable (fun z=>A z N t) := fun N t=>
    convolutionAverageLp_stronglyMeasurable μ T f hT hf a _ (fun n=>
      finiteSigma_coefficient_measurable (fun z:Path×ℝ=>(P z.1).rho z.2) (fun z=>(P z.1).gamma z.2)
        hρ hγ r N t n)
  have hb : ∀ N t,∀ z,‖A z N t‖ ≤ 1 := fun N t z=>
    convolutionAverageLp_norm μ T f hT hf a _ ((P z.1).sigma_prob z.2 r N t)
  have hmeas := uniformTailCauchy_measurable C A hm
  have hae : ∀ᵐ z ∂Q.prod parameterMeasure,UniformTailCauchy C (A z) := by
    apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
    apply ae_of_all
    intro p
    filter_upwards [parameterized_convolution_L2_actual μ T f hT hf (P p) a hadd] with u hu
    rw [←hC p]
    exact hu r
  have h := uniformTailCauchy_integral (Q.prod parameterMeasure) C A
    (fun N t=>(hm N t).aestronglyMeasurable) 1 (fun N t=>ae_of_all _ (hb N t)) hae
  have hi : ∀ N t,Integrable (fun z=>A z N t) (Q.prod parameterMeasure) := fun N t=>
    (integrable_const (1:ℝ)).mono' (hm N t).aestronglyMeasurable (ae_of_all _ (hb N t))
  have hF : ∀ N t,(∫ z,A z N t ∂Q.prod parameterMeasure)=∫ p,∫ u,A (p,u) N t ∂parameterMeasure ∂Q :=
    fun N t=>integral_prod _ (hi N t)
  change UniformTailCauchy C (fun N t=>∫ z,A z N t ∂Q.prod parameterMeasure) at h
  simp_rw [hF] at h
  exact h

end PTZ.R564R566
