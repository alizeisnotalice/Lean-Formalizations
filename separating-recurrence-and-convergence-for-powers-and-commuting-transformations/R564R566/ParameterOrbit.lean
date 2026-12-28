module
public import R564R566.ParameterLaw
public import R564R566.SymbolicLimit
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators BoundedContinuousFunction
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

abbrev ComplexDisk := Metric.closedBall (0:ℂ) 1
instance : CompactSpace ComplexDisk :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) 1)

abbrev OrbitConfig (G I : Type*) := G → I → ComplexDisk

def orbitShift {G I : Type*} [AddCommGroup G] (h : G) (y : OrbitConfig G I) : OrbitConfig G I :=
  fun g i => y (g+h) i

theorem orbitShift_continuous {G I : Type*} [AddCommGroup G] (h:G) :
    Continuous (orbitShift (I:=I) h) := by
  apply continuous_pi
  intro g
  exact continuous_apply (g+h)

theorem orbitShift_add {G I : Type*} [AddCommGroup G] (h k:G) (x:OrbitConfig G I) :
    orbitShift (h+k) x = orbitShift h (orbitShift k x) := by
  funext g i
  simp [orbitShift,add_assoc]

theorem orbitShift_zero {G I : Type*} [AddCommGroup G] (x:OrbitConfig G I) :
    orbitShift 0 x = x := by funext g i; simp [orbitShift]

section Orbit
variable {Ω G I : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Countable G] [Countable I]
variable (T : G → Ω → Ω) (F : I → Ω → ComplexDisk)

def orbitEncode (x:Ω) : OrbitConfig G I :=
  fun g i => F i (T g x)

theorem orbitEncode_measurable (hT : ∀ g,Measurable (T g)) (hF : ∀ i,Measurable (F i)) :
    Measurable (orbitEncode T F) := by
  apply measurable_pi_lambda
  intro g
  apply measurable_pi_lambda
  intro i
  exact (hF i).comp (hT g)

theorem orbitEncode_equiv (hadd : ∀ (h k:G) (x:Ω),T (h+k) x=T h (T k x)) (g:G) (x:Ω) :
    orbitEncode T F (T g x) = orbitShift g (orbitEncode T F x) := by
  funext h i
  simp [orbitEncode,orbitShift,hadd]

/-- Actual pushforward of the full invariant probability space, by coding every
orbit coordinate. No finite model or ergodicity assumption. -/
theorem orbitEncode_invariant (μ:Measure Ω) (hT : ∀ g,MeasurePreserving (T g) μ μ)
    (hadd : ∀ (h k:G) (x:Ω),T (h+k) x=T h (T k x))
    (hF : ∀ i,Measurable (F i)) (g:G) :
    MeasurePreserving (orbitShift (I:=I) g) (μ.map (orbitEncode T F)) (μ.map (orbitEncode T F)) := by
  have henc := orbitEncode_measurable T F (fun g=>(hT g).measurable) hF
  refine ⟨(orbitShift_continuous g).measurable,?_⟩
  rw [Measure.map_map (orbitShift_continuous g).measurable henc]
  have he : orbitShift (I:=I) g ∘ orbitEncode T F = orbitEncode T F ∘ T g :=
    funext fun x => (orbitEncode_equiv T F hadd g x).symm
  rw [he,←Measure.map_map henc (hT g).measurable,(hT g).map_eq]

end Orbit
section FiniteMixture
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
variable (w : IntWeights) (P : ℤ→ProbabilityMeasure X)

def finiteLawMeasure : Measure X :=
  ∑ s∈w.coeff.support, ENNReal.ofReal (w.coeff s) • (P s : Measure X)

theorem finiteLawMeasure_apply (A : Set X) (hA : MeasurableSet A) :
    finiteLawMeasure w P A = ∑ s∈w.coeff.support, ENNReal.ofReal (w.coeff s) * (P s : Measure X) A := by
  simp [finiteLawMeasure,Measure.finsetSum_apply,hA,Measure.smul_apply,smul_eq_mul]

theorem finiteLawMeasure_prob (hw:IsFiniteProb w) :
    IsProbabilityMeasure (finiteLawMeasure w P) := by
  constructor
  rw [finiteLawMeasure_apply _ _ _ MeasurableSet.univ]
  simp only [measure_univ,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun s _ => hw.1 s)]
  change ENNReal.ofReal (lawMass w)=1
  rw [hw.2,ENNReal.ofReal_one]

def finiteLawProbability (hw:IsFiniteProb w) : ProbabilityMeasure X :=
  ⟨finiteLawMeasure w P,finiteLawMeasure_prob w P hw⟩

theorem finiteLawMeasure_invariant (σ : X→X)
    (hσ : ∀ s,MeasurePreserving σ (P s : Measure X) (P s)) :
    MeasurePreserving σ (finiteLawMeasure w P) (finiteLawMeasure w P) := by
  refine ⟨(hσ 0).measurable,?_⟩
  ext A hA
  rw [Measure.map_apply (hσ 0).measurable hA,finiteLawMeasure_apply _ _ _ ((hσ 0).measurable hA),finiteLawMeasure_apply _ _ _ hA]
  apply Finset.sum_congr rfl
  intro s hs
  rw [←Measure.map_apply (hσ s).measurable hA,(hσ s).map_eq]

theorem finiteLawMeasure_probe (hw:IsFiniteProb w) (g:X→ᵇℝ) :
    (∫ x,g x ∂finiteLawMeasure w P) = intAverage w (fun s=>∫ x,g x ∂(P s:Measure X)) := by
  unfold finiteLawMeasure intAverage Finsupp.sum
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro s hs
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hw.1 s)]
  · intro s hs
    exact (g.integrable (P s : Measure X)).smul_measure (by simp)

end FiniteMixture

/-- One genuine fixed invariant compact limit of the sampled orbit probabilities.
It is chosen before any lower-parameter test is used. -/
theorem finiteOrbitLaw_fixed_subseq {X I:Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
    (σ:I→X→X) (hσ:∀ i,Continuous (σ i)) (w:ℕ→IntWeights) (hw:∀ n,IsFiniteProb (w n))
    (P:ℕ→ℤ→ProbabilityMeasure X)
    (hInv:∀ n s i,MeasurePreserving (σ i) (P n s:Measure X) (P n s)) :
    ∃ ν:ProbabilityMeasure X,∃ φ:ℕ→ℕ,StrictMono φ ∧
      Tendsto (fun n=>finiteLawProbability (w (φ n)) (P (φ n)) (hw (φ n))) atTop (𝓝 ν) ∧
      (∀ i,MeasurePreserving (σ i) (ν:Measure X) ν) ∧
      ∀ g:X→ᵇℝ,Tendsto (fun n=>intAverage (w (φ n))
         (fun s=>∫ x,g x ∂(P (φ n) s:Measure X))) atTop (𝓝 (∫ x,g x ∂(ν:Measure X))) := by
  let Q : ℕ→ProbabilityMeasure X := fun n=>finiteLawProbability (w n) (P n) (hw n)
  have hinv : ∀ n i,(Q n).map (σ i)=Q n := by
    intro n i
    apply Subtype.ext
    exact (finiteLawMeasure_invariant (w n) (P n) (σ i) (fun s=>hInv n s i)).map_eq
  obtain ⟨ν,φ,hφ,hlim,hν⟩ := probability_invariant_subseq σ hσ Q hinv
  refine ⟨ν,φ,hφ,hlim,hν,?_⟩
  intro g
  have H := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g
  change Tendsto (fun n=>∫ x,g x ∂finiteLawMeasure (w (φ n)) (P (φ n))) atTop _ at H
  simp_rw [finiteLawMeasure_probe _ _ (hw _) g] at H
  exact H

end PTZ.R564R566
