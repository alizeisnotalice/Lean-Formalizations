module
public import R564R566.ProbabilityFaces
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators BoundedContinuousFunction
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

variable {X:Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]

instance probabilityMeasureMeasurableSpace : MeasurableSpace (ProbabilityMeasure X) := borel _
instance probabilityMeasureBorelSpace : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩

def rectAverage (T : ℤ×ℤ  →  X  →  X) (f:X → ℝ) (N:ℕ) (x:X) : ℝ :=
    (((N+1:ℕ):ℝ)⁻¹)^2 * ∑ i∈range (N+1),∑ j∈range (N+1),f (T (i,j) x)

theorem rectAverage_continuous (T : ℤ×ℤ  →  X  →  X) (hT:∀ h,Continuous (T h))
    (f:X →ᵇℝ) (N:ℕ) : Continuous (rectAverage T f N) := by
  unfold rectAverage
  exact continuous_const.mul (continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>f.continuous.comp (hT _))

def rectAverageBCF (T : ℤ×ℤ  →  X  →  X) (hT:∀ h,Continuous (T h)) (f:X →ᵇℝ) (N:ℕ) : X →ᵇℝ :=
  ContinuousMap.equivBoundedOfCompact X ℝ ⟨rectAverage T f N,rectAverage_continuous T hT f N⟩

theorem rectAverageBCF_apply (T : ℤ×ℤ  →  X  →  X) (hT:∀ h,Continuous (T h)) (f:X →ᵇℝ) (N:ℕ) (x:X) :
    rectAverageBCF T hT f N x=rectAverage T f N x := rfl

def rectangleMeasure (T : ℤ×ℤ  →  X  →  X) (N:ℕ) (x:X) : Measure X :=
  (((N+1:ℕ):ℝ≥0∞)^2)⁻¹ •
     ∑ i∈range (N+1),∑ j∈range (N+1),Measure.dirac (T (i,j) x)

theorem rectangleMeasure_prob (T : ℤ×ℤ  →  X  →  X) (N:ℕ) (x:X) :
    IsProbabilityMeasure (rectangleMeasure T N x) := by
  constructor
  simp [rectangleMeasure]
  have he : ((N:ℝ≥0∞)+1)*N+((N:ℝ≥0∞)+1) = ((N:ℝ≥0∞)+1)^2 := by ring
  rw [he]
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

def rectangleProbability (T : ℤ×ℤ  →  X  →  X) (N:ℕ) (x:X) : ProbabilityMeasure X :=
  ⟨rectangleMeasure T N x,rectangleMeasure_prob T N x⟩

theorem rectangle_integral (T : ℤ×ℤ  →  X  →  X) (f:X →ᵇℝ) (N:ℕ) (x:X) :
    probe f (rectangleProbability T N x)=rectAverage T f N x := by
  change (∫ y,f y ∂rectangleMeasure T N x)=_
  unfold rectangleMeasure rectAverage
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_natCast,inv_pow]
  simp only [smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum_measure]
    · simp [integral_dirac]
    · intro j hj; exact f.integrable _
  · intro i hi; exact f.integrable _

theorem rectangleProbability_continuous (T : ℤ×ℤ  →  X  →  X) (hT:∀ h,Continuous (T h)) (N:ℕ) :
    Continuous (rectangleProbability T N) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  change Continuous (fun x=>probe f (rectangleProbability T N x))
  simp_rw [rectangle_integral]
  exact rectAverage_continuous T hT f N

def probeBCF (f:X →ᵇℝ) : ProbabilityMeasure X →ᵇℝ :=
  ContinuousMap.equivBoundedOfCompact (ProbabilityMeasure X) ℝ ⟨probe f,probe_continuous f⟩

theorem probeBCF_apply (f:X →ᵇℝ) (ν:ProbabilityMeasure X) : probeBCF f ν=probe f ν := rfl

def rectangleLaw (T : ℤ×ℤ  →  X  →  X) (hT:∀ h,Continuous (T h)) (ν:ProbabilityMeasure X)
    (N:ℕ) : ProbabilityMeasure (ProbabilityMeasure X) :=
  ν.map (rectangleProbability T N)

theorem rectangleLaw_integral (T : ℤ×ℤ  →  X  →  X) (hT:∀ h,Continuous (T h))
    (ν:ProbabilityMeasure X) (N:ℕ) (f:ProbabilityMeasure X →ᵇℝ) :
    probe f (rectangleLaw T hT ν N)=∫ x,f (rectangleProbability T N x) ∂(ν:Measure X) := by
  change (∫ y,f y ∂(ν.map (rectangleProbability T N):Measure _))=_
  rw [ProbabilityMeasure.toMeasure_map]
  · exact integral_map (rectangleProbability_continuous T hT N).measurable.aemeasurable f.continuous.aestronglyMeasurable

theorem rectAverage_integral_preserved (T : ℤ×ℤ  →  X  →  X) (hT:∀ h,Continuous (T h))
    (ν:ProbabilityMeasure X) (hInv:∀ h,MeasurePreserving (T h) (ν:Measure X) ν)
    (f:X →ᵇℝ) (N:ℕ) :
    (∫ x,rectAverage T f N x ∂(ν:Measure X))=probe f ν := by
  unfold rectAverage probe
  rw [integral_const_mul]
  have he : ∀ i j:ℕ,(∫ x,f (T (i,j) x) ∂(ν:Measure X))=∫ x,f x ∂(ν:Measure X) := by
    intro i j
    have hh := integral_map_of_stronglyMeasurable (μ:=(ν:Measure X)) (hInv (i,j)).measurable f.continuous.stronglyMeasurable
    rw [(hInv _).map_eq] at hh
    exact hh.symm
  have hi : ∀ i j:ℕ,Integrable (fun x=>f (T (i,j) x)) (ν:Measure X) :=
    fun i j=>(hInv (i,j)).integrable_comp_of_integrable (f.integrable _)
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hi i j))]
  have hinner : ∀ i:ℕ,(∫ x,∑ j∈range (N+1),f (T (i,j) x) ∂(ν:Measure X)) =
     ∑ j∈range (N+1),∫ x,f x ∂(ν:Measure X) := by
    intro i
    rw [integral_finsetSum _ (fun j _=>hi i j)]
    simp_rw [he]
  simp_rw [hinner,sum_const,card_range,nsmul_eq_mul]
  field_simp

/-- The limit law of the true empirical probabilities has original barycenter,
tested against every continuous probe. -/
theorem empirical_barycenter (T : ℤ×ℤ  →  X  →  X) (hT:∀ h,Continuous (T h))
    (ν:ProbabilityMeasure X) (hInv:∀ h,MeasurePreserving (T h) (ν:Measure X) ν) :
    ∃ Λ:ProbabilityMeasure (ProbabilityMeasure X),∃ ψ:ℕ → ℕ,StrictMono ψ ∧
      Tendsto (fun n=>rectangleLaw T hT ν (ψ n)) atTop (𝓝 Λ) ∧
      ∀ f:X →ᵇℝ,probe (probeBCF f) Λ=probe f ν := by
  obtain ⟨Λ,ψ,hψ,hlim⟩:=CompactSpace.tendsto_subseq (rectangleLaw T hT ν)
  refine ⟨Λ,ψ,hψ,hlim,?_⟩
  intro f
  have H:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim (probeBCF f)
  change Tendsto (fun n=>probe (probeBCF f) (rectangleLaw T hT ν (ψ n))) atTop (𝓝 (probe (probeBCF f) Λ)) at H
  simp_rw [rectangleLaw_integral T hT ν,probeBCF_apply,rectangle_integral,rectAverage_integral_preserved T hT ν hInv] at H
  exact tendsto_nhds_unique H tendsto_const_nhds

end PTZ.R564R566
