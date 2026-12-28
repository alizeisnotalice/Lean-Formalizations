module
public import R564R566.DivergentErgodic
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators BoundedContinuousFunction
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566
variable {X:Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]

def avgProbe (f:ℕ → X →ᵇ ℝ) (η:ProbabilityMeasure X) (N:ℕ) : ℝ :=
  (∑ i∈range N,probe (f i) η) / (N:ℝ)

theorem avgProbe_continuous (f:ℕ → X →ᵇ ℝ) (N:ℕ) :
    Continuous (fun η:ProbabilityMeasure X=>avgProbe f η N) :=
  (continuous_finsetSum _ (fun i _=>probe_continuous (f i))).div_const _

theorem avgProbe_bounds (f:ℕ → X →ᵇ ℝ) (hf:∀ i x,0≤f i x ∧ f i x≤1)
    (η:ProbabilityMeasure X) (N:ℕ) : 0≤avgProbe f η N ∧ avgProbe f η N≤1 := by
  have h0 : ∀ i,0≤probe (f i) η := fun i=>integral_nonneg (fun x=>(hf i x).1)
  have h1 : ∀ i,probe (f i) η≤1 := by
    intro i
    have h:=integral_mono ((f i).integrable (η:Measure X)) (integrable_const (1:ℝ)) (fun x=>(hf i x).2)
    simpa [probe] using h
  constructor
  · exact div_nonneg (sum_nonneg fun i _=>h0 i) (Nat.cast_nonneg _)
  · by_cases hn:N=0
    · simp [avgProbe,hn]
    · apply (div_le_iff₀ (by positivity : (0:ℝ)<N)).mpr
      simpa using sum_le_sum (s:=range N) (fun i _=>h1 i)

theorem avgProbe_barycenter (f:ℕ → X →ᵇ ℝ) (ν:ProbabilityMeasure X)
    (Λ:ProbabilityMeasure (ProbabilityMeasure X))
    (hBary:∀ g:X →ᵇ ℝ,probe (probeBCF g) Λ=probe g ν) (N:ℕ) :
    (∫ η:ProbabilityMeasure X,avgProbe f η N ∂(Λ:Measure _))=avgProbe f ν N := by
  unfold avgProbe
  rw [integral_div,integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro i hi
    exact hBary _
  · intro i hi
    exact (probeBCF (f i)).integrable _

theorem avgProbe_integrable (f:ℕ → X →ᵇ ℝ) (Λ:ProbabilityMeasure (ProbabilityMeasure X)) (N:ℕ) :
    Integrable (fun η:ProbabilityMeasure X=>avgProbe f η N) (Λ:Measure _) :=
  (ContinuousMap.equivBoundedOfCompact (ProbabilityMeasure X) ℝ
    ⟨_,avgProbe_continuous f N⟩).integrable _

/-- Dominated convergence of a pair of arbitrary escaping subsequences contradicts non-Cauchyness of the barycenter. -/
theorem barycenter_convergence_of_ae (f:ℕ → X →ᵇ ℝ) (hf:∀ i x,0≤f i x ∧ f i x≤1)
    (ν:ProbabilityMeasure X) (Λ:ProbabilityMeasure (ProbabilityMeasure X))
    (hBary:∀ g:X →ᵇ ℝ,probe (probeBCF g) Λ=probe g ν)
    (hConv:∀ᵐ (η:ProbabilityMeasure X) ∂(Λ:Measure _),
       ∃ L:ℝ,Tendsto (avgProbe f η) atTop (𝓝 L)) :
    ∃ L:ℝ,Tendsto (avgProbe f ν) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  by_contra H
  rw [Metric.cauchySeq_iff] at H
  push_neg at H
  obtain ⟨ε,hε,hw⟩:=H
  choose m hm n hn hdiff using hw
  have hmT : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hnT : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  let F : ℕ → ProbabilityMeasure X → ℝ := fun i η=>avgProbe f η (m i)-avgProbe f η (n i)
  have hF : ∀ᵐ (η:ProbabilityMeasure X) ∂(Λ:Measure _),Tendsto (fun i=>F i η) atTop (𝓝 0) := by
    filter_upwards [hConv] with η hη
    obtain ⟨L,hL⟩:=hη
    simpa [F] using (hL.comp hmT).sub (hL.comp hnT)
  have hI := tendsto_integral_of_dominated_convergence (μ:=(Λ:Measure _)) (F:=F) (f:=fun _=>0)
    (fun _=>1) (fun i=>((avgProbe_continuous f _).sub (avgProbe_continuous f _)).aestronglyMeasurable)
    (integrable_const _) (fun i=>ae_of_all _ fun η=>by
      rw [Real.norm_eq_abs,abs_le]
      have h1:=avgProbe_bounds f hf η (m i)
      have h2:=avgProbe_bounds f hf η (n i)
      dsimp [F]; constructor <;> linarith) hF
  have hid : ∀ i,(∫ η,F i η ∂(Λ:Measure _))=avgProbe f ν (m i)-avgProbe f ν (n i) := by
    intro i
    unfold F
    rw [integral_sub (avgProbe_integrable f Λ _) (avgProbe_integrable f Λ _),avgProbe_barycenter f ν Λ hBary,avgProbe_barycenter f ν Λ hBary]
  simp_rw [hid,integral_zero] at hI
  have hsmall := (hI.norm.eventually (gt_mem_nhds (show ‖(0:ℝ)‖ < ε by simpa using hε))).exists
  obtain ⟨i,hi⟩ := hsmall
  rw [Real.norm_eq_abs] at hi
  have hdi:=hdiff i
  rw [Real.dist_eq] at hdi
  exact (not_lt_of_ge hdi) hi

theorem exists_ergodic_divergent_probe (T:ℤ×ℤ → X → X) (hT:∀ h,Continuous (T h))
    (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (ν:ProbabilityMeasure X) (hInv:∀ h,MeasurePreserving (T h) (ν:Measure X) ν)
    (f:ℕ → X →ᵇ ℝ) (hf:∀ i x,0≤f i x ∧ f i x≤1)
    (hDiv:¬∃ L:ℝ,Tendsto (avgProbe f ν) atTop (𝓝 L)) :
    ∃ η:ProbabilityMeasure X,(∀ h,MeasurePreserving (T h) (η:Measure X) η) ∧
      JointErgodicAction T η ∧ ¬∃ L:ℝ,Tendsto (avgProbe f η) atTop (𝓝 L) := by
  obtain ⟨Λ,hBary,hAE⟩:=actual_ergodic_decomposition T hT ν hInv hzero hadd
  by_contra h
  apply hDiv
  apply barycenter_convergence_of_ae f hf ν Λ hBary
  filter_upwards [hAE] with η hη
  by_contra hh
  exact h ⟨η,hη.1,hη.2,hh⟩

end PTZ.R564R566
