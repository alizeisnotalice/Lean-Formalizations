module
public import R564R566.DivergentVariance
public import R564R566.InvariantRestriction
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators BoundedContinuousFunction
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566
variable {X:Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
variable (T:ℤ×ℤ → X → X) (hT:∀ h,Continuous (T h))

def JointErgodicAction (η:ProbabilityMeasure X) : Prop :=
  ∀ E:Set X,MeasurableSet E → (∀ h, T h ⁻¹' E =ᵐ[(η:Measure X)] E) →
    (η:Measure X) E=0 ∨ (η:Measure X) E=1

theorem centeredSquare_ge_mean (η:ProbabilityMeasure X) (f:X →ᵇ ℝ) (c:ℝ) :
    (probe f η-c)^2≤probe (centeredSquare f c) η := by
  have h : 0≤probe (centeredSquare f (probe f η)) η := by
    apply integral_nonneg
    intro x
    rw [centeredSquare_apply]; positivity
  rw [centeredSquare_integral] at h ⊢
  linarith

theorem probRestrict_centeredSquare_le (η:ProbabilityMeasure X) (E:Set X)
    (hn:(η:Measure X) E≠0) (f:X →ᵇ ℝ) (c:ℝ) :
    probe (centeredSquare f c) (probRestrict η E hn)≤
      ((η:Measure X) E)⁻¹.toReal * probe (centeredSquare f c) η := by
  change (∫ x,centeredSquare f c x ∂(((η:Measure X) E)⁻¹ • (η:Measure X).restrict E)) ≤ _
  rw [integral_smul_measure,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  exact integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (fun x=>by rw [centeredSquare_apply]; positivity)) ((centeredSquare f c).integrable _)

theorem probe_restriction_eq_of_variance (η:ProbabilityMeasure X)
    (hInv:∀ h,MeasurePreserving (T h) (η:Measure X) η) (E:Set X) (hE:MeasurableSet E)
    (hIE:∀ h,T h ⁻¹' E =ᵐ[(η:Measure X)] E) (hn:(η:Measure X) E≠0)
    (f:X →ᵇ ℝ) (hsmall:∀ ε:ℝ,0<ε → ∃ N,varianceBCF T hT f N η<ε) :
    probe f (probRestrict η E hn)=probe f η := by
  let η' := probRestrict η E hn
  have hInv' : ∀ h,MeasurePreserving (T h) (η':Measure X) η' :=
    fun h=>probRestrict_map η E hn hE (T h) (hInv h) (hIE h)
  let K := ((η:Measure X) E)⁻¹.toReal
  have hK : 0<K := ENNReal.toReal_pos (by simp [hn,measure_ne_top]) (by simp [hn])
  have hbound : ∀ N,(probe f η'-probe f η)^2≤K*varianceBCF T hT f N η := by
    intro N
    have hmean : probe (rectAverageBCF T hT f N) η'=probe f η' :=
      rectAverage_integral_preserved T hT η' hInv' f N
    have h1:=centeredSquare_ge_mean η' (rectAverageBCF T hT f N) (probe f η)
    rw [hmean] at h1
    refine h1.trans ?_
    rw [variance_eq_centered T hT η hInv]
    exact probRestrict_centeredSquare_le η E hn _ _
  by_contra hne
  have hpos : 0<(probe f η'-probe f η)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  obtain ⟨N,hN⟩ := hsmall ((probe f η'-probe f η)^2/K) (div_pos hpos hK)
  have hm := mul_lt_mul_of_pos_left hN hK
  rw [mul_div_cancel₀ _ hK.ne'] at hm
  exact (not_lt_of_ge (hbound N)) hm

theorem empirical_limit_ergodic_ae (ν:ProbabilityMeasure X)
    (hInv:∀ h,MeasurePreserving (T h) (ν:Measure X) ν)
    (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (Λ:ProbabilityMeasure (ProbabilityMeasure X)) (ψ:ℕ → ℕ) (hψ:StrictMono ψ)
    (hlim:Tendsto (fun n=>rectangleLaw T hT ν (ψ n)) atTop (𝓝 Λ))
    (hBary:∀ f:X →ᵇ ℝ,probe (probeBCF f) Λ=probe f ν) :
    ∀ᵐ (η:ProbabilityMeasure X) ∂(Λ:Measure _),
      (∀ h,MeasurePreserving (T h) (η:Measure X) η) ∧ JointErgodicAction T η := by
  have hInvAE := empirical_limit_invariant_ae T hT hzero hadd ν Λ ψ hψ hlim
  obtain ⟨S,hSc,hsep⟩:=countable_probability_probes (X:=X)
  letI : Countable S := hSc.to_subtype
  have hs : ∀ᵐ (η:ProbabilityMeasure X) ∂(Λ:Measure _),
      ∀ f:S,∀ ε:ℝ,0<ε → ∃ N,varianceBCF T hT f.val N η<ε :=
    ae_all_iff.mpr (fun f=>variance_small_ae T hT Λ f.val hInvAE
      (empirical_variance_integral_tendsto T hT ν hInv hzero hadd Λ ψ hψ hlim hBary f.val))
  filter_upwards [hInvAE,hs] with η hη hsmall
  refine ⟨hη,?_⟩
  intro E hE hIE
  by_cases hn:(η:Measure X) E=0
  · exact Or.inl hn
  · right
    have he := hsep (probRestrict η E hn) η (fun f hf=>
      probe_restriction_eq_of_variance T hT η hη E hE hIE hn f (hsmall ⟨f,hf⟩))
    rw [←he]
    exact probRestrict_full η E hn hE

include hT in
/-- Barycentric probability law supported almost everywhere on actual jointly ergodic invariant laws. -/
theorem actual_ergodic_decomposition (ν:ProbabilityMeasure X)
    (hInv:∀ h,MeasurePreserving (T h) (ν:Measure X) ν)
    (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x)) :
    ∃ Λ:ProbabilityMeasure (ProbabilityMeasure X),
      (∀ f:X →ᵇ ℝ,probe (probeBCF f) Λ=probe f ν) ∧
      ∀ᵐ (η:ProbabilityMeasure X) ∂(Λ:Measure _),
        (∀ h,MeasurePreserving (T h) (η:Measure X) η) ∧ JointErgodicAction T η := by
  obtain ⟨Λ,ψ,hψ,hlim,hBary⟩:=empirical_barycenter T hT ν hInv
  exact ⟨Λ,hBary,empirical_limit_ergodic_ae T hT ν hInv hzero hadd Λ ψ hψ hlim hBary⟩

end PTZ.R564R566
