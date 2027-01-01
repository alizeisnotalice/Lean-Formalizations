module
public import R604.ActualFrequencyProjection
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section
namespace R604
open MeasureTheory Set Filter FourierTransform Metric
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

def actualFrequencyMultiplicity {α:Type*} {n:ℕ} (I:Finset α) (Γ:α→Set (Ambient n)) (ξ:Ambient n):ℕ:=by
  classical
  exact (I.filter (fun i=>ξ∈Γ i)).card

theorem frequencyMultiplicity_sum {α:Type*} {n:ℕ} (I:Finset α) (Γ:α→Set (Ambient n))
    (a:ℝ≥0∞) (ξ:Ambient n):
    ∑i∈I,(Γ i).indicator (fun _=>a) ξ=(actualFrequencyMultiplicity I Γ ξ:ℝ≥0∞)*a:=by
  classical
  unfold actualFrequencyMultiplicity
  simp only [Set.indicator_apply]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

/-- The real square-energy identity for the exact individual Fourier
projectors, with multiplicity rather than a false pairwise disjointness
assumption. -/
theorem actual_projection_multiplicity_identity {α:Type*} (n:ℕ) (I:Finset α)
    (Γ:α→Set (Ambient n)) (hΓ:∀i,MeasurableSet (Γ i)) (f:AmbientL2 n):
    ∑i∈I,ENNReal.ofReal ‖actualFrequencyProjection n (Γ i) (hΓ i) f‖^2=
      ∫⁻ξ,(actualFrequencyMultiplicity I Γ ξ:ℝ≥0∞)*ENNReal.ofReal (‖(𝓕 f:AmbientL2 n) ξ‖^2) ∂volume:=by
  simp_rw [projection_square_integral,←lintegral_indicator (hΓ _)]
  have hW:AEMeasurable (fun ξ=>ENNReal.ofReal (‖(𝓕 f:AmbientL2 n) ξ‖^2)) volume:=
    ((Lp.memLp (𝓕 f:AmbientL2 n)).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [←lintegral_finsetSum' I (fun i _=>hW.indicator (hΓ i))]
  apply lintegral_congr
  intro ξ
  have H:∀i,(Γ i).indicator (fun ζ=>ENNReal.ofReal (‖(𝓕 f:AmbientL2 n) ζ‖^2)) ξ=
      (Γ i).indicator (fun _=>ENNReal.ofReal (‖(𝓕 f:AmbientL2 n) ξ‖^2)) ξ:=by
    intro i; by_cases h:ξ∈Γ i <;> simp [h]
  simp_rw [H]
  exact frequencyMultiplicity_sum I Γ _ ξ

theorem actual_projection_square_overlap {α:Type*} (n:ℕ) (I:Finset α)
    (Γ:α→Set (Ambient n)) (hΓ:∀i,MeasurableSet (Γ i)) {B:ℝ} (hB:0≤B)
    (hOverlap:∀ᵐξ:Ambient n ∂volume,(actualFrequencyMultiplicity I Γ ξ:ℝ)≤B)
    (f:AmbientL2 n):
    ∑i∈I,‖actualFrequencyProjection n (Γ i) (hΓ i) f‖^2≤B*‖f‖^2:=by
  have H:=actual_projection_multiplicity_identity n I Γ hΓ f
  have hW:AEMeasurable (fun ξ=>ENNReal.ofReal (‖(𝓕 f:AmbientL2 n) ξ‖^2)) volume:=
    ((Lp.memLp (𝓕 f:AmbientL2 n)).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have H' : (∑i∈I,ENNReal.ofReal ‖actualFrequencyProjection n (Γ i) (hΓ i) f‖^2)≤
      ENNReal.ofReal B*ENNReal.ofReal ‖f‖^2 :=by
    rw [H,←Lp.norm_fourier_eq f,ambientL2_square,←lintegral_const_mul'' _ hW]
    apply lintegral_mono_ae
    filter_upwards [hOverlap] with ξ hξ
    exact mul_le_mul' (by simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hξ) le_rfl
  have hSum:ENNReal.ofReal (∑i∈I,‖actualFrequencyProjection n (Γ i) (hΓ i) f‖^2)=
      ∑i∈I,ENNReal.ofReal ‖actualFrequencyProjection n (Γ i) (hΓ i) f‖^2:=by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  rw [←hSum,←ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_mul hB] at H'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H'

/-- If a positive-measure bounded frequency patch lies in a subfamily,
one genuine Fourier-supported L² input attains the subfamily
multiplicity. -/
theorem actual_projection_common_patch {α:Type*} (n:ℕ) (I J:Finset α) (hJI:J⊆I)
    (Γ:α→Set (Ambient n)) (hΓ:∀i,MeasurableSet (Γ i)) {U:Set (Ambient n)}
    (hU:MeasurableSet U) (hU0:0<volume U) (hUf:volume U≠⊤)
    (hSub:∀i∈J,U⊆Γ i):
    ∃ f:AmbientL2 n,0<‖f‖ ∧
      (J.card:ℝ)*‖f‖^2≤∑i∈I,‖actualFrequencyProjection n (Γ i) (hΓ i) f‖^2:=by
  let F:AmbientL2 n:=indicatorConstLp 2 hU.nullMeasurableSet hUf (1:ℂ)
  let f:AmbientL2 n:=𝓕⁻ F
  have hF:𝓕 f=F:=fourier_fourierInv_eq F
  have hf0:0<‖f‖:=by
    rw [←Lp.norm_fourier_eq f,hF]
    unfold F
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp only [norm_one,one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hU0.ne' hUf) _
  have H(i:α)(hi:i∈J):actualFrequencyProjection n (Γ i) (hΓ i) f=f:=by
    apply (Lp.fourierTransformₗᵢ (Ambient n) ℂ).injective
    change 𝓕 (actualFrequencyProjection n (Γ i) (hΓ i) f)=𝓕 f
    rw [actualFrequencyProjection_fourier,hF]
    apply Lp.ext
    filter_upwards [frequencyRestriction_ae n (Γ i) (hΓ i) F,indicatorConstLp_coeFn (p:=2) (hs:=hU.nullMeasurableSet) (hμs:=hUf) (c:=(1:ℂ))] with ξ hP hW
    rw [hP]
    by_cases hξ:ξ∈Γ i
    · rw [indicator_of_mem hξ]
    · rw [indicator_of_notMem hξ]
      have hξ':ξ∉U:=fun h=>hξ (hSub i hi h)
      change F ξ=U.indicator (fun _=>(1:ℂ)) ξ at hW
      rw [hW,indicator_of_notMem hξ']
  refine ⟨f,hf0,?_⟩
  calc _=∑i∈J,‖f‖^2:=by rw [Finset.sum_const,nsmul_eq_mul]
       _=∑i∈J,‖actualFrequencyProjection n (Γ i) (hΓ i) f‖^2:=
         Finset.sum_congr rfl (fun i hi=>by rw [H i hi])
       _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hJI (fun _ _ _=>sq_nonneg _)

end
end R604
