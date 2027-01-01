module
public import R604.ActualSamplingMarkerDistance

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal FourierTransform
noncomputable section

def actualSampleRadius {n s r:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c)
    (t:ℝ) (R:Fin r→Ambient n):ℝ:=
  sInf (insert (markerDistance a c t) (Set.range (fun i=>actualNearestMarkerDistance D t (R i))))

theorem actualSampleRadius_bounds {n s r:ℕ} {a c t:ℝ} (D:Fin s→FiberChainData n a c)
    (ht:t∈Ioo a c) (R:Fin r→Ambient n):
    0≤actualSampleRadius D t R∧actualSampleRadius D t R≤markerDistance a c t∧
      ∀i:Fin r,actualSampleRadius D t R≤actualNearestMarkerDistance D t (R i):=by
  let S:=insert (markerDistance a c t) (Set.range (fun i=>actualNearestMarkerDistance D t (R i)))
  have hLow:∀x∈S,0≤x:=by
    intro x hx
    rcases hx with h|⟨i,rfl⟩
    · exact h ▸ (markerDistance_pos ht).le
    · exact (actualNearestMarkerDistance_le_boundary D ht (R i)).1
  have hBd:BddBelow S:=⟨0,hLow⟩
  have hNE:S.Nonempty:=⟨markerDistance a c t,mem_insert_self _ _⟩
  refine ⟨le_csInf hNE hLow,csInf_le hBd (mem_insert_self _ _),fun i=>csInf_le hBd ?_⟩
  exact mem_insert_of_mem _ (mem_range_self i)

theorem actualSampleBad_subset_fresh {n s r:ℕ} {a c t:ℝ} (D:Fin s→FiberChainData n a c)
    (ht:t∈Ioo a c) (R:Fin r→Ambient n):
    actualFiberMarkBad D t (actualSampleRadius D t R)⊆sampleFreshStrict (actualNearestMarkerDistance D t) R:=by
  intro ξ hξ
  have H:=actualSampleRadius_bounds D ht R
  have h:= (actualNearestMarkerDistance_lt_boundary_mark D ht H.2.1 ξ).mpr hξ
  exact fun i=>h.trans_le (H.2.2 i)

/-- Literal nearest-mark sampling loss (7.1) for the original
physical frequency marks and both permanent sentinels. -/
theorem actual_sample_marker_probability {n s r:ℕ} {a c t:ℝ} (D:Fin s→FiberChainData n a c)
    (hac:a<c) (ht:t∈Ioo a c) (μ:Measure (Ambient n)) [IsProbabilityMeasure μ]:
    (∫⁻R:Fin r→Ambient n,μ (actualFiberMarkBad D t (actualSampleRadius D t R))∂Measure.pi (fun _=>μ))≤
      ((r+1:ℕ):ℝ≥0∞)⁻¹:=by
  apply (lintegral_mono (fun R=>measure_mono (actualSampleBad_subset_fresh D ht R))).trans
  exact actual_sample_fresh_expectation μ (actualNearestMarkerDistance_measurable D hac t)

/-- The actual input spectral probability, normalized by Plancherel. -/
def actualSpectralProbability {n:ℕ} (f:AmbientL2 n):Measure (Ambient n):=
  (ENNReal.ofReal ‖f‖^2)⁻¹ • volume.withDensity (fun ξ=>ENNReal.ofReal (‖(𝓕 f:AmbientL2 n) ξ‖^2))

theorem actualSpectralProbability_apply {n:ℕ} (f:AmbientL2 n) (S:Set (Ambient n)) (hS:MeasurableSet S):
    actualSpectralProbability f S=(ENNReal.ofReal ‖f‖^2)⁻¹*ENNReal.ofReal ‖actualFrequencyProjection n S hS f‖^2:=by
  unfold actualSpectralProbability
  rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ hS,projection_square_integral]

theorem actualSpectralProbability_isProbability {n:ℕ} (f:AmbientL2 n) (hf:f≠0):
    IsProbabilityMeasure (actualSpectralProbability f):=by
  constructor
  rw [actualSpectralProbability_apply f univ MeasurableSet.univ,actualProjection_univ]
  exact ENNReal.inv_mul_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hf)).ne') (by finiteness)

theorem actualSpectralProbability_projection_energy {n:ℕ} (f:AmbientL2 n) (hf:f≠0)
    (S:Set (Ambient n)) (hS:MeasurableSet S):
    ENNReal.ofReal ‖actualFrequencyProjection n S hS f‖^2=
      actualSpectralProbability f S*ENNReal.ofReal ‖f‖^2:=by
  rw [actualSpectralProbability_apply f S hS,mul_comm,←mul_assoc,ENNReal.mul_inv_cancel
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hf)).ne') (by finiteness),one_mul]

theorem actual_sample_spectral_projection {n s r:ℕ} {a c t:ℝ} (D:Fin s→FiberChainData n a c)
    (hac:a<c) (ht:t∈Ioo a c) (f:AmbientL2 n) (hf:f≠0):
    (∫⁻R:Fin r→Ambient n,ENNReal.ofReal ‖actualFrequencyProjection n
      (actualFiberMarkBad D t (actualSampleRadius D t R))
      (actualFiberMarkBad_measurable D hac _ _) f‖^2∂Measure.pi (fun _=>actualSpectralProbability f))≤
       ((r+1:ℕ):ℝ≥0∞)⁻¹*ENNReal.ofReal ‖f‖^2:=by
  let μ:=actualSpectralProbability f
  letI:IsProbabilityMeasure μ:=actualSpectralProbability_isProbability f hf
  have H:∀R:Fin r→Ambient n,ENNReal.ofReal ‖actualFrequencyProjection n
    (actualFiberMarkBad D t (actualSampleRadius D t R)) (actualFiberMarkBad_measurable D hac _ _) f‖^2=
      μ (actualFiberMarkBad D t (actualSampleRadius D t R))*ENNReal.ofReal ‖f‖^2:=
    fun R=>actualSpectralProbability_projection_energy f hf _ _
  simp_rw [H]
  rw [lintegral_mul_const' _ _ (by finiteness)]
  exact mul_le_mul' (actual_sample_marker_probability D hac ht μ) le_rfl

end
end R604
