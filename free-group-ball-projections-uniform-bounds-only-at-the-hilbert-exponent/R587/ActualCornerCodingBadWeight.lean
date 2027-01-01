module
public import R587.ActualCornerCodingSelector
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal CStarAlgebra ComplexOrder
open Classical
set_option maxHeartbeats 1000000
variable {n k:ℕ}

/-- The bad-weight condition from the coding proposition is a bound on
the actual normalized squared Fourier masses, not on an abstract replacement. -/
theorem paperFourierPMF_measureReal (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(B:Set (PaperGroup n k)):
    (paperFourierPMF D (paperWaveProduct (n:=n) D δ α β 0) (paperWaveProduct_trace_sq D hδ hδ1 α β 0)).toMeasure.real B=
      ∑'g:PaperGroup n k,B.indicator (fun x=>(k:ℝ)*‖paperAmbientCoeff D δ α β x‖^2) g:=by
  let X:=paperWaveProduct (n:=n) D δ α β 0
  let ν:=paperFourierPMF D X (paperWaveProduct_trace_sq D hδ hδ1 α β 0)
  let w:=fun x:PaperGroup n k=>(k:ℝ)*‖paperAmbientCoeff D δ α β x‖^2
  have hSum:Summable w:=(paperCornerTrace_fourier_mass D X).summable
  have hw:∀g,0≤B.indicator w g:=by
    intro g
    by_cases h:g∈B <;> simp [h,w] <;> positivity
  have hI:Summable (B.indicator w):=hSum.indicator _
  have H:∀g,B.indicator ν g=ENNReal.ofReal (B.indicator w g):=by
    intro g
    by_cases hg:g∈B
    · rw [indicator_of_mem hg,indicator_of_mem hg,paperFourierPMF_apply]
      rfl
    · simp [hg]
  change ν.toMeasure.real B=_
  rw [Measure.real,PMF.toMeasure_apply _ (show MeasurableSet B from trivial)]
  simp_rw [H]
  rw [←ENNReal.ofReal_tsum_of_nonneg hw hI,ENNReal.toReal_ofReal (tsum_nonneg hw)]

theorem codingMixture_skeleton_supported_ae (D:SmallRadialProjection k)(wLaw:PMF (CodingSkeleton n)):
    ∀ᵐs∂codingMixture D wLaw,wLaw s.skeleton≠0:=by
  let μ:=codingMixture D wLaw
  rw [ae_iff]
  rw [←μ.tsum_indicator_apply_singleton _ (Set.to_countable _).measurableSet]
  apply tsum_eq_zero_iff.mpr
  intro s
  by_cases h:wLaw s.skeleton≠0
  · simp [h]
  · have H:μ {s}=0:=by
      unfold μ
      rw [codingMixture_singleton,not_ne_iff.mp h,zero_mul]
    simp [H]

theorem actual_paper_fourier_bad_mass (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(hk:0<k){M:ℕ}(hM:0<M)(L c N:ℕ)(η:ℝ)
    (hBad:(codingMixture D (paperSkeletonLaw (n:=n) D hδ hδ1 α β)).real
      {z|(k:ℝ)/4 < |(z.skeleton.d:ℝ)-c| ∨
       η < |((codingShift hk L c N z.skeleton.d z.skeleton.letters z.gaps:ℤ):ℝ)| / (M:ℝ)}≤η):
    ∑'g:PaperGroup n k,(toeplitzBadSet k (1/(M:ℝ)) η (fun g=>(paperWordDegree g:ℤ)-c)
      (paperWordCodingShift hk L c N)).indicator (fun g=>(k:ℝ)*‖paperAmbientCoeff D δ α β g‖^2) g≤η:=by
  let wLaw:=paperSkeletonLaw (n:=n) D hδ hδ1 α β
  let μ:=codingMixture D wLaw
  let B:=toeplitzBadSet k (1/(M:ℝ)) η (fun g:PaperGroup n k=>(paperWordDegree g:ℤ)-c) (paperWordCodingShift hk L c N)
  let A:Set (CodingSample n):={z | (k:ℝ)/4 < |(z.skeleton.d:ℝ)-c| ∨
    η < |((codingShift hk L c N z.skeleton.d z.skeleton.letters z.gaps:ℤ):ℝ)|/(M:ℝ)}
  rw [←paperFourierPMF_measureReal D hδ hδ1 α β B,←actual_paper_coding_distribution D hδ hδ1 α β]
  change (Measure.map (codingSampleWord (k:=k)) μ).real B≤η
  rw [Measure.real,Measure.map_apply (measurable_of_countable _) (show MeasurableSet B from trivial)]
  have H:μ ((codingSampleWord (k:=k)) ⁻¹' B)=μ A:=by
    apply measure_congr
    filter_upwards [codingMixture_valid_ae D wLaw,codingMixture_skeleton_supported_ae D wLaw] with s hV hS
    change codingSampleValid s at hV
    change (codingSampleWord (k:=k) s∈B) ↔ (s∈A)
    unfold B toeplitzBadSet A
    simp only [mem_preimage,mem_setOf_eq,paperWordDegree_sample D hδ hδ1 α β s hV hS,
      paperWordCodingShift_sample hk L c N s hV,Int.cast_sub,Int.cast_natCast,one_div_mul_eq_div]
  rw [H]
  exact hBad

end PaperGenerator
end R587
