module
public import R587.ActualCornerMultiDegreeSeries
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Moments.Variance
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

def paperDegreeSinglePMF {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℝ):PMF ℕ:=
  ⟨fun m=>ENNReal.ofReal (‖cornerWaveNormalizedCoeff δ α β m‖^2),by
    apply (CompleteLattice.summable : Summable (fun m=>ENNReal.ofReal (‖cornerWaveNormalizedCoeff δ α β m‖^2))).hasSum_iff.mpr
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (cornerWaveNormalizedCoeff_mass hδ hδ1 α β).summable,
      (cornerWaveNormalizedCoeff_mass hδ hδ1 α β).tsum_eq]
    simp⟩

theorem paperDegreeSinglePMF_apply {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℝ)(m:ℕ):
    paperDegreeSinglePMF hδ hδ1 α β m=ENNReal.ofReal (‖cornerWaveNormalizedCoeff δ α β m‖^2):=rfl

theorem paperDegreeSingle_moment {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℝ){r:ℕ}(hr:r=1∨r=2):
    Integrable (fun m:ℕ=>(m:ℝ)^r) (paperDegreeSinglePMF hδ hδ1 α β).toMeasure ∧
    (∫m:ℕ,(m:ℝ)^r ∂(paperDegreeSinglePMF hδ hδ1 α β).toMeasure)≤(if r=1 then 32 else 64/δ):=by
  let P:=paperDegreeSinglePMF hδ hδ1 α β
  have H:=cornerWaveNormalizedCoeff_moment hδ hδ1 α β r hr
  have hI:Integrable (fun m:ℕ=>(m:ℝ)^r) P.toMeasure:=by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm,lintegral_countable']
    have he:∀m:ℕ,ENNReal.ofReal ‖(m:ℝ)^r‖*P.toMeasure {m}=
      ENNReal.ofReal ((m:ℝ)^r*‖cornerWaveNormalizedCoeff δ α β m‖^2):=by
      intro m
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),paperDegreeSinglePMF_apply,
        Real.norm_eq_abs,abs_of_nonneg (by positivity),ENNReal.ofReal_mul]
      positivity
    simp_rw [he]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) H.1]
    exact ENNReal.ofReal_lt_top
  refine ⟨hI,?_⟩
  rw [PMF.integral_eq_tsum P _ hI]
  have he:∀m:ℕ,(P m).toReal • (m:ℝ)^r=(m:ℝ)^r*‖cornerWaveNormalizedCoeff δ α β m‖^2:=by
    intro m
    rw [paperDegreeSinglePMF_apply,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
    ring
  simp_rw [he]
  exact H.2

def paperDegreeMeasure (n:ℕ){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℕ→ℝ):Measure (Fin n→ℕ):=
  Measure.pi (fun i:Fin n=>(paperDegreeSinglePMF hδ hδ1 (α i.val) (β i.val)).toMeasure)

instance paperDegreeMeasure_probability (n:ℕ){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℕ→ℝ):
    IsProbabilityMeasure (paperDegreeMeasure n hδ hδ1 α β):=by
  unfold paperDegreeMeasure
  infer_instance

def paperDegreePMF (n:ℕ){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℕ→ℝ):PMF (Fin n→ℕ):=
  (paperDegreeMeasure n hδ hδ1 α β).toPMF

theorem paperDegreePMF_apply {n:ℕ}{δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℕ→ℝ)(m:Fin n→ℕ):
    paperDegreePMF n hδ hδ1 α β m=ENNReal.ofReal (‖paperDegreeScalar δ α β m‖^2):=by
  rw [paperDegreePMF,Measure.toPMF_apply,paperDegreeMeasure,Measure.pi_singleton]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),paperDegreeSinglePMF_apply]
  unfold paperDegreeScalar
  rw [norm_prod,←Finset.prod_pow,ENNReal.ofReal_prod_of_nonneg (fun i _=>sq_nonneg _)]

theorem paperDegree_eval_law {n:ℕ}{δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℕ→ℝ)(i:Fin n):
    HasLaw (fun m:Fin n→ℕ=>m i) (paperDegreeSinglePMF hδ hδ1 (α i.val) (β i.val)).toMeasure
      (paperDegreeMeasure n hδ hδ1 α β):=
  (measurePreserving_eval (fun i:Fin n=>(paperDegreeSinglePMF hδ hδ1 (α i.val) (β i.val)).toMeasure) i).hasLaw

theorem paperDegree_eval_indep {n:ℕ}{δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℕ→ℝ):
    iIndepFun (fun i (m:Fin n→ℕ)=>m i) (paperDegreeMeasure n hδ hδ1 α β):=by
  unfold paperDegreeMeasure
  exact iIndepFun_pi (X:=fun _=>id) (fun _=>aemeasurable_id)

end PaperGenerator
end R587
