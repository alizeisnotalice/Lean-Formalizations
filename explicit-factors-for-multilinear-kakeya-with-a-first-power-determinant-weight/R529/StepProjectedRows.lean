module
public import R529.GaussianGate

@[expose] public section
namespace R529
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

variable {n d:ℕ}

abbrev RowSample (n d:ℕ):=Fin (n+1)×(Coord n×CoeffSpace n d)

def shiftGaussianMeasure (n d:ℕ)(s:ℝ):Measure (Coord n×CoeffSpace n d):=
  (normalizedCubeMeasure (centerCorner n s) s).prod (stdGaussian (CoeffSpace n d))

instance shiftGaussianProbability (n d:ℕ){s:ℝ}[Fact (0<s)]:IsProbabilityMeasure (shiftGaussianMeasure n d s):=by
  letI:=normalizedCube_probability (centerCorner n s) (Fact.out:0<s)
  unfold shiftGaussianMeasure
  infer_instance

def rowSampleMeasure (n d:ℕ)(s:ℝ):Measure (RowSample n d):=
  Measure.count.prod (shiftGaussianMeasure n d s)

instance rowSampleMeasure_finite (n d:ℕ){s:ℝ}[Fact (0<s)]:IsFiniteMeasure (rowSampleMeasure n d s):=by
  unfold rowSampleMeasure
  infer_instance

def gradientRow (A:RadialMatrix n d)(x z:Coord n)(Z:CoeffSpace n d):Space n:=
  (fderiv ℝ (radialEval A) (WithLp.toLp 2 (x+z))).adjoint Z

lemma gradientRow_continuous (A:RadialMatrix n d)(hA:IsUnit A):
    Continuous (fun p:Coord n×(Coord n×CoeffSpace n d)=>gradientRow A p.1 p.2.1 p.2.2):=by
  have hx:Continuous (fun p:Coord n×(Coord n×CoeffSpace n d)=>WithLp.toLp 2 (p.1+p.2.1)):=
    (PiLp.continuous_toLp 2 (fun _:Fin n=>ℝ)).comp (continuous_fst.add (continuous_fst.comp continuous_snd))
  have hd:Continuous (fun p:Coord n×(Coord n×CoeffSpace n d)=>fderiv ℝ (radialEval A) (WithLp.toLp 2 (p.1+p.2.1))):=
    ((radialEval_contDiff A hA).continuous_fderiv (by simp)).comp hx
  have ha:Continuous (fun p:Coord n×(Coord n×CoeffSpace n d)=>(fderiv ℝ (radialEval A) (WithLp.toLp 2 (p.1+p.2.1))).adjoint):=
    ContinuousLinearMap.adjoint.continuous.comp hd
  exact ha.clm_apply (continuous_snd.comp continuous_snd)

def sampleRow (A:RadialMatrix n d)(a:ℝ)(x:Coord n)(p:RowSample n d):Space n:=
  Fin.cases (gradientRow A x p.2.1 p.2.2) (fun i=>a•coordinateUnit i) p.1

lemma sampleRow_zero (A:RadialMatrix n d)(a:ℝ)(x z:Coord n)(Z:CoeffSpace n d):
    sampleRow A a x (0,(z,Z))=gradientRow A x z Z:=rfl

lemma sampleRow_succ (A:RadialMatrix n d)(a:ℝ)(x z:Coord n)(Z:CoeffSpace n d)(i:Fin n):
    sampleRow A a x (i.succ,(z,Z))=a•coordinateUnit i:=rfl

lemma sampleRow_measurable (A:RadialMatrix n d)(hA:IsUnit A)(a:ℝ):
    Measurable (fun p:Coord n×RowSample n d=>sampleRow A a p.1 p.2):=by
  let Y:=Coord n×RowSample n d
  have h(i:Fin (n+1)):Measurable (fun p:Y=>sampleRow A a p.1 (i,p.2.2)):=by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact (gradientRow_continuous A hA).measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    · exact measurable_const
  have he(p:Y):sampleRow A a p.1 p.2=
      ∑i:Fin (n+1),{p:Y|p.2.1=i}.indicator (fun p=>sampleRow A a p.1 (i,p.2.2)) p:=by
    rw [Finset.sum_eq_single p.2.1]
    · rw [indicator_of_mem (show p∈{q:Y|q.2.1=p.2.1} from rfl)]
    · intro i hi hne
      rw [indicator_of_notMem (show p∉{p:Y|p.2.1=i} from Ne.symm hne)]
    · simp
  simp_rw [he]
  exact Finset.measurable_fun_sum _ (fun i _=>(h i).indicator
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const))

lemma gradientRow_abs_inner (A:RadialMatrix n d)(x z:Coord n)(v:Space n)(Z:CoeffSpace n d):
    |inner ℝ (gradientRow A x z Z) v|=|inner ℝ (fderiv ℝ (radialEval A) (WithLp.toLp 2 (x+z)) v) Z|:=by
  unfold gradientRow
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm]

lemma gradientRow_scalar_measurable (A:RadialMatrix n d)(hA:IsUnit A)(x:Coord n)(v:Space n):
    Measurable (fun p:Coord n×CoeffSpace n d=>ENNReal.ofReal |inner ℝ (gradientRow A x p.1 p.2) v|):=by
  have hgrad:Measurable (fun p:Coord n×CoeffSpace n d=>gradientRow A x p.1 p.2):=(gradientRow_continuous A hA).measurable.comp (measurable_const.prodMk measurable_id)
  have hi:Measurable (fun p:Coord n×CoeffSpace n d=>inner ℝ (gradientRow A x p.1 p.2) v):=Measurable.inner hgrad (measurable_const : Measurable (fun _:Coord n×CoeffSpace n d=>v))
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hi)

lemma gradientRow_gaussian_inner (A:RadialMatrix n d)(x z:Coord n)(v:Space n):
    (∫⁻Z:CoeffSpace n d,ENNReal.ofReal |inner ℝ (gradientRow A x z Z) v| ∂stdGaussian (CoeffSpace n d))=
    ENNReal.ofReal (directionalSpeed A (WithLp.toLp 2 (x+z)) v)*gaussianAbsMass:=by
  simp_rw [gradientRow_abs_inner]
  exact gaussian_abs_inner_lintegral _

lemma shiftAverage_lintegral (A:RadialMatrix n d)(hA:IsUnit A){s:ℝ}(hs:0<s)(x:Coord n)(v:Space n):
    (∫⁻z:Coord n,ENNReal.ofReal (directionalSpeed A (WithLp.toLp 2 (x+z)) v) ∂normalizedCubeMeasure (centerCorner n s) s)=
      ENNReal.ofReal (shiftAverage A s x v):=
  (ofReal_integral_eq_lintegral_ofReal (shiftAverage_integrable A hA hs x v)
    (Eventually.of_forall fun _=>norm_nonneg _)).symm

lemma shiftGaussian_scalar_moment (A:RadialMatrix n d)(hA:IsUnit A){s:ℝ}(hs:0<s)(x:Coord n)(v:Space n):
    (∫⁻p:Coord n×CoeffSpace n d,ENNReal.ofReal |inner ℝ (gradientRow A x p.1 p.2) v| ∂shiftGaussianMeasure n d s)=
      ENNReal.ofReal (gaussianAbsConstant*shiftAverage A s x v):=by
  unfold shiftGaussianMeasure
  rw [lintegral_prod (fun p:Coord n×CoeffSpace n d=>ENNReal.ofReal |inner ℝ (gradientRow A x p.1 p.2) v|)
    (gradientRow_scalar_measurable A hA x v).aemeasurable]
  simp_rw [gradientRow_gaussian_inner]
  rw [lintegral_mul_const' gaussianAbsMass _ gaussianAbsMass_finite.ne,shiftAverage_lintegral A hA hs,
    ENNReal.ofReal_mul gaussianAbsConstant_pos.le]
  unfold gaussianAbsConstant
  rw [ENNReal.ofReal_toReal gaussianAbsMass_finite.ne,mul_comm]

def rowNorm (A:RadialMatrix n d)(s a:ℝ)(x:Coord n)(v:Space n):ℝ:=
  a*∑i:Fin n,|v i|+gaussianAbsConstant*shiftAverage A s x v

lemma rowNorm_nonneg (A:RadialMatrix n d){s a:ℝ}(ha:0≤a)(x:Coord n)(v:Space n):0≤rowNorm A s a x v:=by
  unfold rowNorm
  exact add_nonneg (mul_nonneg ha (sum_nonneg fun i _=>abs_nonneg _)) (mul_nonneg gaussianAbsConstant_pos.le (shiftAverage_nonneg _ _ _ _))

lemma sampleRow_moment (A:RadialMatrix n d)(hA:IsUnit A){s a:ℝ}(hs:0<s)(ha:0≤a)(x:Coord n)(v:Space n):
    (∫⁻p,ENNReal.ofReal |inner ℝ (sampleRow A a x p) v| ∂rowSampleMeasure n d s)=ENNReal.ofReal (rowNorm A s a x v):=by
  letI:Fact (0<s):=⟨hs⟩
  have hrow:Measurable (fun p:RowSample n d=>sampleRow A a x p):=(sampleRow_measurable A hA a).comp (measurable_const.prodMk measurable_id)
  have hi:Measurable (fun p:RowSample n d=>inner ℝ (sampleRow A a x p) v):=Measurable.inner hrow (measurable_const : Measurable (fun _:RowSample n d=>v))
  have hme:Measurable (fun p:RowSample n d=>ENNReal.ofReal |inner ℝ (sampleRow A a x p) v|):=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hi)
  unfold rowSampleMeasure
  rw [lintegral_prod _ hme.aemeasurable,lintegral_count,tsum_fintype,Fin.sum_univ_succ]
  have he(i:Fin n):∫⁻p:Coord n×CoeffSpace n d,ENNReal.ofReal |inner ℝ (sampleRow A a x (i.succ,p)) v|
      ∂shiftGaussianMeasure n d s=ENNReal.ofReal (a*|v i|):=by
    have he0(p:Coord n×CoeffSpace n d):sampleRow A a x (i.succ,p)=a•coordinateUnit i:=rfl
    simp_rw [he0,real_inner_smul_left]
    have H:inner ℝ (coordinateUnit i) v=v i:=by
      change inner ℝ (EuclideanSpace.single i (1:ℝ)) v=v i
      simp [EuclideanSpace.inner_single_left]
    rw [H,abs_mul,abs_of_nonneg ha,lintegral_const,measure_univ,mul_one]
  have heZ(p:Coord n×CoeffSpace n d):sampleRow A a x (0,p)=gradientRow A x p.1 p.2:=rfl
  simp_rw [heZ,he]
  rw [shiftGaussian_scalar_moment A hA hs,←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg ha (abs_nonneg _)),
      ←Finset.mul_sum,←ENNReal.ofReal_add (mul_nonneg gaussianAbsConstant_pos.le (shiftAverage_nonneg _ _ _ _))
        (mul_nonneg ha (sum_nonneg fun i _=>abs_nonneg _))]
  unfold rowNorm
  rw [add_comm]

end
end R529
