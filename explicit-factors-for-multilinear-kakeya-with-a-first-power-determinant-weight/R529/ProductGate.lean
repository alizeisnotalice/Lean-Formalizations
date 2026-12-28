module
public import R529.ProductMeasureDom

@[expose] public section
namespace R529
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable {n d k:ℕ}

def singleGate (A:RadialMatrix n d)(x:Coord n):Set (RowSample n d):=
  {p|p.1=0→|gaussianComponent A p.2.1 p.2.2 (WithLp.toLp 2 x)|≤1}

lemma singleGate_measurable (A:RadialMatrix n d)(hA:IsUnit A)(x:Coord n):
    MeasurableSet (singleGate A x):=by
  have h:Continuous (fun p:Coord n×CoeffSpace n d=>gaussianComponent A p.1 p.2 (WithLp.toLp 2 x)):=by
    unfold gaussianComponent
    exact ((radialEval_contDiff A hA).continuous.comp (continuous_const.add
      ((PiLp.continuous_toLp 2 (fun _:Fin n=>ℝ)).comp continuous_fst))).inner continuous_snd
  have hh:Measurable (fun p:RowSample n d=>gaussianComponent A p.2.1 p.2.2 (WithLp.toLp 2 x)):=
    h.measurable.comp measurable_snd
  have he:singleGate A x={p:RowSample n d|p.1≠0}∪{p:RowSample n d| |gaussianComponent A p.2.1 p.2.2 (WithLp.toLp 2 x)|≤1}:=by
    ext p
    simp [singleGate,imp_iff_not_or]
  rw [he]
  exact (measurableSet_eq_fun measurable_fst measurable_const).compl.union
    (measurableSet_le (continuous_abs.measurable.comp hh) measurable_const)

lemma rowGate_iff_single (A:RadialMatrix n d)(x:Space n)(p:Fin k→RowSample n d):
    rowGate A p x↔∀i,p i∈singleGate A x.ofLp:=by
  constructor <;> intro h i hi
  · have H:=h i hi
    simpa [rowComponent,hi] using H
  · have H:=h i hi
    simpa [rowComponent,hi] using H

lemma singleGate_dom (A:RadialMatrix n d)(hA:IsUnit A){s:ℝ}(hs:0<s)(a:ℝ)(x:Coord n)
    (f:Space n→ℝ≥0∞)(hf:Measurable f):
    gaussianGateMass*(∫⁻p,f (sampleRow A a x p) ∂rowSampleMeasure n d s)≤
      ∫⁻p in singleGate A x,f (sampleRow A a x p) ∂rowSampleMeasure n d s:=by
  letI:Fact (0<s):=⟨hs⟩
  let g:=fun p:RowSample n d=>f (sampleRow A a x p)
  have hg:Measurable g:=hf.comp ((sampleRow_measurable A hA a).comp (measurable_const.prodMk measurable_id))
  rw [←lintegral_indicator (singleGate_measurable A hA x)]
  change gaussianGateMass*(∫⁻p,g p ∂rowSampleMeasure n d s)≤
    ∫⁻p,(singleGate A x).indicator g p ∂rowSampleMeasure n d s
  unfold rowSampleMeasure
  rw [lintegral_prod _ hg.aemeasurable,lintegral_prod _ (hg.indicator (singleGate_measurable A hA x)).aemeasurable,
    lintegral_count,lintegral_count,tsum_fintype,tsum_fintype,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine Fin.cases ?_ (fun j=>?_) i
  · have hM:Measurable (fun p:Coord n×CoeffSpace n d=>g (0,p)):=
      hg.comp (measurable_const.prodMk measurable_id)
    have hM':Measurable (fun p:Coord n×CoeffSpace n d=>(singleGate A x).indicator g (0,p)):=
      (hg.indicator (singleGate_measurable A hA x)).comp (measurable_const.prodMk measurable_id)
    unfold shiftGaussianMeasure
    rw [lintegral_prod _ hM.aemeasurable,lintegral_prod _ hM'.aemeasurable,
      ←lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top gaussianGateMass_le_one)]
    apply lintegral_mono
    intro z
    have he(Z:CoeffSpace n d):(singleGate A x).indicator g (0,(z,Z))=
        ({Z:CoeffSpace n d| |inner ℝ (radialEval A (WithLp.toLp 2 (x+z))) Z|≤1}).indicator
          (fun Z=>f ((fderiv ℝ (radialEval A) (WithLp.toLp 2 (x+z))).adjoint Z)) Z:=by
      by_cases h:|inner ℝ (radialEval A (WithLp.toLp 2 (x+z))) Z|≤1
      · rw [indicator_of_mem (show (0,(z,Z))∈singleGate A x from fun _=>h),indicator_of_mem h]
        rfl
      · rw [indicator_of_notMem (show (0,(z,Z))∉singleGate A x from fun H=>h (H rfl)),indicator_of_notMem h]
    simp_rw [he]
    exact (gaussian_gradient_gate A hA (WithLp.toLp 2 (x+z)) f hf).ge
  · have H(p:Coord n×CoeffSpace n d):(singleGate A x).indicator g (j.succ,p)=g (j.succ,p):=
      indicator_of_mem (fun h=>False.elim (Fin.succ_ne_zero j h)) _
    simp_rw [H]
    exact (mul_le_mul' gaussianGateMass_le_one le_rfl).trans_eq (one_mul _)

lemma rowLaw_dom (A:RadialMatrix n d)(hA:IsUnit A){s:ℝ}(hs:0<s)(a:ℝ)(x:Coord n):
    gaussianGateMass • ((rowSampleMeasure n d s).map (sampleRow A a x))≤
      ((rowSampleMeasure n d s).restrict (singleGate A x)).map (sampleRow A a x):=by
  have hm:Measurable (sampleRow A a x):=(sampleRow_measurable A hA a).comp (measurable_const.prodMk measurable_id)
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.smul_apply]
  change gaussianGateMass * ((rowSampleMeasure n d s).map (sampleRow A a x)) B ≤ _
  let f:Space n→ℝ≥0∞:=B.indicator 1
  have hf:Measurable f:=measurable_const.indicator hB
  have Hμ:((rowSampleMeasure n d s).map (sampleRow A a x)) B=
      ∫⁻p,f (sampleRow A a x p) ∂rowSampleMeasure n d s:=by
    rw [←lintegral_map hf hm]
    exact (lintegral_indicator_one hB).symm
  have Hν:(((rowSampleMeasure n d s).restrict (singleGate A x)).map (sampleRow A a x)) B=
      ∫⁻p in singleGate A x,f (sampleRow A a x p) ∂rowSampleMeasure n d s:=by
    rw [←lintegral_map hf hm]
    exact (lintegral_indicator_one hB).symm
  rw [Hμ,Hν]
  exact singleGate_dom A hA hs a x _ (measurable_const.indicator hB)

lemma product_map_dom_integral {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (μ ν:Measure X)[IsFiniteMeasure μ][IsFiniteMeasure ν](r:X→Y)(hr:Measurable r)
    (c:ℝ≥0∞)(hc:c<∞)(hdom:c•μ.map r≤ν.map r)(k:ℕ)
    (f:(Fin k→Y)→ℝ≥0∞)(hf:Measurable f):
    c^k*(∫⁻ p,f (r∘p) ∂Measure.pi (fun _:Fin k=>μ))≤
      ∫⁻p,f (r∘p) ∂Measure.pi (fun _:Fin k=>ν):=by
  letI:IsFiniteMeasure (μ.map r):=μ.isFiniteMeasure_map r
  letI:IsFiniteMeasure (ν.map r):=ν.isFiniteMeasure_map r
  have hR:Measurable (fun p:Fin k→X=>r∘p):=Measurable.of_eval fun i=>hr.comp (measurable_pi_apply i)
  have hmapμ:(Measure.pi (fun _:Fin k=>μ)).map (fun p:Fin k→X=>r∘p)=
      Measure.pi (fun _:Fin k=>μ.map r):=Measure.pi_map_pi (fun _=>hr.aemeasurable)
  have hmapν:(Measure.pi (fun _:Fin k=>ν)).map (fun p:Fin k→X=>r∘p)=
      Measure.pi (fun _:Fin k=>ν.map r):=Measure.pi_map_pi (fun _=>hr.aemeasurable)
  rw [←lintegral_map hf hR,←lintegral_map hf hR,hmapμ,hmapν]
  exact lintegral_pi_dom _ _ _ hc hdom k f hf

set_option backward.isDefEq.respectTransparency true in
lemma actual_product_gate (A:RadialMatrix n d)(hA:IsUnit A){s:ℝ}(hs:0<s)(a:ℝ)(x:Coord n)
    (E:Plane n k):
    gaussianGateMass^k * projectedRowIntegral A s a x E≤
      ∫⁻p in {p:Fin k→RowSample n d|rowGate A p (WithLp.toLp 2 x)},
        ENNReal.ofReal (projectedDet E (fun i=>sampleRow A a x (p i))) ∂Measure.pi (fun _:Fin k=>rowSampleMeasure n d s):=by
  letI:Fact (0<s):=⟨hs⟩
  let μ:=rowSampleMeasure n d s
  let ν:=μ.restrict (singleGate A x)
  letI:IsFiniteMeasure μ:=rowSampleMeasure_finite n d
  letI:IsFiniteMeasure ν:=inferInstance
  let r:=sampleRow A a x
  let f: (Fin k→Space n)→ℝ≥0∞:=fun u=>ENNReal.ofReal (projectedDet E u)
  have hf:Measurable f:=by
    change Measurable (ENNReal.ofReal ∘ (fun p:Plane n k×(Fin k→Space n)=>projectedDet p.1 p.2) ∘ (fun u:Fin k→Space n=>(E,u)))
    exact ENNReal.measurable_ofReal.comp ((projectedDet_measurable (n:=n) (k:=k)).comp (measurable_const.prodMk measurable_id))
  have hr:Measurable r:=(sampleRow_measurable A hA a).comp (measurable_const.prodMk measurable_id)
  have he:{p:Fin k→RowSample n d|rowGate A p (WithLp.toLp 2 x)}=Set.univ.pi (fun _:Fin k=>singleGate A x):=by
    ext p; simp [rowGate_iff_single]
  rw [he,Measure.restrict_pi_pi (fun _:Fin k=>rowSampleMeasure n d s) (fun _=>singleGate A x)]
  change gaussianGateMass^k*(∫⁻p,f (r∘p) ∂Measure.pi (fun _:Fin k=>μ))≤
    ∫⁻p,f (r∘p) ∂Measure.pi (fun _:Fin k=>ν)
  exact product_map_dom_integral μ ν r hr gaussianGateMass
    (gaussianGateMass_le_one.trans_lt ENNReal.one_lt_top) (rowLaw_dom A hA hs a x) k f hf

end
end R529
