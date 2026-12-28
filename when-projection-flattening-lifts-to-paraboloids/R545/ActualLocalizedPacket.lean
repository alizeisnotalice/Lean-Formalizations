module
public import R543.ActualGroupedAffine
public import R545.ActualGraphShear
public import R545.ActualCountableGroupedMoment

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

def packetWeight {d:ℕ}(μ:Measure (EVec d))(k:Fin d→ℤ):ℝ≥0∞:=
  ENNReal.ofReal (Real.exp (Real.sqrt d))*foldWeightedMass μ (latticeVector k)

def packetPhysical {d:ℕ}(μ:Measure (EVec d))(g:EVec d→ℝ)(A:Set (EVec d))(k:Fin d→ℤ):Measure (EVec (d+1)):=
  (μ.restrict (A∩latticeCube k)).map (graphMap g)

def packetNormalized {d:ℕ}(μ:Measure (EVec d))(g:EVec d→ℝ)(A:Set (EVec d))(k:Fin d→ℤ):Measure (EVec (d+1)):=
  (packetWeight μ k)⁻¹•packetPhysical μ g A k

theorem packetWeight_pos {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ](k:Fin d→ℤ):
    0<packetWeight μ k:=by
  unfold packetWeight
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' (foldWeightedMass_pos μ _).ne'

theorem packetWeight_fin {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ](k:Fin d→ℤ):
    packetWeight μ k≠∞:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (foldWeightedMass_fin μ _)

theorem packetPhysical_finite {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ](g:EVec d→ℝ)(A:Set (EVec d))(k:Fin d→ℤ):
    IsFiniteMeasure (packetPhysical μ g A k):=by unfold packetPhysical;infer_instance

theorem packetNormalized_finite {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ](g:EVec d→ℝ)(A:Set (EVec d))(k:Fin d→ℤ):
    IsFiniteMeasure (packetNormalized μ g A k):=by
  letI:=packetPhysical_finite μ g A k
  exact (packetPhysical μ g A k).smul_finite (ENNReal.inv_ne_top.mpr (packetWeight_pos μ k).ne')

theorem actual_packet_local_dominates {d:ℕ}(μ:Measure (EVec d))(k:Fin d→ℤ):
    μ.restrict (latticeCube k)≤ENNReal.ofReal (Real.exp (Real.sqrt d))•exponentialLocal μ (latticeVector k):=by
  apply Measure.le_iff.mpr
  intro S hS
  rw[Measure.restrict_apply hS,Measure.smul_apply,smul_eq_mul,exponentialLocal,withDensity_apply _ hS,
    ←lintegral_const_mul _ (exponentialWeight_measurable _)]
  let T:=S∩latticeCube k
  have hT:MeasurableSet T:=hS.inter (latticeCube_measurable k)
  calc
    μ T=∫⁻_:EVec d,1∂μ.restrict T:=by simp[Measure.restrict_apply MeasurableSet.univ]
    _≤∫⁻x,ENNReal.ofReal (Real.exp (Real.sqrt d))*exponentialWeight (latticeVector k) x∂μ.restrict T:=by
      apply lintegral_mono_ae
      filter_upwards[ae_restrict_mem hT] with x hx
      rw[exponentialWeight,←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
      have hdist:dist x (latticeVector k)≤Real.sqrt d:=latticeCube_dist_le k (show x∈latticeCube k from hx.2)
      rw[←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by linarith))
    _≤_:=lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl

/-- Each actual physical packet is genuinely dominated by the normalized
graph lift of the fold-extended input, followed by a determinant-one shear. -/
theorem actual_packet_affine_domination {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (g:EVec d→ℝ)(hg:ContDiff ℝ 1 g)(A:Set (EVec d))(hA:MeasurableSet A)(k:Fin d→ℤ):
    packetNormalized μ g A k≤affineMeasure
      ((foldNormalizedLaw μ (latticeVector k)).map (normalizedGraph g (latticeVector k)))
      (graphAppend (latticeVector k) (g (latticeVector k))) (graphShear (fderiv ℝ g (latticeVector k))):=by
  let z:=latticeVector k
  let T:=A∩latticeCube k
  let S:=fun x:EVec d=>foldVector (x-z)
  let F:=fun x:EVec d=>graphAppend z (g z)+graphShear (fderiv ℝ g z) (normalizedGraph g z (S x))
  have hS:Measurable S:=(foldVector_lipschitz d).continuous.measurable.comp (by fun_prop)
  have hF:Measurable F:=by
    have hG:Continuous (normalizedGraph g z):=(normalizedGraph_contDiff g hg z).continuous
    unfold F
    exact (measurable_const.add ((graphShear (fderiv ℝ g z)).continuous.measurable.comp (hG.measurable.comp hS)))
  have hEq:(μ.restrict T).map (graphMap g)=(μ.restrict T).map F:=by
    apply Measure.map_congr
    filter_upwards[ae_restrict_mem (hA.inter (latticeCube_measurable k))] with x hx
    rw[graphMap_normalized_affine g z x]
    unfold F S
    rw[latticeCube_fold_identity k hx.2]
  have hDom:μ.restrict T≤ENNReal.ofReal (Real.exp (Real.sqrt d))•exponentialLocal μ z:=
    (Measure.restrict_mono inter_subset_right le_rfl).trans (actual_packet_local_dominates μ k)
  have hMap:=Measure.map_mono hDom hF
  rw[Measure.map_smul _ hF.aemeasurable] at hMap
  have hAf:Measurable (fun x:EVec (d+1)=>graphAppend z (g z)+graphShear (fderiv ℝ g z) x):=
    measurable_const.add (graphShear (fderiv ℝ g z)).continuous.measurable
  have hNorm:Measurable (normalizedGraph g z):=(normalizedGraph_contDiff g hg z).continuous.measurable
  have hFold:Measurable (foldVector (d:=d)):=(foldVector_lipschitz d).continuous.measurable
  have hTr:Measurable (fun x:EVec d=>x-z):=by fun_prop
  have hEnd:(exponentialLocal μ z).map F=
      affineMeasure ((foldWeightedLaw μ z).map (normalizedGraph g z))
        (graphAppend z (g z)) (graphShear (fderiv ℝ g z)):=by
    unfold affineMeasure foldWeightedLaw translatedMeasure
    rw[Measure.map_map hAf hNorm,
      Measure.map_map (hAf.comp hNorm) hFold,
      Measure.map_map ((hAf.comp hNorm).comp hFold) hTr]
    rfl
  rw[hEnd,←foldWeightedLaw_scaled μ z] at hMap
  rw[Measure.map_smul _ hNorm.aemeasurable,affineMeasure,Measure.map_smul _ hAf.aemeasurable,smul_smul] at hMap
  rw[packetNormalized,packetPhysical,hEq]
  apply Measure.le_iff.mpr
  intro E hE
  have hE' := hMap E
  rw[smul_apply,smul_eq_mul] at hE'
  rw[smul_apply,smul_eq_mul]
  refine (mul_le_mul_right hE' _).trans_eq ?_
  rw[←mul_assoc,show ENNReal.ofReal (Real.exp (Real.sqrt d))*foldWeightedMass μ z=packetWeight μ k from rfl,
    ENNReal.inv_mul_cancel (packetWeight_pos μ k).ne' (packetWeight_fin μ k),one_mul]
  rfl

theorem packetPhysical_decomposition {d:ℕ}(μ:Measure (EVec d))(g:EVec d→ℝ)(hg:ContDiff ℝ 1 g)
    (A:Set (EVec d))(hA:MeasurableSet A):
    (μ.restrict A).map (graphMap g)=Measure.sum (packetPhysical μ g A):=by
  have hF:Measurable (graphMap g):=(graphMap_contDiff g hg).continuous.measurable
  apply Measure.ext
  intro S hS
  rw[Measure.map_apply hF hS,Measure.restrict_apply (hF hS),Measure.sum_apply _ hS]
  simp only[packetPhysical,Measure.map_apply hF hS,Measure.restrict_apply (hF hS)]
  rw[show (graphMap g)⁻¹'S∩A=⋃k:Fin d→ℤ,((graphMap g)⁻¹'S∩(A∩latticeCube k)) from by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨fun i=>⌊x i⌋,hx.1,hx.2,latticeCube_cover x⟩
    · intro hx;obtain ⟨k,hk⟩:=mem_iUnion.mp hx;exact ⟨hk.1,hk.2.1⟩]
  rw[measure_iUnion]
  · exact fun i j h=> (latticeCube_disjoint h).mono (inter_subset_right.trans inter_subset_right)
      (inter_subset_right.trans inter_subset_right)
  · exact fun k=>(hF hS).inter (hA.inter (latticeCube_measurable k))

theorem packetWeight_sum_fin {d:ℕ}(hd:0<d)(μ:Measure (EVec d))[IsProbabilityMeasure μ]:
    (∑'k:Fin d→ℤ,packetWeight μ k)<∞:=by
  unfold packetWeight
  rw[ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (actual_foldWeightedMass_sum hd μ)

theorem packetNormalized_sum {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ](g:EVec d→ℝ)
    (hg:ContDiff ℝ 1 g)(A:Set (EVec d))(hA:MeasurableSet A):
    (μ.restrict A).map (graphMap g)=countablePositiveSum (fun k=>(packetWeight μ k).toReal) (packetNormalized μ g A):=by
  rw[packetPhysical_decomposition μ g hg A hA,countablePositiveSum]
  congr 1
  funext k
  rw[packetNormalized,ENNReal.ofReal_toReal (packetWeight_fin μ k),
    smul_smul,ENNReal.mul_inv_cancel (packetWeight_pos μ k).ne' (packetWeight_fin μ k),one_smul]

end
end R545.Actual
