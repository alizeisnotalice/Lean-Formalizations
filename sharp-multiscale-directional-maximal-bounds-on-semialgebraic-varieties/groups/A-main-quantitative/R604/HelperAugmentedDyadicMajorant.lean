module
public import R604.HelperAugmentedDyadicGeometryAE
public import R604.HelperAugmentedConflictPartition
public import R604.ActualConflictGeneralPartition
public import R604.ActualPhysicalMomentMeasurable
public import R604.ActualConflictPointwiseMajorant

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

def augmentedDyadicCurveCostPoly (n s q:ℕ)(b:Fin (s+q)→ℕ):ℕ[X]:=
  (curveGroupCoverBudgetPoly n (s*n+q)).comp (augmentedNamedCarrierPoly 1 n s q b)

def augmentedDyadicMomentCostPoly (n s q:ℕ)(b:Fin (s+q)→ℕ):ℕ[X]:=
  augmentedDyadicPhysicalGroupCountPoly n s q b*physicalSegmentCountPoly n (s+q) 3*physicalSegmentCountPoly n (s+q) 1

/-- The actual adjacent dyadic-level difference has a measurable
scalar majorant on the honest independent sample-pair product space.
The grouping choice is not assumed measurable. The exact polynomial
complexity factor and original N^(1/4) r^(1/2) squared-norm cost are
derived from the real curve estimate and conflict moment. -/
theorem actual_augmented_dyadic_difference_majorant (n s q:ℕ)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{E L r:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell 1 (n+1) (s+q) E α)(Q:ℕ[X])(src:PreparedCanonicalMarkerSource P Q)
      (col:ℕ→α)(idx:α→ℕ)(hIdx:∀z,idx z≤L∧P.y z=P.y (col (idx z)))
      (hy:∀j<L,(P.y (col j)) 0<(P.y (col (j+1))) 0)
      (f:AmbientL2 (n+1))(hf:f≠0)(hr:0<r),
      let ρ:Measure (Ambient (n+1)×ℝ):=(actualSpectralProbability f).prod conflictUniformPriority
      let ν:=Measure.pi (fun _:Fin r=>ρ)
      ∃X:((Fin r→Ambient (n+1)×ℝ)×(Fin r→Ambient (n+1)×ℝ))→ℝ≥0∞,
        Measurable X∧
        (∀ᵐw:(Fin r→Ambient (n+1)×ℝ)×(Fin r→Ambient (n+1)×ℝ)∂ν.prod ν,
          (∫⁻x,(augmentedComparisonDifferenceMax (canonicalAugmentedTotalFamily src Ψ hΨ (dyadicOldSpectral w.1))
            (canonicalAugmentedTotalFamily src Ψ hΨ (dyadicFullSpectral w.1 w.2)) Finset.univ f x)^2∂volume)≤X w)∧
        (∫⁻w,X w∂ν.prod ν)≤
          C*(ENNReal.ofReal (samplingAnalyticBudget 1 (n+1) (s+q) P.b Q E))^M*
            (((augmentedDyadicCurveCostPoly (n+1) s q P.b).eval E:ℕ):ℝ≥0∞)*
            (((augmentedDyadicMomentCostPoly (n+1) s q P.b).eval E:ℕ):ℝ≥0∞)^(3/4:ℝ)*
            (Fintype.card α:ℝ≥0∞)^(1/4:ℝ)*(r:ℝ≥0∞)^(1/2:ℝ)*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨M,A,hA,HA⟩:=actual_augmented_conflict_general_partition_energy n s q (s*(n+1)) 1 Ψ
  obtain ⟨B,hB,HB⟩:=actual_physical_conflict_four_thirds (n:=n+1) (s:=s+q)
  refine ⟨M,192*A*B^(3/4:ℝ),by finiteness,?_⟩
  intro E L r α _ P Q src col idx hIdx hy f hf hr
  dsimp only
  let ρ:Measure (Ambient (n+1)×ℝ):=(actualSpectralProbability f).prod conflictUniformPriority
  let ν:=Measure.pi (fun _:Fin r=>ρ)
  letI:IsProbabilityMeasure (actualSpectralProbability f):=actualSpectralProbability_isProbability f hf
  letI:IsProbabilityMeasure ρ:=by dsimp [ρ];infer_instance
  letI:IsProbabilityMeasure ν:=by dsimp [ν];infer_instance
  let P':=P.reindex col
  let R:=actualPhysicalRootMarks P'.a P'.c P'.D P'.hac
  let K:ℕ:=(augmentedDyadicPhysicalGroupCountPoly (n+1) s q P.b).eval E
  let Z:ℕ:=(augmentedNamedCarrierPoly 1 (n+1) s q P.b).eval E
  let U:ℝ≥0∞:=((curveGroupCoverBudgetPoly (n+1) (s*(n+1)+q)).eval Z:ℕ)
  let H:ℝ≥0∞:=ENNReal.ofReal (samplingAnalyticBudget 1 (n+1) (s+q) P.b Q E)
  let G:=fun w:((Fin r→Ambient (n+1)×ℝ)×(Fin r→Ambient (n+1)×ℝ))=>
    R.priorityFamily.segmentFamily (L:=L) Finset.univ (fun i=>w.1 i.val)
  let p:=fun w:(Fin r→Ambient (n+1)×ℝ)=>fun c:MarkSegmentName (Fin r) L ((s+q)*(n+2)^2)=>
    ρ (R.priorityFamily.conflictSet Finset.univ (fun i=>w i.val) c)
  let W:=fun w:((Fin r→Ambient (n+1)×ℝ)×(Fin r→Ambient (n+1)×ℝ))=>
    ∑c∈G w,(R.priorityFamily.newSegmentCount w.1 w.2 c:ℝ≥0∞)*p w.1 c^(4/3:ℝ)
  have hW:Measurable W:=finiteMarkFamily_secondMoment_measurable R.priorityFamily ρ R.priorityFamily_exists
    R.priorityFamily_key conflictPriorityKey_lt_measurable conflictPriorityKey_eq_measurable _
  let A':ℝ≥0∞:=A*H^M*U*ENNReal.ofReal ‖f‖^2*192*(Fintype.card α:ℝ≥0∞)^(1/4:ℝ)*(K:ℝ≥0∞)^(3/4:ℝ)
  let X:=fun w=>A'*(W w)^(3/4:ℝ)
  have hX:Measurable X:=measurable_const.mul (hW.pow_const _)
  refine ⟨X,hX,?_,?_⟩
  · filter_upwards [actual_augmented_dyadic_geometry_ae (r:=r) P Q src Ψ hΨ col idx hIdx f hf] with w hw
    obtain ⟨g,hMaps,hCount,hGeo,hBad⟩:=hw
    let F₀:=canonicalAugmentedTotalFamily src Ψ hΨ (dyadicOldSpectral w.1)
    let F₁:=canonicalAugmentedTotalFamily src Ψ hΨ (dyadicFullSpectral w.1 w.2)
    let E₀:Finset α:=Finset.univ
    have hGeo':∀a∈E₀.image g,∃U₀ U₁:Set (Ambient 1),∃V₀ V₁:Ambient 1→Fin (s*(n+1)+q)→Ambient (n+1),
      GroupCarrier Z 1 U₀ V₀∧GroupCarrier Z 1 U₁ V₁∧
        ∀z∈comparisonGroup g E₀ a,P.y z∈U₀∧P.y z∈U₁∧V₀ (P.y z)=Fin.addCases (F₀.w z) (F₀.signAt z)∧V₁ (P.y z)=Fin.addCases (F₁.w z) (F₁.signAt z):=by
      intro a ha
      obtain ⟨U₀,V₀,U₁,V₁,hU₀,hU₁,hU⟩:=hGeo a ha
      exact ⟨U₀,U₁,V₀,V₁,hU₀,hU₁,fun z hz=>hU z (Finset.mem_filter.mp hz).2⟩
    have H₁:=HA F₀ F₁ (canonical_augmented_total_budget src Ψ hΨ (dyadicOldSpectral w.1)).1 (canonical_augmented_total_budget src Ψ hΨ (dyadicFullSpectral w.1 w.2)).1 E₀ g Prod.fst Z P.y hGeo' f hf
      (physicalOldSegmentSet P col w.1) (physicalOldSegmentSet_measurable P col w.1)
      (p w.1) (fun a=>physicalOldSegmentSet_probability P col w.1 a f hf)
      (fun z _=>(hBad z).1) (fun z _=>(hBad z).2)
    have hBF₀:F₀.B=samplingAnalyticBudget 1 (n+1) (s+q) P.b Q E:=(canonical_augmented_total_budget src Ψ hΨ (dyadicOldSpectral w.1)).2.1
    have hBF₁:F₁.B=samplingAnalyticBudget 1 (n+1) (s+q) P.b Q E:=(canonical_augmented_total_budget src Ψ hΨ (dyadicFullSpectral w.1 w.2)).2.1
    rw [hBF₀,hBF₁,max_self] at H₁
    apply H₁.trans
    have hm:∀a∈E₀.image g,1≤(comparisonGroup g E₀ a).card:=by
      intro a ha
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
      exact Finset.one_le_card.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
    have hMass:∑a∈E₀.image g,(comparisonGroup g E₀ a).card≤Fintype.card α:=by
      rw [comparisonGroup_card_sum,Finset.card_univ]
    have hMaps':∀a∈E₀.image g,a.1∈G w:=by
      intro a ha
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
      exact hMaps z
    have H₂:=conflict_group_pointwise_majorant (E₀.image g) (G w) Prod.fst (p w.1)
      (R.priorityFamily.newSegmentCount w.1 w.2) (fun a=>(comparisonGroup g E₀ a).card)
      K (Fintype.card α) hMaps' (fun a _=>hCount a) hm hMass
    exact (mul_le_mul' (le_rfl : A*H^M*U*ENNReal.ofReal ‖f‖^2≤_) H₂).trans_eq (by unfold X A' W;ac_rfl)
  · have hMom: (∫⁻w,W w∂ν.prod ν)≤
        (((physicalSegmentCountPoly (n+1) (s+q) 3).eval E:ℕ):ℝ≥0∞)*
        (((physicalSegmentCountPoly (n+1) (s+q) 1).eval E:ℕ):ℝ≥0∞)*B*(r:ℝ≥0∞)^(2/3:ℝ):=
      (HB P' hy f hf hr).2
    rw [lintegral_const_mul _ (hW.pow_const _)]
    apply (mul_le_mul' le_rfl ((conflict_three_quarter_jensen (ν.prod ν) W hW.aemeasurable).trans
      (ENNReal.rpow_le_rpow hMom (by norm_num:0≤(3/4:ℝ))))).trans_eq
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(3/4:ℝ)),←ENNReal.rpow_mul,
      show (2/3:ℝ)*(3/4)=1/2 by norm_num]
    unfold A' H U K Z augmentedDyadicCurveCostPoly augmentedDyadicMomentCostPoly
    simp only [Polynomial.eval_comp,Polynomial.eval_mul,Nat.cast_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(3/4:ℝ))]
    ac_rfl

end
end R604
