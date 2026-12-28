module
public import R545.ActualMapGroupReceiver

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

theorem actual_map_group_receiver_with_law {d n b N:ℕ}
    (μ:Measure (EVec d))[IsProbabilityMeasure μ](F:EVec d → EVec n) (hF:Measurable F)
    (G:Set (Fin b → EVec d)) (hG:MeasurableSet G)
    {u a B D C c:ℝ}
    (hBad:((Measure.pi (fun _:Fin b=>μ)) Gᶜ).toReal ≤ C*u^a)
    (hN:(N:ℝ) ≤ C*u^(-B))
    (S:Fin N → Set (Fin b → EVec d)) (hCover:G⊆⋃i,S i)
    (ν:Fin N → Measure (EVec n)) (hProb:∀i,IsProbabilityMeasure (ν i))
    (A:Fin N → EVec n→L[ℝ]EVec n) (v:Fin N → EVec n)
    (f:Fin N → (Fin b → EVec d) → EVec n)
    (hf:∀i,Measurable (f i)) (hLaw:∀i,ν i=(Measure.pi (fun _:Fin b=>μ)).map (f i))
    (hEq:∀i x,x∈G∩S i → mapSum F x=v i+A i (f i x))
    (hNorm:∀i,‖A i‖ ≤ C) (hDet:∀i,c*u^D ≤ |LinearMap.det (A i).toLinearMap|):
    ∃Y:ActualGroupAt (μ.map F) b u a B D C c,∀i,∃j:Fin N,Y.ν i=ν j:=by
  let P:=Measure.pi (fun _:Fin b=>μ)
  let H:=mapSum (n:=b) F
  let g:Measure (EVec n):=(P.restrict G).map H
  let e:Measure (EVec n):=(P.restrict Gᶜ).map H
  have hH:Measurable H:=mapSum_measurable F hF
  refine ⟨⟨g,e,inferInstance,inferInstance,?_,?_,N,fun _=>1,fun _=>zero_le_one,?_,
    ν,hProb,A,v,hNorm,hDet,?_⟩,?_⟩
  · rw[←mapSum_map_power μ F hF]
    dsimp[g,e,P,H]
    rw[←Measure.map_add _ _ (mapSum_measurable F hF),
      Measure.restrict_add_restrict_compl hG]
  · dsimp[e]
    rw[Measure.real,Measure.map_apply hH MeasurableSet.univ,preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hBad
  · simpa using hN
  · apply Measure.le_iff.mpr
    intro T hT
    unfold g
    rw[Measure.map_apply hH hT,Measure.restrict_apply (hH hT)]
    have hsub:H⁻¹'T∩G⊆⋃i:Fin N,H⁻¹'T∩G∩S i:=by
      intro x hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hCover hx.2)
      exact mem_iUnion.mpr ⟨i,hx,hi⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    rw[tsum_fintype]
    simp only[groupedPositiveSum,ENNReal.ofReal_one,one_smul]
    rw[Measure.finsetSum_apply _ _]
    apply Finset.sum_le_sum
    intro i _
    have hs:H⁻¹'T∩G∩S i⊆(fun x=>v i+A i (f i x))⁻¹'T:=by
      intro x hx
      have hh:=hEq i x ⟨hx.1.2,hx.2⟩
      change v i+A i (f i x)∈T
      rw[←hh]
      exact hx.1.1
    refine (measure_mono hs).trans_eq ?_
    unfold affineMeasure
    rw[hLaw,Measure.map_map (by fun_prop) (hf i)]
    exact (Measure.map_apply (by fun_prop) hT).symm

  · intro i
    exact ⟨i,rfl⟩

end
end R545.Actual
