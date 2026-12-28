module
public import R545.ActualMapProduct
public import R545.ActualBlockTaylor

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

/-- An actual good-set cover may overlap. Its positive output domination
is enough, so no spurious disjointness of the covering balls is needed. -/
theorem actual_map_group_receiver {d n b N:ℕ}
    (μ:Measure (EVec d))[IsProbabilityMeasure μ](F:EVec d→EVec n) (hF:Measurable F)
    (G:Set (Fin b→EVec d)) (hG:MeasurableSet G)
    {u a B D C c:ℝ}
    (hBad:((Measure.pi (fun _:Fin b=>μ)) Gᶜ).toReal≤C*u^a)
    (hN:(N:ℝ)≤C*u^(-B))
    (S:Fin N→Set (Fin b→EVec d)) (hCover:G⊆⋃i,S i)
    (ν:Fin N→Measure (EVec n)) (hProb:∀i,IsProbabilityMeasure (ν i))
    (A:Fin N→EVec n→L[ℝ]EVec n) (v:Fin N→EVec n)
    (f:Fin N→(Fin b→EVec d)→EVec n)
    (hf:∀i,Measurable (f i)) (hLaw:∀i,ν i=(Measure.pi (fun _:Fin b=>μ)).map (f i))
    (hEq:∀i x,x∈G∩S i→mapSum F x=v i+A i (f i x))
    (hNorm:∀i,‖A i‖≤C) (hDet:∀i,c*u^D≤|LinearMap.det (A i).toLinearMap|):
    Nonempty (ActualGroupAt (μ.map F) b u a B D C c):=by
  let P:=Measure.pi (fun _:Fin b=>μ)
  let H:=mapSum (n:=b) F
  let g:Measure (EVec n):=(P.restrict G).map H
  let e:Measure (EVec n):=(P.restrict Gᶜ).map H
  have hH:Measurable H:=mapSum_measurable F hF
  refine ⟨⟨g,e,inferInstance,inferInstance,?_,?_,N,fun _=>1,fun _=>zero_le_one,?_,
    ν,hProb,A,v,hNorm,hDet,?_⟩⟩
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

/-- Actual net cardinal scaling suitable for grouped convolution boxes. -/
theorem actual_compact_net_count {d:ℕ}(K:Set (EVec d)) (hK:IsCompact K)
    (z:EVec d){R r:ℝ}(hR:0<R) (hKbound:K⊆ball z R) (hr:0<r) (hr1:r≤1):
    ∃P:Finset (EVec d),(↑P:Set (EVec d))⊆K ∧ K⊆⋃x∈P,ball x r ∧
      (P.card:ℝ)≤((4*R+9)/r)^d:=by
  obtain ⟨P,hP,hSep,hCover⟩:=actual_finite_net K hK.totallyBounded hr
  let m:ℕ:=⌈R/r⌉₊+1
  have hm₁:R≤(m:ℝ)*r:=by
    apply (div_le_iff₀ hr).mp
    exact (Nat.le_ceil _).trans (by dsimp[m];push_cast;linarith)
  have hm₂:(m:ℝ)≤R/r+2:=by
    dsimp[m];push_cast;linarith[Nat.ceil_lt_add_one (show 0≤R/r by positivity)]
  have he:P.filter (fun y=>z∈ball y ((m:ℝ)*r))=P:=by
    apply Finset.filter_true_of_mem
    intro y hy
    rw[mem_ball,dist_comm]
    exact ((show dist y z<R from hKbound (hP hy))).trans_le hm₁
  have h:=actual_net_overlap hr P hSep m z
  rw[he] at h
  refine ⟨P,hP,hCover,(show (P.card:ℝ)≤((4*m+1:ℕ):ℝ)^d by exact_mod_cast h).trans ?_⟩
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  apply (le_div_iff₀ hr).mpr
  have hh:=mul_le_mul_of_nonneg_right hm₂ hr.le
  have heq:(R/r+2)*r=R+2*r:=by field_simp[hr.ne']<;>ring
  rw[heq] at hh
  nlinarith

end
end R545.Actual
