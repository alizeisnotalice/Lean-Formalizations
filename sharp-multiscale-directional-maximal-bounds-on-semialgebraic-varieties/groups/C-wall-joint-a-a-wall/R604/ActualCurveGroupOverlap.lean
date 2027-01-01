module
public import R604.ActualNestedProjection

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
noncomputable section

theorem curveBadSet_mono {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c)
    {u v U V:ℝ} (h:Ioo u v⊆Ioo U V):curveBadSet D u v⊆curveBadSet D U V:=by
  intro ξ hξ
  obtain ⟨i,j,hj,t,ht,hz⟩:=mem_iUnion.mp hξ
  exact mem_iUnion.mpr ⟨i,j,hj,t,h ht,hz⟩

theorem curveBadSet_empty {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (u:ℝ):
    curveBadSet D u u=∅:=by
  ext ξ
  simp [curveBadSet,fiberFrequencyBad]

theorem actual_curve_group_overlap {α:Type*} {n s m:ℕ} {a c:ℝ}
    (D:Fin s→FiberChainData n a c) (hac:a<c) (hm:∀i,(D i).b<m)
    (I:Finset α) (u v:α→ℝ)
    (hSub:∀i∈I,Ioo (u i) (v i)⊆Ioo a c)
    (hDisj:∀i∈I,∀j∈I,i≠j→Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j)))
    (f:AmbientL2 n):
    ∑i∈I,‖actualFrequencyProjection n (curveBadSet D (u i) (v i)) (curveBadSet_measurable D hac _ _) f‖^2≤
      (s:ℝ)*m^2*‖f‖^2:=by
  classical
  have hEach:∀ᵐξ:Ambient n∂volume,∀k:Fin s,
    actualFrequencyMultiplicity I (fun i=>fiberFrequencyBad (D k).b (chainExtended (D k)) (u i) (v i)) ξ≤m^2:=by
    apply ae_all_iff.mpr
    intro k
    obtain ⟨V,hV⟩:=chainExtended_last (D k)
    have hVne:V≠0:=by
      intro h0
      have hp:=chainExtended_pivot (D k) hac (D k).b le_rfl (t:=a) ⟨le_rfl,hac.le⟩
      rw [hV a,h0] at hp
      have H:|(D k).sign (D k).b|=1:=(D k).sign_unit (D k).b le_rfl
      have hS:(D k).sign (D k).b=0:=hp.symm
      simp [hS] at H
    filter_upwards [fiber_vector_zero_count (D k).b (chainExtended (D k)) (D k).w hVne
      (fun t _=>hV t) (D k).weight_pos (fun j hj t ht=>chainExtended_derivative (D k) hac j hj ht)] with ξ hRoots
    exact (chain_interval_overlap_point I u v (D k).b (chainExtended (D k)) hSub hDisj ξ hRoots).trans
      (Nat.pow_le_pow_left (by have h:=hm k;omega) _)
  apply actual_projection_square_overlap n I (fun i=>curveBadSet D (u i) (v i)) (fun _=>curveBadSet_measurable D hac _ _) (by positivity)
  filter_upwards [hEach] with ξ hx
  have H:actualFrequencyMultiplicity I (fun i=>curveBadSet D (u i) (v i)) ξ≤s*m^2:=by
    unfold actualFrequencyMultiplicity
    let F:=fun k:Fin s=>I.filter (fun i=>ξ∈fiberFrequencyBad (D k).b (chainExtended (D k)) (u i) (v i))
    have hSubset:I.filter (fun i=>ξ∈curveBadSet D (u i) (v i))⊆Finset.univ.biUnion F:=by
      intro i hi
      obtain ⟨hi,hi'⟩:=Finset.mem_filter.mp hi
      obtain ⟨k,hk⟩:=mem_iUnion.mp hi'
      exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hi,hk⟩⟩
    calc
      _≤(Finset.univ.biUnion F).card:=Finset.card_le_card hSubset
      _≤∑k:Fin s,(F k).card:=Finset.card_biUnion_le
      _≤∑k:Fin s,m^2:=Finset.sum_le_sum (fun k _=>hx k)
      _=_:=by simp [nsmul_eq_mul]
  exact_mod_cast H

end
end R604
