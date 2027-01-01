module
public import R604.ActualSamplingPhysicalProbability

@[expose] public section
namespace R604
open Set MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal InnerProductSpace
noncomputable section

theorem actualFiberMarkers_finite_ae {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (hac:a<c):
    ∀ᵐξ:Ambient n∂volume,(actualFiberMarkers D ξ).Finite:=by
  have hRoots:∀ᵐξ:Ambient n∂volume,∀i:Fin s,∀j≤(D i).b,
    (chainZeroSet a c (fun t=>⟪ξ,chainExtended (D i) j t⟫_ℝ)).encard≤((D i).b-j:ℕ):=by
    apply ae_all_iff.mpr
    intro i
    obtain ⟨V,hV⟩:=chainExtended_last (D i)
    have hVne:V≠0:=by
      intro h0
      have hp:=chainExtended_pivot (D i) hac (D i).b le_rfl (t:=a) ⟨le_rfl,hac.le⟩
      rw [hV a,h0] at hp
      have H:|(D i).sign (D i).b|=1:=(D i).sign_unit (D i).b le_rfl
      have hS:(D i).sign (D i).b=0:=hp.symm
      simp [hS] at H
    exact fiber_vector_zero_count (D i).b (chainExtended (D i)) (D i).w hVne (fun t _=>hV t)
      (D i).weight_pos (fun j hj t ht=>chainExtended_derivative (D i) hac j hj ht)
  filter_upwards [hRoots] with ξ hξ
  let S:=⋃i:Fin s,⋃j:Fin ((D i).b+1), chainZeroSet a c (fun t=>⟪ξ,chainExtended (D i) j.val t⟫_ℝ)
  have hS:S.Finite:=Set.finite_iUnion (fun i=>Set.finite_iUnion (fun j=>finite_of_encard_le_coe (hξ i j.val (by omega))))
  apply hS.subset
  intro t ht
  obtain ⟨hT,i,j,hj,hz⟩:=ht
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨j,by have H:=hj.trans (min_le_left _ _);omega⟩,hT,hz⟩⟩

theorem actualFiberMarkers_avoid_ae {n s:ℕ} {a c t:ℝ} (D:Fin s→FiberChainData n a c) (hac:a<c)
    (ht:t∈Ioo a c):∀ᵐξ:Ambient n∂volume,t∉actualFiberMarkers D ξ:=by
  have H:∀ᵐξ:Ambient n∂volume,∀i:Fin s,∀j:Fin ((D i).b+1),⟪ξ,chainExtended (D i) j.val t⟫_ℝ≠0:=by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    have hne:chainExtended (D i) j.val t≠0:=by
      intro h
      have hp:=chainExtended_pivot (D i) hac j.val (by omega) (Ioo_subset_Icc_self ht)
      rw [h] at hp
      have H:|(D i).sign j.val|=1:=(D i).sign_unit j.val (by omega)
      have hS:(D i).sign j.val=0:=hp.symm
      simp [hS] at H
    apply ae_iff.mpr
    simpa only [not_ne_iff] using actual_hyperplane_null _ hne
  filter_upwards [H] with ξ h
  rintro ⟨_,i,j,hj,hz⟩
  exact h i ⟨j,by have H:=hj.trans (min_le_left _ _);omega⟩ hz

theorem actualSpectralProbability_ac {n:ℕ} (f:AmbientL2 n):actualSpectralProbability f ≪ volume:=by
  unfold actualSpectralProbability
  exact smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

theorem actualSampleMarker_good_ae {n s r:ℕ} {a c t:ℝ} (D:Fin s→FiberChainData n a c) (hac:a<c)
    (ht:t∈Ioo a c) (f:AmbientL2 n) (hf:f≠0):
    ∀ᵐR:Fin r→Ambient n ∂Measure.pi (fun _=>actualSpectralProbability f),
      ∀i:Fin r,(actualFiberMarkers D (R i)).Finite∧t∉actualFiberMarkers D (R i):=by
  let μ:=actualSpectralProbability f
  letI:IsProbabilityMeasure μ:=actualSpectralProbability_isProbability f hf
  have hμf:∀ᵐξ ∂μ,(actualFiberMarkers D ξ).Finite∧t∉actualFiberMarkers D ξ:=
    (actualSpectralProbability_ac f).ae_le ((actualFiberMarkers_finite_ae D hac).and (actualFiberMarkers_avoid_ae D hac ht))
  -- The finite-coordinate product gives each exact marginal.
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun _:Fin r=>μ) i).quasiMeasurePreserving.ae hμf

end
end R604
