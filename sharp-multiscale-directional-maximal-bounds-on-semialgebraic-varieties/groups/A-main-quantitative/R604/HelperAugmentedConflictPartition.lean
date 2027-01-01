module
public import R604.HelperAugmentedConflictCurveProbability
public import R604.ActualConflictPartitionEnergy

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem augmentedComparisonDifferenceMax_partition_square {n s q d K:ℕ}{α β:Type*}[DecidableEq β]
    {v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}(F G:ActualAugmentedComparisonFamily n s q d K α v u)
    (g:α→β)(E:Finset α)(f:AmbientL2 n)(x:Ambient n):
    (augmentedComparisonDifferenceMax F G E f x)^2≤
      ∑a∈E.image g,(augmentedComparisonDifferenceMax F G (comparisonGroup g E a) f x)^2:=by
  unfold augmentedComparisonDifferenceMax
  simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  have ha:g z∈E.image g:=Finset.mem_image_of_mem g hz
  have hza:z∈comparisonGroup g E (g z):=Finset.mem_filter.mpr ⟨hz,rfl⟩
  let V:=fun a=> (augmentedComparisonDifferenceMax F G (comparisonGroup g E a) f x)^2
  apply LE.le.trans (b:=V (g z))
  · unfold V augmentedComparisonDifferenceMax
    simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
    exact le_iSup_of_le z (le_iSup_of_le hza (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  · simpa [V,augmentedComparisonDifferenceMax,ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)] using
      Finset.single_le_sum (f:=V) (fun _ _=>zero_le) ha


/-- True polynomial-complexity group curves on each old/new pair,
rather than an assumed analytic chain or uniform norm hypothesis. -/
theorem actual_augmented_conflict_general_partition_energy (n s q d K:ℕ)(Ψ:AmbientPacket s):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{α β γ:Type*}[DecidableEq β]{v:α→Fin s→Ambient (n+1)}{u:α→Fin q→Ambient (n+1)}
      (F G:ActualAugmentedComparisonFamily (n+1) s q d K α v u)(hΨF:F.Ψ=Ψ)(hΨG:G.Ψ=Ψ)(E:Finset α)(g:α→β)(c:β→γ)
      (D:ℕ)(y:α→Ambient 1)
      (hGeo:∀a∈E.image g,∃U₀ U₁:Set (Ambient 1),∃V₀ V₁:Ambient 1→Fin (d+q)→Ambient (n+1),
        GroupCarrier D 1 U₀ V₀∧GroupCarrier D 1 U₁ V₁∧
          ∀z∈comparisonGroup g E a,y z∈U₀∧y z∈U₁∧V₀ (y z)=Fin.addCases (F.w z) (F.signAt z)∧V₁ (y z)=Fin.addCases (G.w z) (G.signAt z))
      (f:AmbientL2 (n+1))(hf:f≠0)(S:γ→Set (Ambient (n+1)))(hS:∀a,MeasurableSet (S a))
      (p:γ→ℝ≥0∞)(hP:∀a,actualSpectralProbability f (S a)≤p a)
      (hF:∀z∈E,F.bad z⊆S (c (g z)))(hG:∀z∈E,G.bad z⊆S (c (g z))),
      (∫⁻x,(augmentedComparisonDifferenceMax F G E f x)^2∂volume)≤
        C*(ENNReal.ofReal (max F.B G.B))^M*(((curveGroupCoverBudgetPoly (n+1) (d+q)).eval D:ℕ):ℝ≥0∞)*
          ENNReal.ofReal ‖f‖^2*
           ∑a∈E.image g,p (c a)*(ENNReal.ofReal (Real.log (2+(comparisonGroup g E a).card)))^2:=by
  obtain ⟨M,C,hC,H⟩:=actual_augmented_conflict_general_curve_difference_probability n s q d d K K Ψ
  refine ⟨M,2*C,by finiteness,?_⟩
  intro α β γ _ v u F G hΨF hΨG E g c D y hGeo f hf S hS p hP hF hG
  apply (lintegral_mono (augmentedComparisonDifferenceMax_partition_square F G g E f)).trans
  rw [lintegral_finsetSum' _ (fun a _=>((augmentedComparisonDifferenceMax_measurable F G (comparisonGroup g E a) f).pow_const 2).aemeasurable)]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨U₀,U₁,V₀,V₁,hC0,hC1,hGeo'⟩:=hGeo a ha
  have hf':∀z∈comparisonGroup g E a,F.bad z⊆S (c a):=by
    intro z hz
    have h:=Finset.mem_filter.mp hz
    simpa [h.2] using hF z h.1
  have hg':∀z∈comparisonGroup g E a,G.bad z⊆S (c a):=by
    intro z hz
    have h:=Finset.mem_filter.mp hz
    simpa [h.2] using hG z h.1
  apply (H F G hΨF hΨG (comparisonGroup g E a) y hC0 hC1 hGeo' f hf (S (c a)) (hS (c a)) hf' hg').trans
  rw [←two_mul]
  apply (mul_le_mul' (mul_le_mul' le_rfl (hP (c a))) le_rfl).trans_eq
  ac_rfl

end
end R604
