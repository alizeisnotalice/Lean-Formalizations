module
public import R604.ActualComparisonTelescope

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

theorem comparisonDifferenceMax_partition_square {n s d K:ℕ}{α β:Type*}[DecidableEq β]
    {v:α→Fin s→Ambient n}(F G:ActualComparisonFamily n s d K α v)
    (g:α→β)(E:Finset α)(f:AmbientL2 n)(x:Ambient n):
    (comparisonDifferenceMax F G E f x)^2≤
      ∑a∈E.image g,(comparisonDifferenceMax F G (comparisonGroup g E a) f x)^2:=by
  unfold comparisonDifferenceMax
  simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  have ha:g z∈E.image g:=Finset.mem_image_of_mem g hz
  have hza:z∈comparisonGroup g E (g z):=Finset.mem_filter.mpr ⟨hz,rfl⟩
  let V:=fun a=> (comparisonDifferenceMax F G (comparisonGroup g E a) f x)^2
  apply LE.le.trans (b:=V (g z))
  · unfold V comparisonDifferenceMax
    simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
    exact le_iSup_of_le z (le_iSup_of_le hza (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  · simpa [V,comparisonDifferenceMax,ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)] using
      Finset.single_le_sum (f:=V) (fun _ _=>zero_le) ha

/-- Square summation over the actual partition, with one shared
physical frequency set for each group and the spectral probability
of that same frequency set. -/
theorem actual_conflict_partition_energy (n s d K:ℕ):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{α β γ:Type*}[DecidableEq β]{v:α→Fin s→Ambient (n+1)}
      (F G:ActualComparisonFamily (n+1) s d K α v)(E:Finset α)(g:α→β)(c:β→γ)
      (D:∀a,PreparedCurveLabels (n+1) d α (comparisonGroup g E a) F.w)
      (D':∀a,PreparedCurveLabels (n+1) d α (comparisonGroup g E a) G.w)
      (f:AmbientL2 (n+1))(hf:f≠0)(S:γ→Set (Ambient (n+1)))(hS:∀a,MeasurableSet (S a))
      (p:γ→ℝ≥0∞)(hP:∀a,actualSpectralProbability f (S a)≤p a)
      (hF:∀z∈E,F.bad z⊆S (c (g z)))(hG:∀z∈E,G.bad z⊆S (c (g z))),
      (∫⁻x,(comparisonDifferenceMax F G E f x)^2∂volume)≤
        C*(ENNReal.ofReal (max F.B G.B))^M*ENNReal.ofReal ‖f‖^2*
         ∑a∈E.image g,p (c a)*(ENNReal.ofReal (Real.log (2+(comparisonGroup g E a).card)))^2:=by
  obtain ⟨M,C,hC,H⟩:=actual_conflict_group_difference_probability n s d d K K
  refine ⟨M,C,hC,?_⟩
  intro α β γ _ v F G E g c D D' f hf S hS p hP hF hG
  apply (lintegral_mono (comparisonDifferenceMax_partition_square F G g E f)).trans
  rw [lintegral_finsetSum' _ (fun a _=>((comparisonDifferenceMax_measurable F G (comparisonGroup g E a) f).pow_const 2).aemeasurable)]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hf':∀z∈comparisonGroup g E a,F.bad z⊆S (c a):=by
    intro z hz
    have h:=Finset.mem_filter.mp hz
    simpa [h.2] using hF z h.1
  have hg':∀z∈comparisonGroup g E a,G.bad z⊆S (c a):=by
    intro z hz
    have h:=Finset.mem_filter.mp hz
    simpa [h.2] using hG z h.1
  apply (H F G (comparisonGroup g E a) (D a) (D' a) f hf (S (c a)) (hS (c a)) hf' hg').trans
  apply (mul_le_mul' (mul_le_mul' le_rfl (hP (c a))) le_rfl).trans_eq
  ac_rfl

end
end R604
