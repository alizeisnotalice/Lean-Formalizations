module
public import R604.HelperAugmentedCanonicalSampleGeometry
public import R604.HelperAugmentedDyadicMajorant
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem augmentedMaxRat_partition_square {n s q d K:ℕ}{α β:Type*}[DecidableEq β]
    {v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d K α v u)(g:α→β)(E:Finset α)(f:AmbientL2 n)(x:Ambient n):
    (F.maxRat E f x)^2≤∑a∈E.image g,(F.maxRat (comparisonGroup g E a) f x)^2:=by
  unfold ActualAugmentedComparisonFamily.maxRat
  simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  have ha:g z∈E.image g:=Finset.mem_image_of_mem g hz
  have hza:z∈comparisonGroup g E (g z):=Finset.mem_filter.mpr ⟨hz,rfl⟩
  let V:=fun a=> (F.maxRat (comparisonGroup g E a) f x)^2
  apply LE.le.trans (b:=V (g z))
  · unfold V ActualAugmentedComparisonFamily.maxRat
    simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
    exact le_iSup_of_le z (le_iSup_of_le hza (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  · simpa [V,ActualAugmentedComparisonFamily.maxRat,ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)] using
      Finset.single_le_sum (f:=V) (fun _ _=>zero_le) ha

theorem actual_augmented_twoDimensional_initial (n s q d K:ℕ)(Ψ:AmbientPacket s):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{α β:Type*}[DecidableEq β]{v:α→Fin s→Ambient (n+1)}{u:α→Fin q→Ambient (n+1)}
      (F:ActualAugmentedComparisonFamily (n+1) s q d K α v u)(hΨ:F.Ψ=Ψ)(E:Finset α)(g:α→β)
      (D:ℕ)(y:α→Ambient 1)
      (hGeo:∀a∈E.image g,∃U:Set (Ambient 1),∃V:Ambient 1→Fin (d+q)→Ambient (n+1),
        GroupCarrier D 1 U V∧∀z∈comparisonGroup g E a,y z∈U∧V (y z)=Fin.addCases (F.w z) (F.signAt z))
      (f:AmbientL2 (n+1)),
      (∫⁻x,(F.maxRat E f x)^2∂volume)≤C*(ENNReal.ofReal F.B)^M*(((curveGroupCoverBudgetPoly (n+1) (d+q)).eval D:ℕ):ℝ≥0∞)*
        ((E.image g).card:ℝ≥0∞)*(ENNReal.ofReal (Real.log (2+(E.card:ℝ))))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨M,C,hC,H⟩:=actual_augmented_comparison_curve_bound n s q d K Ψ
  refine ⟨M,C,hC,?_⟩
  intro α β _ v u F hΨ E g D y hGeo f
  apply (lintegral_mono (augmentedMaxRat_partition_square F g E f)).trans
  rw [lintegral_finsetSum _ (fun a _=>(F.maxRat_measurable (comparisonGroup g E a) f).pow_const 2)]
  have Hsum:∀a∈E.image g,(∫⁻x,(F.maxRat (comparisonGroup g E a) f x)^2∂volume)≤
       C*(ENNReal.ofReal F.B)^M*(((curveGroupCoverBudgetPoly (n+1) (d+q)).eval D:ℕ):ℝ≥0∞)*
          (ENNReal.ofReal (Real.log (2+(E.card:ℝ))))^2*ENNReal.ofReal ‖f‖^2:=by
    intro a ha
    obtain ⟨U,V,hU,hV⟩:=hGeo a ha
    apply (H F hΨ (comparisonGroup g E a) y hU hV f).trans
    have hCard:(comparisonGroup g E a).card≤E.card:=Finset.card_filter_le _ _
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left hCard 2))) _)) le_rfl
  apply (Finset.sum_le_sum Hsum).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul];ring

theorem actual_augmented_canonical_initial_majorant (n s q:ℕ)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{E:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell 1 (n+1) (s+q) E α)(Q:ℕ[X])(src:PreparedCanonicalMarkerSource P Q)
      (f:AmbientL2 (n+1))(hf:f≠0),
      ∀ᵐR:Fin 1→Ambient (n+1)∂Measure.pi (fun _=>actualSpectralProbability f),
        (∫⁻x,((canonicalAugmentedTotalFamily src Ψ hΨ R).maxRat Finset.univ f x)^2∂volume)≤
          C*(ENNReal.ofReal (samplingAnalyticBudget 1 (n+1) (s+q) P.b Q E))^M*
          (((augmentedDyadicCurveCostPoly (n+1) s q P.b).eval E:ℕ):ℝ≥0∞)*
          (((augmentedCanonicalSampleGroupCountPoly 1 (n+1) s q 1 P.b).eval E:ℕ):ℝ≥0∞)*
          (ENNReal.ofReal (Real.log (2+(Fintype.card α:ℝ))))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨M,C,hC,H⟩:=actual_augmented_twoDimensional_initial n s q (s*(n+1)) 1 Ψ
  refine ⟨M,C,hC,?_⟩
  intro E α _ P Q src f hf
  filter_upwards [actual_augmented_canonical_sample_geometry_ae (r:=1) P Q src Ψ hΨ f hf] with R hGeo
  obtain ⟨g,hCount,hG⟩:=hGeo
  let F:=canonicalAugmentedTotalFamily src Ψ hΨ R
  let D:ℕ:=(augmentedNamedCarrierPoly 1 (n+1) s q P.b).eval E
  have hGeo':∀a∈Finset.univ.image g,∃U:Set (Ambient 1),∃V:Ambient 1→Fin (s*(n+1)+q)→Ambient (n+1),
    GroupCarrier D 1 U V∧∀z∈comparisonGroup g Finset.univ a,P.y z∈U∧V (P.y z)=Fin.addCases (F.w z) (F.signAt z):=by
    intro a ha
    obtain ⟨U,V,hU,hV⟩:=hG a ha
    exact ⟨U,V,hU,fun z hz=>hV z (Finset.mem_filter.mp hz).2⟩
  apply (H F (canonical_augmented_total_budget src Ψ hΨ R).1 Finset.univ g D P.y hGeo' f).trans
  rw [(canonical_augmented_total_budget src Ψ hΨ R).2.1,Finset.card_univ]
  unfold augmentedDyadicCurveCostPoly
  rw [Polynomial.eval_comp]
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (by exact_mod_cast hCount)) le_rfl) le_rfl

end
end R604
