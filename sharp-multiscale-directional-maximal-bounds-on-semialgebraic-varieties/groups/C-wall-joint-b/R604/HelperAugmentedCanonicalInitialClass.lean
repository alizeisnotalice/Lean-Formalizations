module
public import R604.HelperAugmentedCanonicalSampleGeometry
public import R604.HelperAugmentedCanonicalInitial
public import R604.HelperAugmentedCurveComparisonClass
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_augmented_twoDimensional_initial_class (n s q d K:ℕ):
    ∃N L P0:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→jointPsiDerivativeClass Ψ L M→∀{α β:Type*}[DecidableEq β]{v:α→Fin s→Ambient (n+1)}{u:α→Fin q→Ambient (n+1)}
      (F:ActualAugmentedComparisonFamily (n+1) s q d K α v u)(hΨ:F.Ψ=Ψ)(E:Finset α)(g:α→β)
      (D:ℕ)(y:α→Ambient 1)
      (hGeo:∀a∈E.image g,∃U:Set (Ambient 1),∃V:Ambient 1→Fin (d+q)→Ambient (n+1),
        GroupCarrier D 1 U V∧∀z∈comparisonGroup g E a,y z∈U∧V (y z)=Fin.addCases (F.w z) (F.signAt z))
      (f:AmbientL2 (n+1)),
      (∫⁻x,(F.maxRat E f x)^2∂volume)≤C*(ENNReal.ofReal (M+1))^P0*(ENNReal.ofReal F.B)^N*(((curveGroupCoverBudgetPoly (n+1) (d+q)).eval D:ℕ):ℝ≥0∞)*
        ((E.image g).card:ℝ≥0∞)*(ENNReal.ofReal (Real.log (2+(E.card:ℝ))))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨N,L,P0,C,hC,H⟩:=actual_augmented_comparison_curve_bound_class n s q d K
  refine ⟨N,L,P0,C,hC,?_⟩
  intro Ψ M hM hMD α β _ v u F hΨ E g D y hGeo f
  apply (lintegral_mono (augmentedMaxRat_partition_square F g E f)).trans
  rw [lintegral_finsetSum _ (fun a _=>(F.maxRat_measurable (comparisonGroup g E a) f).pow_const 2)]
  have Hsum:∀a∈E.image g,(∫⁻x,(F.maxRat (comparisonGroup g E a) f x)^2∂volume)≤
       C*(ENNReal.ofReal (M+1))^P0*(ENNReal.ofReal F.B)^N*(((curveGroupCoverBudgetPoly (n+1) (d+q)).eval D:ℕ):ℝ≥0∞)*
          (ENNReal.ofReal (Real.log (2+(E.card:ℝ))))^2*ENNReal.ofReal ‖f‖^2:=by
    intro a ha
    obtain ⟨U,V,hU,hV⟩:=hGeo a ha
    apply (H Ψ M hM hMD F hΨ (comparisonGroup g E a) y hU hV f).trans
    have hCard:(comparisonGroup g E a).card≤E.card:=Finset.card_filter_le _ _
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left hCard 2))) _)) le_rfl
  apply (Finset.sum_le_sum Hsum).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul];ring

theorem actual_augmented_canonical_initial_majorant_class (n s q:ℕ):
    ∃N L P0:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→(hΨ:JointPsiUnitSupport Ψ)→jointPsiDerivativeClass Ψ L M→∀{E:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell 1 (n+1) (s+q) E α)(Q:ℕ[X])(src:PreparedCanonicalMarkerSource P Q)
      (f:AmbientL2 (n+1))(hf:f≠0),
      ∀ᵐR:Fin 1→Ambient (n+1)∂Measure.pi (fun _=>actualSpectralProbability f),
        (∫⁻x,((canonicalAugmentedTotalFamily src Ψ hΨ R).maxRat Finset.univ f x)^2∂volume)≤
          C*(ENNReal.ofReal (M+1))^P0*(ENNReal.ofReal (samplingAnalyticBudget 1 (n+1) (s+q) P.b Q E))^N*
          (((augmentedDyadicCurveCostPoly (n+1) s q P.b).eval E:ℕ):ℝ≥0∞)*
          (((augmentedCanonicalSampleGroupCountPoly 1 (n+1) s q 1 P.b).eval E:ℕ):ℝ≥0∞)*
          (ENNReal.ofReal (Real.log (2+(Fintype.card α:ℝ))))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨N,L,P0,C,hC,H⟩:=actual_augmented_twoDimensional_initial_class n s q (s*(n+1)) 1
  refine ⟨N,L,P0,C,hC,?_⟩
  intro Ψ M hM hΨ hMD E α _ P Q src f hf
  filter_upwards [actual_augmented_canonical_sample_geometry_ae (r:=1) P Q src Ψ hΨ f hf] with R hGeo
  obtain ⟨g,hCount,hG⟩:=hGeo
  let F:=canonicalAugmentedTotalFamily src Ψ hΨ R
  let D:ℕ:=(augmentedNamedCarrierPoly 1 (n+1) s q P.b).eval E
  have hGeo':∀a∈Finset.univ.image g,∃U:Set (Ambient 1),∃V:Ambient 1→Fin (s*(n+1)+q)→Ambient (n+1),
    GroupCarrier D 1 U V∧∀z∈comparisonGroup g Finset.univ a,P.y z∈U∧V (P.y z)=Fin.addCases (F.w z) (F.signAt z):=by
    intro a ha
    obtain ⟨U,V,hU,hV⟩:=hG a ha
    exact ⟨U,V,hU,fun z hz=>hV z (Finset.mem_filter.mp hz).2⟩
  apply (H Ψ M hM hMD F (canonical_augmented_total_budget src Ψ hΨ R).1 Finset.univ g D P.y hGeo' f).trans
  rw [(canonical_augmented_total_budget src Ψ hΨ R).2.1,Finset.card_univ]
  unfold augmentedDyadicCurveCostPoly
  rw [Polynomial.eval_comp]
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (by exact_mod_cast hCount)) le_rfl) le_rfl

end
end R604
