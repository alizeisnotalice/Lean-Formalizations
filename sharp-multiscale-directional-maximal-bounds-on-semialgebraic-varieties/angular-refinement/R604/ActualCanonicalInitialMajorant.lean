module
public import R604.ActualTwoDimensionalGeneralInitial
public import R604.ActualDyadicDifferenceMajorant

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- A fixed constant majorant for the true canonical level of size
one, using its bounded actual group roster and all-real curve bound. -/
theorem actual_canonical_initial_majorant (n s:ℕ):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{E:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell 1 (n+1) s E α)(Q:ℕ[X])(src:PreparedCanonicalMarkerSource P Q)
      (f:AmbientL2 (n+1))(hf:f≠0),
      ∀ᵐR:Fin 1→Ambient (n+1)∂Measure.pi (fun _=>actualSpectralProbability f),
        (∫⁻x,((src.totalFamily R).maxRat Finset.univ f x)^2∂volume)≤
          C*(ENNReal.ofReal (samplingAnalyticBudget 1 (n+1) s P.b Q E))^M*
          (((dyadicCurveCostPoly (n+1) s P.b).eval E:ℕ):ℝ≥0∞)*
          (((canonicalSampleGroupCountPoly 1 (n+1) s 1 P.b).eval E:ℕ):ℝ≥0∞)*
          (ENNReal.ofReal (Real.log (2+(Fintype.card α:ℝ))))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨M,C,hC,H⟩:=actual_twoDimensional_general_initial n s (s*(n+1)) 1
  refine ⟨M,C,hC,?_⟩
  intro E α _ P Q src f hf
  filter_upwards [actual_canonical_sample_geometry_ae (r:=1) P Q src f hf] with R hGeo
  obtain ⟨g,hCount,hG⟩:=hGeo
  let F:=src.totalFamily R
  let D:ℕ:=(namedSamplingCarrierPoly 1 (n+1) s P.b).eval E
  have hGeo':∀a∈Finset.univ.image g,∃U:Set (Ambient 1),∃V:Ambient 1→Fin (s*(n+1))→Ambient (n+1),
    GroupCarrier D 1 U V∧∀z∈comparisonGroup g Finset.univ a,P.y z∈U∧V (P.y z)=F.w z:=by
    intro a ha
    obtain ⟨U,V,hU,hV⟩:=hG a ha
    exact ⟨U,V,hU,fun z hz=>hV z (Finset.mem_filter.mp hz).2⟩
  apply (H F Finset.univ g D P.y hGeo' f).trans
  rw [(canonical_total_family_budget src R).1,Finset.card_univ]
  unfold dyadicCurveCostPoly
  rw [Polynomial.eval_comp]
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (by exact_mod_cast hCount)) le_rfl) le_rfl

end
end R604
