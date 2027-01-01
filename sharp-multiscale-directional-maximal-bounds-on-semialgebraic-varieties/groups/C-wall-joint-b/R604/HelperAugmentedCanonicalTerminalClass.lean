module
public import R604.HelperAugmentedCanonicalFamily
public import R604.HelperAugmentedComparisonErrorClass
public import R604.ActualComparisonError
public import R604.ActualSamplingMassMeasurable

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- The canonical sample family at the terminal level has the actual
tie-sensitive expected original error. The majorant is explicitly
measurable; no measurability assumption on selected comparison operators. -/
theorem actual_augmented_canonical_terminal_majorant_class (m n s q:ℕ):
    ∃N L P0:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→(hΨ:JointPsiUnitSupport Ψ)→jointPsiDerivativeClass Ψ L M→∀{E r:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell m (n+1) (s+q) E α)(Q:ℕ[X])(src:PreparedCanonicalMarkerSource P Q)
      (f:AmbientL2 (n+1))(hf:f≠0),
      let μ:=actualSpectralProbability f
      let ν:=Measure.pi (fun _:Fin r=>μ)
      ∃T:(Fin r→Ambient (n+1))→ℝ≥0∞,
        Measurable T∧
        (∀R,(∫⁻x,((canonicalAugmentedTotalFamily src Ψ hΨ R).errMaxRat Finset.univ f x)^2∂volume)≤T R)∧
        (∫⁻R,T R∂ν)≤C*(ENNReal.ofReal (M+1))^P0*(ENNReal.ofReal (samplingAnalyticBudget m (n+1) (s+q) P.b Q E))^N*
          ENNReal.ofReal ‖f‖^2*(Fintype.card α:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹:=by
  obtain ⟨N,L,P0,C,hC,H⟩:=actualAugmentedComparisonFamily_error_square_class n s q (s*(n+1)) 1
  refine ⟨N,L,P0,C,hC,?_⟩
  intro Ψ M hM hΨ hMD E r α _ P Q src f hf
  dsimp only
  let μ:=actualSpectralProbability f
  letI:IsProbabilityMeasure μ:=actualSpectralProbability_isProbability f hf
  let ν:=Measure.pi (fun _:Fin r=>μ)
  let U:=fun R:Fin r→Ambient (n+1)=>∑z:α,μ (actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))
  let A:=C*(ENNReal.ofReal (M+1))^P0*(ENNReal.ofReal (samplingAnalyticBudget m (n+1) (s+q) P.b Q E))^N*ENNReal.ofReal ‖f‖^2
  have hU:Measurable U:=Finset.measurable_sum _ (fun z _=>actualSampleBadMass_measurable (P.D z) (P.hac z) (P.ht z) μ)
  let T:=fun R=>A*U R
  refine ⟨T,measurable_const.mul hU,?_,?_⟩
  · intro R
    let F:=canonicalAugmentedTotalFamily src Ψ hΨ R
    have hEq:(∑z:α,ENNReal.ofReal ‖F.proj z f‖^2)=U R*ENNReal.ofReal ‖f‖^2:=by
      unfold U
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z hz
      unfold ActualAugmentedComparisonFamily.proj
      rw [actualSpectralProbability_projection_energy f hf,(canonical_augmented_total_budget src Ψ hΨ R).2.2 z]
    apply (H Ψ M hM hΨ hMD F (canonical_augmented_total_budget src Ψ hΨ R).1 Finset.univ f).trans_eq
    rw [hEq,(canonical_augmented_total_budget src Ψ hΨ R).2.1]
    unfold T A
    ac_rfl
  · have hM:=actualSampling_total_bad_mass (r:=r) (Finset.univ:Finset α) P.a P.c P.t P.D
      (fun z _=>P.hac z) (fun z _=>P.ht z) μ
    rw [Finset.card_univ] at hM
    unfold T
    rw [lintegral_const_mul _ hU]
    exact (mul_le_mul' (le_refl A) hM).trans_eq (by unfold A;ac_rfl)

end
end R604
