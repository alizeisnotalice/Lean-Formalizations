module
public import R604.ActualPhysicalMarkerComparison
public import R604.ActualSamplingChoice

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2000000

theorem groupMaximal_square_operatorNorm {n s:ℕ}{α:Type*}(E:Finset α)(v:α→Fin s→Ambient (n+1))
    (f:AmbientL2 (n+1))(hf:f≠0):
    (∫⁻x,(groupMaximal E v f x)^2∂volume)≤
      (strongOperatorNorm 2 (groupMaximal E v))^2*ENNReal.ofReal ‖f‖^2:=by
  have hLp:MemLp (fun x=>f x) 2 volume:=Lp.memLp f
  have hN:eLpNorm (fun x=>f x) 2 volume=ENNReal.ofReal ‖f‖:=by
    rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  have hn:eLpNorm (fun x=>f x) 2 volume≠0:=by rw [hN];exact (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hf)).ne'
  have H:eLpNorm (groupMaximal E v f) 2 volume/eLpNorm (fun x=>f x) 2 volume≤
      strongOperatorNorm 2 (groupMaximal E v):=
    le_iSup_of_le _ (le_iSup_of_le hLp (le_iSup_of_le hn le_rfl))
  have H':eLpNorm (groupMaximal E v f) 2 volume≤
      strongOperatorNorm 2 (groupMaximal E v)*eLpNorm (fun x=>f x) 2 volume:=by
    have HH:=mul_le_mul' H (le_refl (eLpNorm (fun x=>f x) 2 volume))
    rwa [ENNReal.div_mul_cancel hn hLp.eLpNorm_lt_top.ne] at HH
  have Hsq:=pow_le_pow_left' H' 2
  rw [eLpNorm_ENN_two_power (groupMaximalL2_aemeasurable E v f),hN,mul_pow] at Hsq
  rwa [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one] at Hsq

/-- Exact averaging step in the original sampling proposition:
the sum on the right is the genuine strong operator norm squared
of each actual finite group, not an arbitrary assigned bound.
The exceptional samples only need be null. The error expectation
is the actual spectral probability, with the strict tie-safe
1/(r+1) factor rather than a selected deterministic sample. -/
theorem actual_sampling_norm_expectation (n s d K:ℕ):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{α β:Type*}[DecidableEq β]{r:ℕ}
      (E:Finset α)(a c t:α→ℝ)(D:∀z,Fin s→FiberChainData (n+1) (a z) (c z))
      (hac:∀z∈E,a z<c z)(ht:∀z∈E,t z∈Ioo (a z) (c z))
      (f:AmbientL2 (n+1))(hf:f≠0)(B:ℝ)(hB:1≤B)
      (F:(Fin r→Ambient (n+1))→ActualComparisonFamily (n+1) s d K α (fun z i=>chainExtended (D z i) 0 (t z)))
      (g:(Fin r→Ambient (n+1))→α→β)
      (hFB:∀ᵐR∂Measure.pi (fun _=>actualSpectralProbability f),(F R).B≤B)
      (hBad:∀ᵐR∂Measure.pi (fun _=>actualSpectralProbability f),∀z∈E,
        (F R).bad z=actualFiberMarkBad (D z) (t z) (actualSampleRadius (D z) (t z) R)),
      (∫⁻x,(smoothGroupMaxRat E (fun z i=>chainExtended (D z i) 0 (t z)) f x)^2∂volume)≤
        C*(ENNReal.ofReal B)^M*(
        (∫⁻R:Fin r→Ambient (n+1),∑a∈E.image (g R),
          (strongOperatorNorm 2 (groupMaximal (comparisonGroup (g R) E a) (F R).w))^2
          ∂Measure.pi (fun _=>actualSpectralProbability f))+
        (E.card:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹)*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨M,C,hC,H⟩:=actualComparisonFamily_descent n s d K
  refine ⟨M,C,hC,?_⟩
  intro α β _ r E a c t D hac ht f hf B hB F g hFB hBad
  let μ:=actualSpectralProbability f
  letI:IsProbabilityMeasure μ:=actualSpectralProbability_isProbability f hf
  let ν:=Measure.pi (fun _:Fin r=>μ)
  let U:ℝ≥0∞:=ENNReal.ofReal ‖f‖^2
  let A:ℝ≥0∞:=C*(ENNReal.ofReal B)^M
  let J:=fun R:Fin r→Ambient (n+1)=>∑a∈E.image (g R),
    (strongOperatorNorm 2 (groupMaximal (comparisonGroup (g R) E a) (F R).w))^2
  let L:=fun R:Fin r→Ambient (n+1)=>∑z∈E,μ (actualFiberMarkBad (D z) (t z) (actualSampleRadius (D z) (t z) R))
  have hL:Measurable L:=by unfold L;exact Finset.measurable_sum _ (fun z hz=>actualSampleBadMass_measurable (D z) (hac z hz) (ht z hz) μ)
  let Left:ℝ≥0∞:=∫⁻x,(smoothGroupMaxRat E (fun z i=>chainExtended (D z i) 0 (t z)) f x)^2∂volume
  have hPt:∀ᵐR∂ν,Left≤A*((J R+L R)*U):=by
    filter_upwards [hFB,hBad] with R hB' hBad'
    have H':=H (F R) E (g R) f
    have hComp: (∑a∈E.image (g R),∫⁻x,(groupMaximal (comparisonGroup (g R) E a) (F R).w f x)^2∂volume)≤J R*U:=by
      unfold J U
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun a ha=>groupMaximal_square_operatorNorm _ _ f hf)
    have hErr:∑z∈E,ENNReal.ofReal ‖(F R).proj z f‖^2=L R*U:=by
      unfold L U
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z hz
      unfold ActualComparisonFamily.proj
      rw [actualSpectralProbability_projection_energy f hf,hBad' z hz]
    apply H'.trans
    rw [hErr,add_mul]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hB') _)) (add_le_add hComp le_rfl)
  have hA:A≠⊤:=by unfold A;finiteness
  have hU:U≠⊤:=by unfold U;finiteness
  have hConst:(∫⁻_:Fin r→Ambient (n+1),Left∂ν)=Left:=by simp [ν]
  change Left≤A*((∫⁻R,J R∂ν)+(E.card:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹)*U
  rw [←hConst]
  apply (lintegral_mono_ae hPt).trans
  rw [lintegral_const_mul' _ _ hA,lintegral_mul_const' _ _ hU,lintegral_add_right _ hL]
  have hI:(∫⁻R,L R∂ν)≤(E.card:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹:=actualSampling_total_bad_mass E a c t D hac ht μ
  exact (mul_le_mul' le_rfl (mul_le_mul' (add_le_add le_rfl hI) le_rfl)).trans_eq (by unfold A U J ν μ;ac_rfl)

end
end R604
