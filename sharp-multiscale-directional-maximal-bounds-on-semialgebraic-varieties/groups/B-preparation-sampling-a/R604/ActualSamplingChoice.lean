module
public import R604.ActualSamplingDescent

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

theorem actualSampling_good_choice {α:Type*} {n s r:ℕ} (E:Finset α)
    (a c t:α→ℝ) (D:∀z,Fin s→FiberChainData n (a z) (c z))
    (hac:∀z,a z<c z) (ht:∀z∈E,t z∈Ioo (a z) (c z))
    (f:AmbientL2 n) (hf:f≠0):
    ∃R:Fin r→Ambient n,
      (∀z∈E,∃e∈actualSampleMarkerSet (D z) R,
        0 < |e-t z|∧ |e-t z|=actualSampleRadius (D z) (t z) R∧
        |e-t z|≤markerDistance (a z) (c z) (t z)∧
        ∀u∈actualSampleMarkerSet (D z) R,|e-t z|≤|u-t z|)∧
      (∑z∈E,ENNReal.ofReal ‖actualFrequencyProjection n
        (actualFiberMarkBad (D z) (t z) (actualSampleRadius (D z) (t z) R))
        (actualFiberMarkBad_measurable (D z) (hac z) _ _) f‖^2)≤
        2*(E.card:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹*ENNReal.ofReal ‖f‖^2:=by
  classical
  let μ:=actualSpectralProbability f
  letI:IsProbabilityMeasure μ:=actualSpectralProbability_isProbability f hf
  let ν:=Measure.pi (fun _:Fin r=>μ)
  let M:=fun R:Fin r→Ambient n=>∑z∈E,μ (actualFiberMarkBad (D z) (t z) (actualSampleRadius (D z) (t z) R))
  let A:ℝ≥0∞:=(E.card:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹
  have hGood:∀ᵐR∂ν,∀z∈E,∃e∈actualSampleMarkerSet (D z) R,
        0 < |e-t z|∧ |e-t z|=actualSampleRadius (D z) (t z) R∧
        |e-t z|≤markerDistance (a z) (c z) (t z)∧
        ∀u∈actualSampleMarkerSet (D z) R,|e-t z|≤|u-t z|:=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z hz=>actualSample_nearest_ae (D z) (hac z) (ht z hz) f hf)
  have hI:(∫⁻ R,M R∂ν)≤A:=actualSampling_total_bad_mass E a c t D (fun z _=>hac z) ht μ
  have hEx:∃R:Fin r→Ambient n,
      (∀z∈E,∃e∈actualSampleMarkerSet (D z) R,
        0 < |e-t z|∧ |e-t z|=actualSampleRadius (D z) (t z) R∧
        |e-t z|≤markerDistance (a z) (c z) (t z)∧
        ∀u∈actualSampleMarkerSet (D z) R,|e-t z|≤|u-t z|)∧M R≤2*A:=by
    by_cases hE:E.Nonempty
    · by_contra hNo
      have hLow:∀ᵐR∂ν,2*A≤M R:=by
        filter_upwards [hGood] with R hR
        exact le_of_not_ge (fun h=>hNo ⟨R,hR,h⟩)
      have hC:(∫⁻R,2*A∂ν)=2*A:=by simp [ν]
      have hA:0<A:=by
        unfold A
        exact ENNReal.mul_pos (by exact_mod_cast hE.card_pos.ne') (by simp)
      have hAfin:A≠⊤:=by dsimp [A];finiteness
      have hlt:A<2*A:=by
        calc A=1*A:=(one_mul A).symm
             _<2*A:=by simpa only [mul_comm] using ENNReal.mul_lt_mul_right hA.ne' hAfin (show (1:ℝ≥0∞)<2 by norm_num)
      exact hlt.not_ge (hC.symm.trans_le ((lintegral_mono_ae hLow).trans hI))
    · have h0:E=∅:=Finset.not_nonempty_iff_eq_empty.mp hE
      exact ⟨fun _=>0,by simp [h0],by simp [M,h0]⟩
  obtain ⟨R,hR,hMass⟩:=hEx
  refine ⟨R,hR,?_⟩
  classical
  rw [Finset.sum_congr rfl (fun z hz=>actualSpectralProbability_projection_energy f hf _ _)]
  rw [←Finset.sum_mul]
  exact (mul_le_mul' hMass le_rfl).trans_eq (by dsimp [A];ac_rfl)

end
end R604
