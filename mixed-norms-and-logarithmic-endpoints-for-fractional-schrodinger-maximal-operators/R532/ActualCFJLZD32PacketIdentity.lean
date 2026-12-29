module
public import R532.ActualCFJLZD32TubeData

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff SchwartzMap FourierTransform

def d32Cutoff:R532.Decoupling.LinePacket:=
  (HasCompactSupport.of_support_subset_isCompact isCompact_Icc cfjlzTubeCutoff_support).toSchwartzMap cfjlzTubeCutoff_smooth

@[simp] theorem d32Cutoff_apply (s:ℝ):d32Cutoff s=cfjlzTubeCutoff s:=rfl

theorem d32Cutoff_compact:HasCompactSupport (d32Cutoff:ℝ→ℂ):=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc cfjlzTubeCutoff_support

theorem d32Cutoff_support:Function.support (d32Cutoff:ℝ→ℂ)⊆Icc (-2) 2:=cfjlzTubeCutoff_support

theorem d32_single_packet_identity (φ:ℝ→ℝ){H:ℝ}(hH:0<H)(ν:ℝ)(j:ℤ)(z:Plane):
    Complex.exp ((↑(R532.Decoupling.tubeTranslation H j*ν):ℂ)*Complex.I)*
    R532.Decoupling.originalSingleWavePacket d32Cutoff φ ν H (R532.Decoupling.tubeTranslation H j)
      (R532.Decoupling.planeChart.symm z)=
    actualPhaseEvolution φ (cfjlzSingleModeFrequency H ν j) (fun _=>1) z:=by
  rw [cfjlzSingleMode_evolution φ _ hH ν j z]
  have hS:Function.support (fun s=>cfjlzFourierMode j s*cfjlzTubePairTest φ (fun _=>1) H ν z s)⊆Ioc (-2:ℝ) 2:=by
    intro s hs
    have hq:cfjlzTubeCutoff s≠0:=fun H=>hs (by simp [cfjlzTubePairTest,H])
    have hq':actualLocalCutoff (s/2)≠0:=fun he=>hq (by simp [cfjlzTubeCutoff,localFrequencyCutoff,he])
    have H:=actualLocalCutoff_support hq'
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  rw [intervalIntegral.integral_eq_integral_of_support_subset hS]
  unfold R532.Decoupling.originalSingleWavePacket
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [R532.Decoupling.planeChart_symm_apply,R532.Decoupling.planePair_zero,R532.Decoupling.planePair_one,d32Cutoff_apply,
    cfjlzFourierMode,cfjlzTubePairTest,mul_one,R532.Decoupling.tubeTranslation,R532.Decoupling.twoPi]
  have hHc:(H:ℂ)≠0:=by exact_mod_cast hH.ne'
  have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have he:Complex.exp ((↑(Real.pi*(j:ℝ)*H/2*ν):ℂ)*Complex.I)*
      Complex.exp ((↑((z.1-Real.pi*(j:ℝ)*H/2)*(ν+s/H)+z.2*φ (ν+s/H)):ℂ)*Complex.I)=
      Complex.exp (-(Complex.I*((Real.pi*(j:ℝ)*s/2:ℝ):ℂ)))*
        Complex.exp (Complex.I*((z.1*(ν+s/H)+z.2*φ (ν+s/H):ℝ):ℂ)):=by
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1
    push_cast
    field_simp [hHc]
    <;> ring
  push_cast
  -- Commute the scalar prefactor past the two exponential factors.
  rw [show (Real.pi:ℂ)*((j:ℤ):ℂ)*(H:ℂ)/2*(ν:ℂ)*Complex.I=
        (↑(Real.pi*(j:ℝ)*H/2*ν):ℂ)*Complex.I by push_cast;ring,
      show (((z.1:ℂ)-(Real.pi:ℂ)*(j:ℂ)*(H:ℂ)/2)*((ν:ℂ)+(s:ℂ)/(H:ℂ))+
        (z.2:ℂ)*(φ (ν+s/H):ℂ))*Complex.I=
        (↑((z.1-Real.pi*(j:ℝ)*H/2)*(ν+s/H)+z.2*φ (ν+s/H)):ℂ)*Complex.I by push_cast;ring]
  rw [show Complex.exp ((↑(Real.pi*(j:ℝ)*H/2*ν):ℂ)*Complex.I)*
       ((2*(Real.pi:ℂ)*(H:ℂ))⁻¹*(Complex.exp ((↑((z.1-Real.pi*(j:ℝ)*H/2)*(ν+s/H)+z.2*φ (ν+s/H)):ℂ)*Complex.I)*cfjlzTubeCutoff s))=
       (2*(Real.pi:ℂ)*(H:ℂ))⁻¹*(Complex.exp ((↑(Real.pi*(j:ℝ)*H/2*ν):ℂ)*Complex.I)*
        Complex.exp ((↑((z.1-Real.pi*(j:ℝ)*H/2)*(ν+s/H)+z.2*φ (ν+s/H)):ℂ)*Complex.I))*cfjlzTubeCutoff s by ring,he]
  push_cast
  ring

theorem d32_group_packet_identity (T:BetaFrequencyTree)(h:ℝ→ℂ)(φ:ℝ→ℝ)(hφM:Measurable φ)
    (hf:ContDiffOn ℝ ∞ φ R532.Decoupling.phaseDomain)(Ω:R532.Decoupling.LinePacket)
    (K R:ℝ)(hH:8≤T.H)(hK:0<K)
    (hΩ:Function.support ((𝓕 Ω:R532.Decoupling.LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (i:R532.Decoupling.TubeIndex)(hi:d32Valid T i)(z:Plane):
    R532.Decoupling.actualGroupedPhysical d32Cutoff Ω φ hf
      (R532.Decoupling.literalTubeFreq T.decouplingTree i) T.H K R (by linarith) hK
      d32Cutoff_support hΩ (d32J T (K^2/T.H) i) (d32Coef T h i)
      (R532.Decoupling.planeChart.symm z)=
    Ω (z.2/K^2)*actualPhaseEvolution φ
      (cfjlzTubeFrequency T h (K^2/T.H) (d32Key T i) i.2) (fun _=>1) z:=by
  have hν:|T.freq (d32Key T i)|≤2:=by
    have H: T.freq (d32Key T i)∈Ico (-2:ℝ) 2:=
      ((T.freq_range_exact _).mp ⟨d32Key T i,hi.2,rfl⟩).1
    exact abs_le.mpr ⟨H.1,H.2.le⟩
  rw [d32Freq_eq T i hi,R532.Decoupling.actualGroupedPhysical_apply _ _ _ _ _ _ _ _ hH hK hν _ _ _ _ _]
  rw [cfjlzTube_grouped_evolution T h _ _ _ φ hφM _ continuous_const]
  unfold R532.Decoupling.originalWindowedWavePacket R532.Decoupling.originalGroupedWavePacket d32J d32Coef R532.Decoupling.phaseAdjustedCoeff
  simp only [R532.Decoupling.planeChart_symm_apply,R532.Decoupling.planePair_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_assoc,←R532.Decoupling.planeChart_symm_apply,d32_single_packet_identity φ T.H_pos]

end R532.CFJLZSelection
