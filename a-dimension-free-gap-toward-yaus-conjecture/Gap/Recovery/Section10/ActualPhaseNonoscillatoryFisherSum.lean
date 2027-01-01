module
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryEnergy
public import Gap.Recovery.Section10.ActualPhaseAmplitudeIntrinsic

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

/-- Full retained weighted nonoscillatory Fisher bracket, using exact
ψ support, actual intrinsic energy and the common normalized occupancy. -/
theorem nonoscFisher_sum (hj:j∈Finset.Icc 2 J)(hK:0<K)
    (hTU:∀i∈P.indices,2*T≤(P.Q i).U)
    (hNorm:(graphClipNorm (p k) (I k).pair (r.s k)
      (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4)
    {N:ℝ}(hN:0≤N)(hC:0≤C)
    (hRatio:∀i∈P.indices,∀t∈Ioc 0 T,
      (∀ᵐx∂round (I k).dim,|nonoscRatio (P:=P) i t x|≤N)∧
      (∀ᵐx∂round (I k).dim,P.sec10Psi i t x=0→nonoscRatio (P:=P) i t x=0)):
    let v:=c j*(1/4:ℝ)^4
    let W:=3*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,
       ENNReal.ofReal (currentFisher (I k).A (S.nonoscD₀ i t) (P.Q i).weight x)∂weighted (I k).ρ)≤
       ENNReal.ofReal ((2/v)*(10*C)+(2*N^2/v)*(W*4)):=by
  intro v W
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let A:=(I k).A
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hv:0<v:=mul_pos (hc j) (by norm_num)
  let X i t:=∫⁻x,ENNReal.ofReal ⟪A x (S.nonoscGradient i t x), S.nonoscGradient i t x⟫_ℝ∂τ
  let Y i t:=∫⁻x in P.phaseSupportBand i t,
    ENNReal.ofReal ⟪A x (gradS (P.list.f i) x),gradS (P.list.f i) x⟫_ℝ∂τ
  let a:=2/v
  let b:=2*N^2/v
  have ha:0≤a:=by unfold a;positivity
  have hb:0≤b:=by unfold b;positivity
  have hAm:Measurable (fun q:ℝ×Amb n=>A q.2):=(I k).pair.2.1.continuous.measurable.comp measurable_snd
  have hX(i:ℕ)(hi:i∈P.indices):Measurable (X i):=
    (((continuous_fst.clm_apply continuous_snd).measurable.comp (hAm.prodMk (S.nonoscGradient_measurable i hi))).inner
      (S.nonoscGradient_measurable i hi)).ennreal_ofReal.lintegral_prod_right'
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>ENNReal.ofReal a*X i t+ENNReal.ofReal b*Y i t) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    obtain ⟨hRat,hZero⟩:=hRatio i hi t ht
    have hRow:=S.nonoscFisher_row hj hK i hi ht hN hRat hZero
    have hWM:∀x,0≤(P.Q i).weight x:=fun x=>((P.Q i).weight_bounded (r.scale_pos k).le).1 x
    have hPSD:= (I k).pair.2.2.1.2.2.2.1
    have hPos:∀ᵐx∂τ,0≤currentFisher A (S.nonoscD₀ i t) (P.Q i).weight x:=
      hPSD.mono fun x hx=>div_nonneg (hx.2.2.1 _) (hWM x)
    have hQ₀ (g:Amb n→Amb n):∀ᵐx∂τ,0≤⟪A x (g x),g x⟫_ℝ:=hPSD.mono fun _ hx=>hx.2.2.1 _
    have hdm:=((S.nonoscMarker_jet i hi ht).2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
    have hdf:MemLp (gradS (P.list.f i)) 2 τ:=memLp_roundSupport (I k).pair.2.2.1.2.1 (contDiff_gradS (P.list.f_smooth i)).continuous
    have hIdm:=weak_stress_energy_integrable (I k).pair hdm
    have hIdf:=weak_stress_energy_integrable (I k).pair hdf
    let E:=nonoscSupport (P:=P) i t
    have hEsub:E⊆P.phaseSupportBand i t:=by
      intro x hx
      have hA:=(activationEnlargement_support hK hx).1
      have he:(P.ctx i t x) 0=r.a k x/amplitudeLevel i:=rfl
      exact ⟨by rw [←he];exact ⟨hA.1.le,hA.2.le⟩,(P.sec10Psi_support hj hK i hi t x hx).1⟩
    have hRow':(∫x,currentFisher A (S.nonoscD₀ i t) (P.Q i).weight x∂τ)≤
      a*(∫x in E,⟪A x (S.nonoscGradient i t x),S.nonoscGradient i t x⟫_ℝ∂τ)+
      b*(∫x in E,⟪A x (gradS (P.list.f i) x),gradS (P.list.f i) x⟫_ℝ∂τ):=hRow.2
    rw [←ofReal_integral_eq_lintegral_ofReal hRow.1 hPos]
    apply (ENNReal.ofReal_le_ofReal hRow').trans
    rw [ENNReal.ofReal_add (mul_nonneg ha (integral_nonneg_of_ae (ae_restrict_of_ae (hQ₀ _))))
      (mul_nonneg hb (integral_nonneg_of_ae (ae_restrict_of_ae (hQ₀ _)))),ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb,
      ofReal_integral_eq_lintegral_ofReal hIdm.restrict (ae_restrict_of_ae (hQ₀ _)),
      ofReal_integral_eq_lintegral_ofReal hIdf.restrict (ae_restrict_of_ae (hQ₀ _))]
    exact add_le_add (mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl))
      (mul_le_mul' le_rfl (lintegral_mono' (Measure.restrict_mono hEsub le_rfl) le_rfl))
  · rw [recoveryBracket_add _ _ _ (F:=fun i t=>ENNReal.ofReal a*X i t) (G:=fun i t=>ENNReal.ofReal b*Y i t)
      (fun i hi=>(hX i hi).const_mul _),recoveryBracket_const_mul _ _ _ hX]
    have hYm(i:ℕ)(hi:i∈P.indices):Measurable (Y i):=by
      let U:ℝ×Amb n→ℝ≥0∞:=fun q=>ENNReal.ofReal ⟪A q.2 (gradS (P.list.f i) q.2),gradS (P.list.f i) q.2⟫_ℝ
      have hU:Measurable U:=(((continuous_fst.clm_apply continuous_snd).measurable.comp
        (hAm.prodMk ((contDiff_gradS (P.list.f_smooth i)).continuous.measurable.comp measurable_snd))).inner
          ((contDiff_gradS (P.list.f_smooth i)).continuous.measurable.comp measurable_snd)).ennreal_ofReal
      have hE:MeasurableSet {q:ℝ×Amb n|q.2∈P.phaseSupportBand i q.1}:=by
        have hV:Measurable (fun q:ℝ×Amb n=>(P.Q i).scale q.1 q.2):=(P.Q i).scale_joint_measurable (r.scale_pos k).le
        exact (measurableSet_Icc.preimage (((r.smooth k).2.1.continuous.measurable.div_const _).comp measurable_snd)).inter
          ((measurableSet_Icc (a:=(1/8:ℝ)*r.s k) (b:=16*r.s k)).preimage hV)
      have hI:Measurable (fun t:ℝ=>∫⁻x,{q:ℝ×Amb n|q.2∈P.phaseSupportBand i q.1}.indicator U (t,x)∂τ):=(hU.indicator hE).lintegral_prod_right'
      have he:Y i=(fun t=>∫⁻x,{q:ℝ×Amb n|q.2∈P.phaseSupportBand i q.1}.indicator U (t,x)∂τ):=by
        funext t
        change (∫⁻x in P.phaseSupportBand i t,U (t,x)∂τ)=_

        rw [←lintegral_indicator (P.phaseSupportBand_measurable i t)]
        rfl
      rw [he];exact hI
    rw [recoveryBracket_const_mul _ _ _ hYm]
    apply le_trans (add_le_add (mul_le_mul' le_rfl S.nonosc_intrinsic_budget)
      (mul_le_mul' le_rfl (P.phase_amplitude_intrinsic_occupied hTU hNorm)))
    rw [show (10:ℝ≥0∞)=ENNReal.ofReal (10:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤10),
      ←ENNReal.ofReal_mul ha,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul hb,
      ←ENNReal.ofReal_add (by positivity) (by positivity)]

end ActualPhaseP18Data
end YauGap.Recovery
