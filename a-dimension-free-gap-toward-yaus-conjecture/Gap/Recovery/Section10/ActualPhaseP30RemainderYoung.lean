module
public import Gap.Recovery.Section10.ActualPhaseP30RowTelescope
public import Gap.Recovery.ActualPhaseLocalizedIntrinsicComplete
public import Gap.Recovery.ActualPhaseLocalizedSupportComplete
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)
set_option maxHeartbeats 1600000 in
theorem phaseLocalized_remainder_young {φ₀ φ₁:ℝ→ℝ}(hφ₀:Measurable φ₀)(hφ₀B:∀v,|φ₀ v|≤1)
    (hφ₁:ContDiff ℝ ∞ φ₁){ℓ:ℝ}(hℓ:0<ℓ){ε:ℝ}(hε:0<ε)(h:ℝ):
    let τ:=weighted (I k).ρ
    let v i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ₀ hφ₀B h i t)
    phaseRowEnergyBracket (P:=P) hφ₀ hφ₀B (S.localizedHD φ₁ ℓ) h≤
      ENNReal.ofReal (ε/2)*recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,
        ENNReal.ofReal ⟪(I k).A x (S.localizedHD φ₁ ℓ i t x),S.localizedHD φ₁ ℓ i t x⟫_ℝ∂τ)+
      ENNReal.ofReal (9/(2*ε))*recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,
        ENNReal.ofReal (S.second.enlargedValue i t x*⟪(I k).A x (v i t x),v i t x⟫_ℝ)∂τ):=by
  intro τ v
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let a:=ENNReal.ofReal (ε/2);let b:=ENNReal.ofReal (9/(2*ε))
  let D i t x:=ENNReal.ofReal ⟪(I k).A x (S.localizedHD φ₁ ℓ i t x),S.localizedHD φ₁ ℓ i t x⟫_ℝ
  let E i t x:=ENNReal.ofReal (S.second.enlargedValue i t x*⟪(I k).A x (v i t x),v i t x⟫_ℝ)
  have hD(i:ℕ)(hi:i∈P.indices):Measurable (Function.uncurry (D i)):=by
    have hu:=S.localizedHD_borel hφ₁ ℓ i hi
    have hAp:Continuous (fun z:End (I k).dim×Amb (I k).dim=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
    exact ((hAp.measurable.comp (((I k).pair.2.1.continuous.measurable.comp measurable_snd).prodMk hu)).inner hu).ennreal_ofReal
  unfold phaseRowEnergyBracket
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>a*(∫⁻x,D i t x∂τ)+b*(∫⁻x,E i t x∂τ)) ?_).trans_eq ?_
  · intro i hi
    filter_upwards [] with t
    let u:=S.localizedHD φ₁ ℓ i t
    have hu:MemLp u 2 τ:=(((S.localizedH_jet hφ₁ hℓ i hi t).2.1).smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
    have hv:MemLp (v i t:Amb (I k).dim→Amb (I k).dim) 2 τ:=((Lp.memLp (v i t)).smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
    have hVm:Measurable (S.second.enlargedValue i t):=Measurable.of_uncurry_left (S.second.enlarged_value_measurable i hi)
    have hV:∀ᵐx∂τ,S.second.enlargedValue i t x∈Icc (0:ℝ) 2:=Eventually.of_forall (S.localizedV_bound i hi t)
    have hs:=phase_localized_stress_pair_young (I k).pair hu hv hVm hV (S.localizedH_support hφ₁ hℓ i hi t) hε
    have hs':|phaseRowPair (P:=P) hφ₀ hφ₀B (S.localizedHD φ₁ ℓ) h i t|≤
        ε/2*(∫ x,⟪(I k).A x (u x),u x⟫_ℝ∂τ)+9/(2*ε)*(∫ x,S.second.enlargedValue i t x*⟪(I k).A x (v i t x),v i t x⟫_ℝ∂τ):=by
      unfold phaseRowPair
      have he:9/(2*ε)=(9/ε)/2:=by ring
      rw [he]
      linarith only [hs]
    have hPos:= (I k).pair.2.2.1.2.2.2.1
    have hD₀:∀ᵐx∂τ,0≤⟪(I k).A x (u x),u x⟫_ℝ:=hPos.mono fun _ hx=>hx.2.2.1 _
    have hE₀:∀ᵐx∂τ,0≤S.second.enlargedValue i t x*⟪(I k).A x (v i t x),v i t x⟫_ℝ:=hPos.mono fun x hx=>mul_nonneg (S.localizedV_bound i hi t x).1 (hx.2.2.1 _)
    have hEi:Integrable (fun x=>S.second.enlargedValue i t x*⟪(I k).A x (v i t x),v i t x⟫_ℝ) τ:=
      (weak_stress_energy_integrable (I k).pair hv).bdd_mul hVm.aestronglyMeasurable
        (c:=2) (hV.mono fun _ hx=>by rw [Real.norm_of_nonneg hx.1];exact hx.2)
    refine (ENNReal.ofReal_le_ofReal hs').trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (integral_nonneg_of_ae hD₀)) (mul_nonneg (by positivity) (integral_nonneg_of_ae hE₀)),
      ENNReal.ofReal_mul (by positivity:0≤ε/2),ENNReal.ofReal_mul (by positivity:0≤9/(2*ε)),
      ofReal_integral_eq_lintegral_ofReal (weak_stress_energy_integrable (I k).pair hu) hD₀,
      ofReal_integral_eq_lintegral_ofReal hEi hE₀]
  · unfold recoveryBracket
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hm:Measurable (fun t=>∫⁻x,D i t x∂τ):=(hD i hi).lintegral_prod_right'
    have ha:Measurable (fun t=>a*∫⁻x,D i t x∂τ):=measurable_const.mul hm
    rw [lintegral_add_left ha (fun t=>b*∫⁻x,E i t x∂τ),
      lintegral_const_mul a hm,lintegral_const_mul' b (fun t=>∫⁻x,E i t x∂τ) ENNReal.ofReal_ne_top,mul_add]
    change _=a*(P.list.weight i*∫⁻t,∫⁻x,D i t x∂τ∂logTime T)+b*(P.list.weight i*∫⁻t,∫⁻x,E i t x∂τ∂logTime T)
    congr 1 <;> ac_rfl
end ActualPhaseP18Data
end YauGap.Recovery
