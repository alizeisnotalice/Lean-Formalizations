module
public import Gap.Recovery.Section10.ActualPhaseP30RowTelescope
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
set_option maxHeartbeats 1300000 in
theorem phaseRowEnergy_approx {φ₀ φ₁:ℝ→ℝ}(hφ₀:Measurable φ₀)(hφ₀B:∀v,|φ₀ v|≤1)
    (hφ₁:ContDiff ℝ ∞ φ₁){ℓ h:ℝ}(hℓ:0<ℓ)(hh:0≤h):
    phaseRowEnergyBracket (P:=P) hφ₀ hφ₀B (S.second.displacementMarkerGradient φ₁) h≤
      phaseRowEnergyBracket (P:=P) hφ₀ hφ₀B (S.localizedHD φ₁ ℓ) h+
      recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
        |⟪(I k).A x (S.second.displacementMarkerGradient φ₁ i t x-S.localizedHD φ₁ ℓ i t x),
            roundH2Gradient (phaseScaledGraph (P:=P) hφ₀ hφ₀B h i t) x⟫_ℝ|∂weighted (I k).ρ):=by
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let u:=S.second.displacementMarkerGradient φ₁
  let w:=S.localizedHD φ₁ ℓ
  let v i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ₀ hφ₀B h i t)
  let A i t:=ENNReal.ofReal |phaseRowPair (P:=P) hφ₀ hφ₀B w h i t|
  let B i t:=∫⁻x,ENNReal.ofReal |⟪(I k).A x (u i t x-w i t x),v i t x⟫_ℝ|∂τ
  unfold phaseRowEnergyBracket
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>A i t+B i t) ?_).trans_eq ?_
  · intro i hi
    filter_upwards [] with t
    have hu:MemLp (u i t) 2 τ:=((S.second.displacementMarker_jet hφ₁ i hi t).2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
    have hw:MemLp (w i t) 2 τ:=((S.localizedH_jet hφ₁ hℓ i hi t).2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
    have hv:MemLp (v i t:Amb (I k).dim→Amb (I k).dim) 2 τ:=((Lp.memLp (v i t)).smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
    have hI:=phaseWeakStress_pair_integrable (I k).pair hu hv
    have hJ:=phaseWeakStress_pair_integrable (I k).pair hw hv
    have hE:phaseRowPair (P:=P) hφ₀ hφ₀B u h i t-phaseRowPair (P:=P) hφ₀ hφ₀B w h i t=
      ∫x,⟪(I k).A x (u i t x-w i t x),v i t x⟫_ℝ∂τ:=by
      unfold phaseRowPair
      change (∫x,⟪(I k).A x (u i t x),v i t x⟫_ℝ∂τ)-(∫x,⟪(I k).A x (w i t x),v i t x⟫_ℝ∂τ)=_
      rw [←integral_sub hI hJ]
      congr 1;funext x;rw [map_sub,inner_sub_left]
    have hDiff:=phaseWeakStress_pair_integrable (I k).pair (hu.sub hw) hv
    change Integrable (fun x=>⟪(I k).A x (u i t x-w i t x),v i t x⟫_ℝ) τ at hDiff
    have hΔ:ENNReal.ofReal |phaseRowPair (P:=P) hφ₀ hφ₀B u h i t-phaseRowPair (P:=P) hφ₀ hφ₀B w h i t|≤B i t:=by
      rw [hE]
      unfold B
      exact (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans_eq
        (ofReal_integral_eq_lintegral_ofReal hDiff.abs (Eventually.of_forall fun _=>abs_nonneg _))
    let U:=phaseRowPair (P:=P) hφ₀ hφ₀B u h i t
    let W:=phaseRowPair (P:=P) hφ₀ hφ₀B w h i t
    have hTriangle:|U|≤|W|+|U-W|:=by
      have hh:=abs_add_le W (U-W)
      rw [show W+(U-W)=U by ring] at hh
      exact hh
    refine (ENNReal.ofReal_le_ofReal hTriangle).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact add_le_add le_rfl hΔ
  · unfold recoveryBracket
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hAE:=phaseRowPair_aemeasurable (P:=P) hφ₀ hφ₀B w h hh i (S.localizedHD_borel hφ₁ ℓ i hi)
    have hA:AEMeasurable (A i) (logTime T):=continuous_abs.measurable.ennreal_ofReal.comp_aemeasurable hAE
    rw [lintegral_add_left' hA (B i),mul_add]
end ActualPhaseP18Data
end YauGap.Recovery
