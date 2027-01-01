module

public import Gap.Recovery.Section10.ActualRetainedMarkerJets

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- P20 for the actual second marker and actual bounded graph-resolvent J.
The constant precedes all input dimensions, retained rows and marker δ,
while the fixed resolvent scale σ and J budget M can enter the constant. -/
theorem selected_retained_marker_multiplier
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K)
    {a:ℝ}(ha:0<a){χ:ℝ→ℝ}(hχ:ContDiff ℝ 2 χ)(hχC:HasCompactSupport χ)
    (hχB:∀y,χ y∈Icc 0 1)(hχ₀:∀y≤a,χ y=0)
    {σ M:ℝ}(hσ:0<σ)(hM:0≤M):
    ∃ C≥0,∀(I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (Iwide:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T)(ht₁:t≤1)
      (W:Lp ℝ 2 (weighted (I k).ρ))(hW:W=ᵐ[weighted (I k).ρ] P.sec10w i t)
      {δ:ℝ}(hδ:δ∈Ioc 0 1)(G:Lp ℝ 2 (weighted (I k).ρ))
      (hG:∀ᵐy∂weighted (I k).ρ,G y∈Icc 0 M)
      {Y:Amb (I k).dim→Amb (I k).dim}(hY:ContDiff ℝ ∞ Y)
      (hTan:∀x,‖x‖=Real.sqrt (I k).dim→⟪Y x,x⟫_ℝ=0),
      let n:=(I k).dim
      let F:=(weightedGraphShift (zero_lt_two.trans_le (I k).dim_ge) (p k)
        (I k).pair.1.continuous (mul_pos hδ.1 (r.scale_pos k))).symm W
      let Z:=(weightedGraphShift (zero_lt_two.trans_le (I k).dim_ge) (p k)
        (I k).pair.1.continuous (mul_pos hσ (r.scale_pos k))).symm G
      (∫x,(χ (roundH2Value F x))^2*‖roundH2Gradient Z x‖^2*‖Y x‖^2∂round n)≤
        C*roundFieldCost n t Y:=by
  obtain ⟨H,hH,hHeat⟩:=selected_retained_marker_heat_jets L j hj c hc hK
  obtain ⟨A,hA,hMult⟩:=actual_marker_resolvent_multiplier ha hχ hχC hχB hχ₀
  have hβ:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let C:=3*(2*M*(M/σ)*(((a^2)⁻¹*(2*H))/(1-Real.exp (-1)))+
          8*M^2*((A^2*(4*H))/(1-Real.exp (-1))+1))
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro I B r p Nmin J k T α hJ P Iwide i hi t ht ht₁ W hW δ hδ G hG Y hY hTan n F Z
  let _ : IsProbabilityMeasure (weighted (I k).ρ):=(I k).pair.2.2.1.1
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  obtain ⟨w,hw,hI,hFB,hCost⟩:=hHeat I r p Nmin hJ P Iwide i hi ht W hW hδ.1
  have hFgrad:∀ᵐx∂round n,positiveHeatPrimitive n t
      (fun y=>‖roundH2Gradient F y‖^2) x≤ENNReal.ofReal (4*H):=
    (round_support n).mono fun x hx=>(hCost x hx).2.2.2.2.1
  have hPsi:=P.sec10Psi_measurable i t
  have hPsiB:∀ᵐy∂round n,P.sec10Psi i t y∈Icc 0 1:=Eventually.of_forall fun y=>activationEnlargement_between K _
  have hρ₀:∀ᵐy∂round n,0≤(I k).ρ y:=(round_support n).mono fun y hy=>((I k).pair.2.2.2 y hy).1.le
  have hFmass:∀ᵐx∂round n,positiveHeatPrimitive n t
      (fun y=>(I k).ρ y*(roundH2Value F y)^2/r.s k) x≤ENNReal.ofReal (2*H):=by
    filter_upwards [round_support n] with x hx
    apply (marker_density_square_heat_bound hn (I k).pair.1.continuous hρ₀ hPsi.aestronglyMeasurable
      hPsiB (Lp.memLp (roundH2Value F)).aestronglyMeasurable hFB (r.scale_pos k) hx).trans
    have hV:=(hCost x hx).2.2.2.2.2 1 (by norm_num)
    rw [one_mul,Real.one_rpow] at hV
    exact hV.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hH,hδ.2,mul_nonneg hH (sub_nonneg.mpr hδ.2)]))
  exact hMult hn (p k) (I k).pair (r.scale_pos k) ht.1 ht₁ hσ hM (by positivity) (by positivity)
    F G hFB hG hFmass hFgrad hY hTan

end YauGap.Recovery
