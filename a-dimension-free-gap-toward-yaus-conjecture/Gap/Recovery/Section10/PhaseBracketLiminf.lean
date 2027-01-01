module
public import Gap.Recovery.Section10.PhaseBracketFatou
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Endpoint
open scoped ENNReal Topology

theorem phase_recoveryBracket_liminf (indices:Finset ℕ)(weight:ℕ→ℝ≥0∞)(T:ℝ)
    {F:ℕ→ℕ→ℝ→ℝ≥0∞}{G:ℕ→ℝ→ℝ≥0∞}
    (hF:∀m i,Measurable (F m i))
    (hG:∀i∈indices,∀ᵐt∂logTime T,G i t≤liminf (fun m=>F m i t) atTop)
    {C:ℝ≥0∞}(hB:∀m,recoveryBracket indices weight T (F m)≤C):
    recoveryBracket indices weight T G≤C:=by
  let J m (z:ℕ×ℝ):=F m z.1 z.2
  have hJ(m:ℕ):Measurable (J m):=measurable_from_prod_countable_right (hF m)
  let H(z:ℕ×ℝ):=liminf (fun m=>J m z) atTop
  have hH:Measurable H:=Measurable.liminf hJ
  have hF₀:recoveryBracket indices weight T G≤recoveryBracket indices weight T (fun i t=>H (i,t)):=by
    apply recoveryBracket_mono_ae
    intro i hi
    filter_upwards [hG i hi] with t ht
    exact ht
  rw [←phaseBracketTimeLaw_lintegral _ _ _ hH] at hF₀
  refine hF₀.trans ((lintegral_liminf_le hJ).trans ?_)
  have hlim:∀m,(∫⁻z,J m z∂phaseBracketTimeLaw indices weight T)≤C:=fun m=>
    (phaseBracketTimeLaw_lintegral _ _ _ (hJ m)).trans_le (hB m)
  apply liminf_le_of_le
  · exact isBoundedUnder_of_eventually_ge (Eventually.of_forall (f:=atTop) fun m:ℕ=>
      (show (⊥:ℝ≥0∞)≤(∫⁻z,J m z∂phaseBracketTimeLaw indices weight T) from bot_le))
  · intro a ha
    obtain ⟨m,hm⟩:=ha.exists
    exact hm.trans (hlim m)
end YauGap.Recovery
