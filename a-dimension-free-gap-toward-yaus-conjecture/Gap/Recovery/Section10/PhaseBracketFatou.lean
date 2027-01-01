module
public import Gap.Recovery.RecoveryBracket

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Endpoint
open scoped ENNReal Topology

def phaseBracketTimeLaw (indices:Finset ℕ)(weight:ℕ→ℝ≥0∞)(T:ℝ):Measure (ℕ×ℝ):=
  ∑i∈indices,weight i • Measure.map (fun t=>(i,t)) (logTime T)

theorem phaseBracketTimeLaw_lintegral (indices:Finset ℕ)(weight:ℕ→ℝ≥0∞)(T:ℝ)
    {F:ℕ×ℝ→ℝ≥0∞}(hF:Measurable F):
    (∫⁻z,F z∂phaseBracketTimeLaw indices weight T)=
      recoveryBracket indices weight T (fun i t=>F (i,t)):=by
  rw [phaseBracketTimeLaw,lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i hi
  have hm:Measurable (fun t:ℝ=>(i,t)):=measurable_const.prodMk measurable_id
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hF hm]

theorem phase_recoveryBracket_fatou (indices:Finset ℕ)(weight:ℕ→ℝ≥0∞)(T:ℝ)
    {F:ℕ→ℕ→ℝ→ℝ≥0∞}{G:ℕ→ℝ→ℝ≥0∞}
    (hF:∀m i,Measurable (F m i))
    (hG:∀i∈indices,∀ᵐt∂logTime T,Tendsto (fun m=>F m i t) atTop (𝓝 (G i t)))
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
    exact (ht.liminf_eq).ge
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
