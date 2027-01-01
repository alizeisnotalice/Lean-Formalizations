module
public import Gap.Recovery.ActualPhaseSumCutoffHeat
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000

/-- True reciprocal physical multiplier, on the unscaled global majorant;
the normalization is handled homogeneously downstream. -/
theorem selected_phase_majorant_cutoff
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ C₀≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(hδ₁:δ≤1)(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T)
      (Y:Amb (I k).dim→ℝ)(hY:ContDiff ℝ ∞ Y),
      let n:=(I k).dim
      let M:=recoverySelectedMajorant I r p k
      let a:=smoothGraphMap n ⟨r.a k,(r.smooth k).2.1⟩
      let ζ:=(1/2:ℝ) • (roundH2Value (S.second.domain i t)+P.sec10w i t)
      let E:=∫x,t⁻¹*Y x^2+‖gradS Y x‖^2∂round n
      (∫x,(ζ x)^2*‖roundH2Gradient M x‖^2/(roundH2Value M x)^2*Y x^2∂round n)≤C₀*E ∧
      (∫x,(ζ x)^2*‖roundH2Gradient a x‖^2/(roundH2Value M x)^2*Y x^2∂round n)≤C₀*E:=by
  obtain ⟨H,hH,hHeat⟩:=selected_phase_sum_cutoff_heat L j hj c hc hK
  let β:=1-Real.exp (-1)
  let C₀:=18*H/β+80*(5*H/β+1)
  have hβ:0<β:=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨C₀,by dsimp [C₀];positivity,?_⟩
  intro I B r p Nmin J k T α hJ P IN δ C hδ hδ₁ S i hi t ht Y hY n M a ζ E
  obtain ⟨hw,hζ,hζB,hFB,hMass,hGrad,hDw,hDF⟩:=hHeat I r p Nmin hJ P IN hδ₁ S i hi ht
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let b:=smoothGraphMap n ⟨r.b k,(r.smooth k).2.2.1⟩
  let c₂:=smoothGraphMap n ⟨r.c₂ k,(r.smooth k).2.2.2⟩
  have hab:=roundGraph_X_next_of_smooth (p k) (I k).pair (r.s k)
    (r.smooth k).2.1 (r.smooth k).2.2.1 (fun y hy=>(r.chain k y hy).2.1)
  have hbc:=roundGraph_X_next_of_smooth (p k) (I k).pair (r.s k)
    (r.smooth k).2.2.1 (r.smooth k).2.2.2 (fun y hy=>(r.chain k y hy).2.2)
  obtain ⟨A,hA⟩:=norm_ae_bounded_round (I k).pair.2.2.1.2.1 (r.smooth k).2.1.continuous.continuousOn
  obtain ⟨D,hD⟩:=norm_ae_bounded_round (I k).pair.2.2.1.2.1 (r.smooth k).2.2.1.continuous.continuousOn
  obtain ⟨F,hF⟩:=norm_ae_bounded_round (I k).pair.2.2.1.2.1 (r.smooth k).2.2.2.continuous.continuousOn
  let N:=max 0 (max A (max D F))
  have hN:0≤N:=le_max_left _ _
  have ha:∀ᵐx∂weighted (I k).ρ,|weightedH2Value (p k) a x|≤N:=by
    filter_upwards [hA,weightedH2Value_smooth_ae (p k) (r.smooth k).2.1] with x hx hy
    change weightedH2Value (p k) a x=r.a k x at hy
    rw [hy,←Real.norm_eq_abs]
    exact hx.trans ((le_max_left A _).trans (le_max_right _ _))
  have hb:∀ᵐx∂weighted (I k).ρ,|weightedH2Value (p k) b x|≤N:=by
    filter_upwards [hD,weightedH2Value_smooth_ae (p k) (r.smooth k).2.2.1] with x hx hy
    change weightedH2Value (p k) b x=r.b k x at hy
    rw [hy,←Real.norm_eq_abs]
    exact hx.trans ((le_max_left D F).trans ((le_max_right A _).trans (le_max_right _ _)))
  have hc₂:∀ᵐx∂weighted (I k).ρ,|weightedH2Value (p k) c₂ x|≤N:=by
    filter_upwards [hF,weightedH2Value_smooth_ae (p k) (r.smooth k).2.2.2] with x hx hy
    change weightedH2Value (p k) c₂ x=r.c₂ k x at hy
    rw [hy,←Real.norm_eq_abs]
    exact hx.trans ((le_max_right D F).trans ((le_max_right A _).trans (le_max_right _ _)))
  have hζB':∀ᵐx∂round n,|ζ x|≤1:=hζB.mono fun _ hx=>(abs_of_nonneg hx.1).symm ▸ hx.2
  have h:=physical_majorant_cutoff_multiplier hn (p k) (I k).pair (r.scale_pos k) ht.1 hH
    (show 0≤5*H by positivity) a b c₂ hab hbc hN ha hb hc₂ hζ hζB' hY hMass hGrad
  have hE:0≤E:=integral_nonneg fun x=>add_nonneg (mul_nonneg (inv_nonneg.mpr ht.1.le) (sq_nonneg _)) (sq_nonneg _)
  refine ⟨h.1.trans (mul_le_mul_of_nonneg_right ?_ hE),h.2⟩
  unfold C₀
  have h₁:0≤H/β:=div_nonneg hH hβ.le
  have h₂:0≤5*H/β:=div_nonneg (by positivity) hβ.le
  change 2*H/β+8*(5*H/β+1)≤18*H/β+80*(5*H/β+1)
  rw [mul_div_assoc (2:ℝ) H β,mul_div_assoc (18:ℝ) H β]
  linarith only [h₁,h₂]
end YauGap.Recovery
