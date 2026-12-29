module
public import R532.Gliding.CubicFavorableTime

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff ComplexConjugate
noncomputable section

theorem cubicPacket_c_negative_wide {α a N σ t:ℝ}(hα:0<α)(ha:0<a)(hN:0<N)(hσ:a≤σ)(hσ':σ≤2*a)
    (ht:-3*a≤t)(ht':t≤0):
    let lam:=cubicPacketLambda α a N
    lam≤|cubicQuadratic α N lam σ t| ∧ |cubicQuadratic α N lam σ t|≤5*lam:=by
  let lam:=cubicPacketLambda α a N
  have hlam:0<lam:=cubicPacketLambda_pos ha hN
  change lam≤|cubicQuadratic α N lam σ t| ∧ |cubicQuadratic α N lam σ t|≤5*lam
  rw [cubicPacket_c_ratio hα ha hN,abs_mul,abs_div,abs_of_pos ha,abs_of_pos hlam,abs_of_nonpos (by linarith)]
  have H₁:1≤ -(t-σ)/a:=(one_le_div ha).mpr (by linarith)
  have H₂:-(t-σ)/a≤5:=(div_le_iff₀ ha).mpr (by linarith)
  exact ⟨le_mul_of_one_le_left hlam.le H₁,mul_le_mul_of_nonneg_right H₂ hlam.le⟩


theorem cubicRaw_negative_wide {α a γ κ δ:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hδ:0<δ)(hδ₁:δ≤1/4):
    ∃C>0,∀ᶠ N:ℝ in atTop,∀X σ t x:ℝ,a≤σ→σ≤2*a→-3*a≤t→t≤0→
      ‖cubicRawPositiveObserve α (α/6) γ κ N (cubicPacketLambda α a N) (cubicPacketH α a N) δ X σ t x‖≤
      C/(Real.sqrt (cubicPacketLambda α a N)*(1+cubicPacketDistance α a N X σ t x)):=by
  obtain ⟨M,hM,hBound⟩:=cubicRawAmplitude_uniform (s:=α/6) (γ:=γ) (κ:=κ) hα ha (by positivity) hδ hδ₁
  let K:=cubicPhaseBound α
  let k:=cubicCurvatureMin α
  let C:=max ((20*M/Real.sqrt k)*(1+10*K)) (32*M)
  have hK:1≤K:=cubicPhaseBound_ge_one α
  have hk:0<k:=cubicCurvatureMin_pos hα hα₁
  have hC:0<C:=(show 0<32*M by positivity).trans_le (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [hBound,(cubicPacketLambda_tends hα ha).eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with N hBound hlam hN
  intro X σ t x hσ hσ' ht ht'
  let lam:=cubicPacketLambda α a N
  let h:=cubicPacketH α a N
  let b:=cubicLinear α N h X σ t x
  let c:=cubicQuadratic α N lam σ t
  let d:=cubicPacketDistance α a N X σ t x
  have hlam₀:0<lam:=zero_lt_one.trans_le hlam
  have hS:0<Real.sqrt lam:=Real.sqrt_pos.mpr hlam₀
  have hd:0≤d:=cubicPacketDistance_nonneg ha hN X σ t x
  have hc:=cubicPacket_c_negative_wide hα ha hN hσ hσ' ht ht'
  have hD: |b| /lam=d:=cubicPacket_b_ratio hα ha hN
  rw [cubicRawPositiveObserve_norm]
  change ‖cubicOscIntegral α lam b c δ (cubicRawAmplitude (α/6) γ κ N lam δ)‖≤C/(Real.sqrt lam*(1+d))
  by_cases hNear:|b|≤10*K*lam
  · have H:=cubicOsc_second (b:=b) hα hα₁ hlam hδ (hδ₁.trans (by norm_num)) hM.le (hlam₀.trans_le hc.1)
      _ (cubicRawAmplitude_smooth _ _ _ _ _ _) hBound
    have hR:1+d≤1+10*K:=by
      rw [← hD]
      linarith only [(div_le_iff₀ hlam₀).mpr hNear]
    have hS':Real.sqrt lam*Real.sqrt k≤Real.sqrt (|c| *k):=by
      rw [← Real.sqrt_mul hlam₀.le]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc.1 hk.le)
    have hC₁:(20*M/Real.sqrt k)*(1+10*K)≤C:=le_max_left _ _
    calc
      _≤20*M/Real.sqrt (|c| *k):=H
      _≤20*M/(Real.sqrt lam*Real.sqrt k):=div_le_div_of_nonneg_left (by positivity) (by positivity) hS'
      _≤_:=by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have H':(20*M/Real.sqrt k)*(1+d)≤C:=(mul_le_mul_of_nonneg_left hR (by positivity)).trans hC₁
        rw [div_mul_eq_mul_div] at H'
        have H'':20*M*(1+d)≤C*Real.sqrt k:=(div_le_iff₀ (by positivity)).mp H'
        nlinarith only [mul_le_mul_of_nonneg_left H'' hS.le]
  · have hB:10*K*lam< |b|:=lt_of_not_ge hNear
    have hblam:lam≤ |b|:=by nlinarith [mul_le_mul_of_nonneg_right hK hlam₀.le]
    have hb:0 < |b|:=hlam₀.trans_le hblam
    have hFar:2*|c| *K≤ |b|:=by nlinarith only [mul_le_mul_of_nonneg_right hc.2 (show 0≤2*K by positivity),hB.le]
    have H:=cubicOsc_first hα hα₁ hlam hδ (hδ₁.trans (by norm_num)) hM.le hb hFar _ (cubicRawAmplitude_smooth _ _ _ _ _ _) hBound
    have hR:1+d≤2*(|b| /lam):=by rw [← hD];linarith only [(one_le_div hlam₀).mpr hblam]
    have hSq:Real.sqrt lam≤lam:=(Real.sqrt_le_iff).mpr ⟨hlam₀.le,by nlinarith⟩
    have hDen:Real.sqrt lam*(1+d)≤2*|b|:=by
      calc
        _≤lam*(2*(|b| /lam)):=mul_le_mul hSq hR (by positivity) hlam₀.le
        _=_:=by field_simp
    have hC₂:32*M≤C:=le_max_right _ _
    calc
      _≤16*M/|b|:=H
      _≤_:=by
        apply (div_le_div_iff₀ hb (by positivity)).mpr
        calc
          _≤16*M*(2*|b|):=mul_le_mul_of_nonneg_left hDen (by positivity)
          _=(32*M)*|b|:=by ring
          _≤_:=mul_le_mul_of_nonneg_right hC₂ (abs_nonneg _)

end
end R532
