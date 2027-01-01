module
public import Gap.Recovery.Section10.ActualPhaseResidualMultiplier
public import Gap.Endpoint.PhysicalMajorantMultiplier
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000

/-- True joint cutoff ζ=(F+w)/2 has a uniformly bounded heat mass
and first jet, in addition to its scalar test estimate. -/
theorem selected_phase_sum_cutoff_heat
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ H≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(hδ₁:δ≤1)(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T),
      let n:=(I k).dim
      let U:=S.second.domain i t
      let w:=P.sec10w i t
      let dw:=S.wJets.d i t
      let ζ:=(1/2:ℝ) • (roundH2Value U+w)
      let dζ:=(1/2:ℝ) • (roundH2Gradient U+dw)
      VolumeHOne w dw ∧ VolumeHOne ζ dζ ∧
      (∀ᵐx∂round n,ζ x∈Icc 0 1) ∧
      (∀ᵐx∂round n,roundH2Value U x∈Icc 0 1) ∧
      (∀ᵐx∂round n,positiveHeatPrimitive n t (fun y=>(I k).ρ y*(ζ y)^2) x≤ENNReal.ofReal (r.s k*H)) ∧
      (∀ᵐx∂round n,positiveHeatPrimitive n t (fun y=>‖dζ y‖^2) x≤ENNReal.ofReal (5*H)) ∧
      (∀ᵐx∂round n,positiveHeatPrimitive n t (fun y=>‖dw y‖^2) x≤ENNReal.ofReal H) ∧
      (∀ᵐx∂round n,positiveHeatPrimitive n t (fun y=>‖roundH2Gradient U y‖^2) x≤ENNReal.ofReal (4*H)):=by
  obtain ⟨H,hH,hHeat⟩:=selected_retained_marker_heat_jets L j hj c hc hK
  refine ⟨2*H,by positivity,?_⟩
  intro I B r p Nmin J k T α hJ P IN δ C hδ hδ₁ S i hi t ht n U w dw ζ dζ
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let ρ:=(I k).ρ
  let W:=S.second.W i t
  have hW:W=ᵐ[weighted ρ] w:=by
    change W=ᵐ[weighted ρ] (fun x=>activationWeight K (P.ctx i t x))
    exact (S.second.fields i hi).2.2.2.2.2.2.1 t
  obtain ⟨A,hA,hI,hF,hCost⟩:=hHeat I r p Nmin hJ P IN i hi ht W hW hδ
  have hw:VolumeHOne w dw:=by
    change VolumeHOne (fun x=>activationWeight K (P.ctx i t x)) _
    simpa only [recoveryWWindow_eq] using S.wJets.hJet i hi t ht
  have hU:VolumeHOne (roundH2Value U) (roundH2Gradient U):=roundDomain_volumeHOne U
  have hζ:VolumeHOne ζ dζ:=volumeHOne_smul _ (volumeHOne_add hU hw)
  have hwB:∀ᵐx∂round n,w x∈Icc 0 1:=Eventually.of_forall fun x=>activationWeight_le_one K (P.ctx i t x)
  have hζB:∀ᵐx∂round n,ζ x∈Icc 0 1:=by
    filter_upwards [hwB,hF] with x hx hy
    change roundH2Value U x∈Icc 0 1 at hy
    change (1/2:ℝ)*(roundH2Value U x+w x)∈Icc 0 1
    exact ⟨mul_nonneg (by norm_num) (add_nonneg hy.1 hx.1),by linarith only [hx.2,hy.2]⟩
  have hDA:=recovery_volumeHOne_gradient_unique hn hw (volumeHOne_congr_ae A.weak.jet hA EventuallyEq.rfl)
  have hGdw:∀ᵐx∂round n,positiveHeatPrimitive n t (fun y=>‖dw y‖^2) x≤ENNReal.ofReal H:=by
    filter_upwards [round_support n] with x hx
    rw [positiveHeatPrimitive_ae_eq (hDA.mono fun _ hy=>by rw [hy])]
    exact (hCost x hx).2.2.2.1
  have hGF:∀ᵐx∂round n,positiveHeatPrimitive n t (fun y=>‖roundH2Gradient U y‖^2) x≤ENNReal.ofReal (4*H):=
    (round_support n).mono fun x hx=>(hCost x hx).2.2.2.2.1
  refine ⟨hw,hζ,hζB,hF,?_,?_,hGdw.mono (fun _ hx=>hx.trans (ENNReal.ofReal_le_ofReal (by linarith))),
    hGF.mono (fun _ hx=>hx.trans (ENNReal.ofReal_le_ofReal (by linarith)))⟩
  · let ψ:=P.sec10Psi i t
    let G:=fun y=>ρ y*(ψ y+(roundH2Value U y)^2)/r.s k
    have hρi := (memLp_roundSupport (round_support n) (I k).pair.1.continuous).integrable (by norm_num : (1:ℝ≥0∞)≤2)
    have hψB:∀ᵐy∂round n,ψ y∈Icc 0 1:=Eventually.of_forall fun y=>activationEnlargement_between K _
    have hρ₀:∀ᵐy∂round n,0≤ρ y:=(round_support n).mono fun y hy=>((I k).pair.2.2.2 y hy).1.le
    have hGi:Integrable G (round n):=by
      apply Integrable.div_const
      apply hρi.mul_bdd ((P.sec10Psi_measurable i t).aestronglyMeasurable.add ((Lp.memLp (roundH2Value U)).aestronglyMeasurable.pow 2))
      filter_upwards [hF,hψB] with y hy hz
      change roundH2Value U y∈Icc 0 1 at hy
      change ψ y∈Icc 0 1 at hz
      change ‖ψ y+(roundH2Value U y)^2‖≤2
      rw [Real.norm_of_nonneg (add_nonneg hz.1 (sq_nonneg _))]
      linarith only [hz.2,pow_le_one₀ hy.1 hy.2 (n:=2)]
    have hZi:Integrable (fun y=>ρ y*(ζ y)^2) (round n):=hρi.mul_bdd (hζ.1.aestronglyMeasurable.pow 2)
      (hζB.mono fun y hy=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_one₀ hy.1 hy.2)
    have hDom:∀ᵐy∂round n,ρ y*(ζ y)^2≤((r.s k) • G) y:=by
      filter_upwards [hF,hwB,hψB,hρ₀] with y hy hwY hψY hρY
      have hwψ:(w y)^2≤ψ y:=by
        by_cases hz:w y=0
        · rw [hz,zero_pow (by norm_num:2≠0)];exact hψY.1
        · change _≤activationEnlargement K (P.ctx i t y)
          rw [activationEnlargement_one_of_activation_ne_zero hK hz]
          exact pow_le_one₀ hwY.1 hwY.2
      have hm:(ζ y)^2≤ψ y+(roundH2Value U y)^2:=by
        change ((1/2:ℝ)*(roundH2Value U y+w y))^2≤_
        nlinarith only [sq_nonneg (roundH2Value U y-w y),sq_nonneg (roundH2Value U y),sq_nonneg (w y),hwψ]
      have h:=mul_le_mul_of_nonneg_left hm hρY
      change _≤r.s k*(ρ y*(ψ y+(roundH2Value U y)^2)/r.s k)
      rw [mul_div_cancel₀ _ (r.scale_pos k).ne'] at *
      exact h
    filter_upwards [round_support n] with x hx
    refine (positiveHeatPrimitive_mono_source hn hx hZi (hGi.const_mul _) hDom).trans ?_
    change positiveHeatPrimitive n t ((r.s k) • G) x≤_
    rw [positiveHeatPrimitive_smul n (r.scale_pos k).le,ENNReal.ofReal_mul (r.scale_pos k).le]
    apply mul_le_mul' le_rfl
    have hV:=(hCost x hx).2.2.2.2.2 1 (by norm_num)
    rw [one_mul,Real.one_rpow] at hV
    exact hV.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hH,hδ₁,mul_nonneg hH (sub_nonneg.mpr hδ₁)]))
  · let X:=fun y=>‖roundH2Gradient U y‖^2
    let Y:=fun y=>‖dw y‖^2
    have hXi:Integrable X (round n):=hU.2.1.integrable_norm_pow (p:=2) (by norm_num)
    have hYi:Integrable Y (round n):=hw.2.1.integrable_norm_pow (p:=2) (by norm_num)
    have hZi:=hζ.2.1.integrable_norm_pow (p:=2) (by norm_num)
    have hDom:∀ᵐy∂round n,‖dζ y‖^2≤X y+Y y:=Eventually.of_forall fun y=>by
      change ‖(1/2:ℝ) • (roundH2Gradient U y+dw y)‖^2≤_
      rw [norm_smul,Real.norm_of_nonneg (by norm_num:0≤(1/2:ℝ)),mul_pow]
      have h:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (roundH2Gradient U y) (dw y)) 2
      unfold X Y
      nlinarith only [h,sq_nonneg (‖roundH2Gradient U y‖-‖dw y‖),sq_nonneg ‖roundH2Gradient U y‖,sq_nonneg ‖dw y‖]
    filter_upwards [round_support n,hGF,hGdw] with x hx hX hY
    refine (positiveHeatPrimitive_mono_source hn hx hZi (hXi.add hYi) hDom).trans ?_
    change positiveHeatPrimitive n t (X+Y) x≤_
    rw [positiveHeatPrimitive_add hn hx hXi hYi (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun _=>sq_nonneg _)]
    refine (add_le_add hX hY).trans ?_
    rw [←ENNReal.ofReal_add (by positivity) hH]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hH])

end YauGap.Recovery
