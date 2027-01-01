module
public import Gap.Recovery.Section10.ActualPhaseP29NormalRow
public import Gap.Recovery.Section10.ActualPhaseP29DominatingBudget
public import Gap.Recovery.Section10.ActualPhasePredecessorTail

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 3500000 in
theorem actual_phase_P29_normal_annulus_tail
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C):
    ∃ A>0,∃ G≥0,∀ᶠ k in atTop,
      ∀ {H δ:ℝ}(hH:H∈Ioc 0 1)(hδ:0<δ)(hδH:δ≤H^(49/100:ℝ))(hSmall:2*A*H^(49/100:ℝ)≤1)
      (S:ActualPhaseP18Data (Q.row k) δ C hδ){b:ℝ}(hb:b∈Ioc 0 H)
      (z:ℕ→ℝ→Amb (I (k+Q.offset)).dim→ℝ)
      (hz:∀i t,Measurable (z i t))(hzB:∀i t y,|z i t y|≤1),
      let l:=k+Q.offset; let n:=(I l).dim; let τ:=weighted (I l).ρ; let s:=r.s l
      recoveryBracket (Q.row k).indices (Q.row k).list.weight (T l)
        (fun i t=>∫⁻x,ENNReal.ofReal (S.second.enlargedValue i t x*
          roundBivectorStressQuad n (I l).A x
            (∫ℓ in b*t/2..b*t,normalScoreVector n τ (I l).A
              (fun y=>activatedFactor K ((Q.row k).ctx i t y)*z i t y) ℓ x))∂τ)≤
        ENNReal.ofReal (G*s^2*b^(49/100:ℝ)):=by
  obtain ⟨A,hA,U,hU,C₀,hC₀,H₀,hH₀,hRow⟩:=selected_actual_P29_normal_annulus_row L j hj c hc hK
  let v:=c j*(1/4:ℝ)^4
  let W:=3*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
  let F:=(2/v)*(10*C)+(2*4^2/v)*(W*4)
  let G:=C₀*(U*(1+F+4*C)+H₀*C)
  have hv:0<v:=mul_pos (hc j) (by norm_num)
  have hW:0≤W:=by unfold W;positivity
  have hF:0≤F:=by unfold F;positivity
  have hG:0≤G:=by unfold G;positivity
  refine ⟨A,hA,G,hG,?_⟩
  let Z k:=let l:=k+Q.offset;let P:=Q.row k
    ENNReal.ofReal ((r.s l)⁻¹)*recoveryBracket P.indices P.list.weight (T l) (p27ZL (P:=P))
  let N k:=let l:=k+Q.offset;let P:=Q.row k
    ENNReal.ofReal ((r.s l)⁻¹)*recoveryBracket P.indices P.list.weight (T l) (p27NL (P:=P))
  let Y k:=let l:=k+Q.offset;let P:=Q.row k
    ENNReal.ofReal (r.s l*T l)*recoveryBracket P.indices P.list.weight (T l) (p27YL (P:=P))
  have hZY:=selected_phase_predecessor_occupied_vanish Q
  have hZ:Tendsto Z atTop (𝓝 0):=hZY.1
  have hN:Tendsto N atTop (𝓝 0):=hZY.2.1
  have hY:Tendsto Y atTop (𝓝 0):=hZY.2.2
  have hSum:Tendsto (fun k=>Z k+N k+Y k) atTop (𝓝 0):=by simpa only [add_zero] using (hZ.add hN).add hY
  have hNear:∀ᶠ k in atTop,Z k+N k+Y k<1:=(tendsto_order.1 hSum).2 _ (by norm_num)
  let D₀:ℝ:=((16:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)
  have hD₀:0<D₀:=by unfold D₀;positivity
  have hTc:Tendsto (fun k=>D₀*(T (k+Q.offset))^48) atTop (𝓝 0):=by
    simpa using tendsto_const_nhds.mul ((Q.hTL.comp (tendsto_add_atTop_nat Q.offset)).pow 48)
  have hTsmall:∀ᶠ k in atTop,D₀*(T (k+Q.offset))^48<1:=(tendsto_order.1 hTc).2 _ (by norm_num)
  filter_upwards [hNear,hTsmall] with k hk htSmall
  intro H δ hH hδ hδH hSmall S b hb z hz hzB l n τ s
  let P:=Q.row k
  let a:=ENNReal.ofReal (s⁻¹)
  let d:=ENNReal.ofReal (s*T l)
  let e:=ENNReal.ofReal (H^(49/200:ℝ))
  let z₀:=p27ZL (P:=P)
  let q:=p27NL (P:=P)
  let y:=p27YL (P:=P)
  let f₀:=S.p27FL
  let m:=S.p27ML
  let w:=S.wJets.formCost
  let wF:=S.second.formCost
  let u:=ENNReal.ofReal U
  let M i t:=∫⁻x,ENNReal.ofReal (S.second.enlargedValue i t x)∂τ
  let D₁ i t:=u*(a*z₀ i t+a*q i t+d*y i t+e*(f₀ i t+(3*w i t+2*wF i t)+m i t))
  let fac:=ENNReal.ofReal (C₀*s^2*b^(49/100:ℝ))
  let R i t:=fac*(D₁ i t+ENNReal.ofReal H₀*M i t)
  have hs:0<s:=r.scale_pos l
  refine (recoveryBracket_mono_ae P.indices P.list.weight (T l) (G:=R) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time (T l)] with t ht
    have hsmall:D₀*t^48≤1:=(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48) hD₀.le).trans htSmall.le
    exact hRow I r p Nmin (Q.hJ k) P (Q.wide k) (Q.normal k) S i hi ht
      (ht.2.trans ((Q.hT k).2.trans (by norm_num))) (by linarith only [ht.2,(Q.normal k i hi).hU])
      hsmall hb hH.2 hδH hSmall (z i t) (hz i t) (hzB i t)
  · have hDMeas(i:ℕ)(hi:i∈P.indices):Measurable (D₁ i):=by
      have h₀:Measurable (z₀ i):=(S.p27_cost_measurable i hi).1
      have h₁:Measurable (q i):=(S.p27_cost_measurable i hi).2.2.1
      have h₂:Measurable (y i):=(S.p27_cost_measurable i hi).2.1
      have h₃:Measurable (f₀ i):=(S.p27_cost_measurable i hi).2.2.2.1
      have h₄:Measurable (m i):=(S.p27_cost_measurable i hi).2.2.2.2
      have hw:Measurable (w i):=(S.phase_formCosts_measurable i hi).1
      have hwF:Measurable (wF i):=(S.phase_formCosts_measurable i hi).2
      exact ((((h₀.const_mul a).add (h₁.const_mul a)).add (h₂.const_mul d)).add
        (((h₃.add ((hw.const_mul 3).add (hwF.const_mul 2))).add h₄).const_mul e)).const_mul u
    have hM(i:ℕ)(hi:i∈P.indices):Measurable (M i):=by
      let _ : IsProbabilityMeasure τ:=(I l).pair.2.2.1.1
      exact (S.second.enlarged_value_measurable i hi).ennreal_ofReal.lintegral_prod_right'
    have hMass:recoveryBracket P.indices P.list.weight (T l) M≤ENNReal.ofReal C:=by
      have hB:=S.combinedBudget
      exact (le_add_of_nonneg_left bot_le).trans ((le_add_of_nonneg_right bot_le).trans hB)
    have hδ₁:δ≤1:=hδH.trans (Real.rpow_le_one hH.1.le hH.2 (by norm_num))
    have hD:=actual_phase_p29_dominating_budget L j hj c hc hK U hU I r p Nmin (Q.hJ k) P
      (Q.wide k) (Q.normal k) ((Q.hT k).2.trans (by norm_num))
      (fun i hi=>(Q.normal k i hi).hU) (Q.hNorm k) hδ₁ hC S (H:=H)
    change recoveryBracket P.indices P.list.weight (T l) D₁≤
      u*(Z k+N k+Y k+e*(ENNReal.ofReal F+4*ENNReal.ofReal C)) at hD
    have hE:e≤1:=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hH.1.le hH.2 (by norm_num))
    have hD':recoveryBracket P.indices P.list.weight (T l) D₁≤ENNReal.ofReal (U*(1+F+4*C)):=by
      refine hD.trans ?_
      have h0:=mul_le_mul' (le_refl u) (add_le_add hk.le (mul_le_mul' hE (le_refl (ENNReal.ofReal F+4*ENNReal.ofReal C))))
      rw [one_mul] at h0
      refine h0.trans_eq ?_
      rw [←ENNReal.ofReal_one,show (4:ℝ≥0∞)=ENNReal.ofReal (4:ℝ) by norm_num,
        ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_add hF (mul_nonneg (by norm_num) hC),
        ←ENNReal.ofReal_add (by norm_num) (add_nonneg hF (mul_nonneg (by norm_num) hC)),←ENNReal.ofReal_mul hU]
      congr 1
      ring
    change recoveryBracket P.indices P.list.weight (T l) R≤_
    unfold R
    rw [recoveryBracket_const_mul _ _ _ (F:=fun i t=>D₁ i t+ENNReal.ofReal H₀*M i t)
      (fun i hi=>(hDMeas i hi).add ((hM i hi).const_mul _)),
      recoveryBracket_add _ _ _ hDMeas,recoveryBracket_const_mul _ _ _ hM]
    refine (mul_le_mul' le_rfl (add_le_add hD' (mul_le_mul' le_rfl hMass))).trans_eq ?_
    rw [←ENNReal.ofReal_mul hH₀,←ENNReal.ofReal_add (mul_nonneg hU (by positivity)) (mul_nonneg hH₀ hC)]
    have hfac:0≤C₀*s^2*b^(49/100:ℝ):=mul_nonneg (mul_nonneg hC₀ (sq_nonneg _)) (Real.rpow_nonneg hb.1.le _)
    rw [show fac=ENNReal.ofReal (C₀*s^2*b^(49/100:ℝ)) from rfl,←ENNReal.ofReal_mul hfac]
    congr 1
    unfold G
    ring
end YauGap.Recovery
