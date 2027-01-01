module
public import Gap.Recovery.ActualPhaseP28CostMeasurable
public import Gap.Recovery.Section10.ActualPhaseOscillatingCurrentUniform
public import Gap.Recovery.Section10.ActualPhaseP27CostMeasurable
public import Gap.Recovery.Section10.ActualPhasePredecessorTail

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 3500000 in
theorem actual_phase_P28_current_measurable_tail
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C):
    ∃ G≥0,∀ {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)
      {N M:ℝ}(hN:0≤N)(hM:0≤M)(hφD:∀v,|deriv φ v|≤N)(hφDD:∀v,|deriv (deriv φ) v|≤M),
      ∀ ε>0,∀ᶠ k in atTop,∀ {δ:ℝ}(hδ:0<δ)(S:ActualPhaseP18Data (Q.row k) δ C hδ)
      {b:ℝ}(hb:b∈Ioc 0 1),
      let l:=k+Q.offset;let P:=Q.row k;let n:=(I l).dim;let s:=r.s l
      ∃ J₀:ℕ→ℝ→ℝ,(∀i∈P.indices,Measurable (J₀ i))∧
      (∀i∈P.indices,∀t∈Ioc 0 (T l),0≤J₀ i t ∧
        ∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→(∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
          (roundVectorPair n (weakChargeCurrent (I l).ρ (I l).A (S.phaseOscillatingD φ i t)) Y)^2≤J₀ i t*roundFieldCost n (b*t) Y)∧
      ENNReal.ofReal (s⁻¹)*recoveryBracket P.indices P.list.weight (T l) (fun i t=>ENNReal.ofReal (J₀ i t))≤
        ENNReal.ofReal (G*b^(49/100:ℝ))+ENNReal.ofReal ε:=by
  obtain ⟨R,hR,hRow⟩:=selected_phase_oscillating_current_row_uniform L j hj c hc hK
  let G:=3*traceConstant 16*R*C
  have htc:0≤traceConstant 16:=traceConstant_nonneg (by norm_num)
  have hG:0≤G:=by unfold G;positivity
  refine ⟨G,hG,?_⟩
  intro φ hφ hφB N M hN hM hφD hφDD
  obtain ⟨U,hU,hD⟩:=hRow hφ hφB hN hM hφD hφDD
  intro ε hε
  let Z k:=let l:=k+Q.offset;let P:=Q.row k
    ENNReal.ofReal ((r.s l)⁻¹)*recoveryBracket P.indices P.list.weight (T l) (p27ZL (P:=P))
  let Y k:=let l:=k+Q.offset;let P:=Q.row k
    ENNReal.ofReal (r.s l*T l)*recoveryBracket P.indices P.list.weight (T l) (p27YL (P:=P))
  have hZY:=selected_phase_predecessor_occupied_vanish Q
  have hZ:Tendsto Z atTop (𝓝 0):=hZY.1
  have hY:Tendsto Y atTop (𝓝 0):=hZY.2.2
  let W:=fun k=>ENNReal.ofReal (3*(2*(3*U+N^2)))*Z k+ENNReal.ofReal (3*N^2)*Y k
  have hLim:Tendsto W atTop (𝓝 0):=by
    simpa only [W,mul_zero,add_zero] using
      (ENNReal.Tendsto.const_mul hZ (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul hY (Or.inr ENNReal.ofReal_ne_top))
  have hNear:∀ᶠ k in atTop,W k<ENNReal.ofReal ε:=(tendsto_order.1 hLim).2 _ (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [hNear] with k hk
  intro δ hδ S b hb l P n s
  let τ:=weighted (I l).ρ
  let _ : IsProbabilityMeasure τ:=(I l).pair.2.2.1.1
  let F i t:=∫x,⟪(I l).A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ∂τ
  let J₀ i t:=3*(2*(3*U+N^2)*p27Z (P:=P) i t+N^2*s^2*t*p27Y (P:=P) i t+
      traceConstant 16*s*b^(49/100:ℝ)*(R*F i t))
  have hs:0<s:=r.scale_pos l
  have ht₀:0≤T l:=(Q.hT k).1.le
  have hPow:0≤b^(49/100:ℝ):=Real.rpow_nonneg hb.1.le _
  have hJpos(i:ℕ){t:ℝ}(ht:0≤t):0≤J₀ i t:=by
    have hZ:0≤p27Z (P:=P) i t:=integral_nonneg fun _=>sq_nonneg _
    have hY:0≤p27Y (P:=P) i t:=integral_nonneg fun _=>sq_nonneg _
    have hF:0≤F i t:=integral_nonneg_of_ae ((I l).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _)
    unfold J₀;positivity
  refine ⟨J₀,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hz,hy,hf⟩:=S.p28_current_cost_measurable i hi
    exact (((hz.const_mul (2*(3*U+N^2))).add ((measurable_id.const_mul (N^2*s^2)).mul hy)).add
      ((hf.const_mul R).const_mul (traceConstant 16*s*b^(49/100:ℝ)))).const_mul 3
  · intro i hi t ht
    exact ⟨hJpos i ht.1.le,hD I r p Nmin (Q.hJ k) P (Q.wide k) (Q.normal k) S i hi ht
      (ht.2.trans ((Q.hT k).2.trans (by norm_num))) hb⟩
  · let a:=ENNReal.ofReal (s⁻¹)
    let X i t:=∫⁻x,ENNReal.ofReal ⟪(I l).A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ∂τ
    let C₁:=3*(2*(3*U+N^2))
    let C₂:=3*N^2
    let C₃:=3*traceConstant 16*R
    let g i t:=ENNReal.ofReal C₁*(a*p27ZL (P:=P) i t)+
      ENNReal.ofReal C₂*(ENNReal.ofReal (s*T l)*p27YL (P:=P) i t)+
      ENNReal.ofReal (C₃*b^(49/100:ℝ))*X i t
    have hC₁:0≤C₁:=by unfold C₁;positivity
    have hC₂:0≤C₂:=by unfold C₂;positivity
    have hC₃:0≤C₃:=by unfold C₃;positivity
    have hScale:a*recoveryBracket P.indices P.list.weight (T l) (fun i t=>ENNReal.ofReal (J₀ i t))=
        recoveryBracket P.indices P.list.weight (T l) (fun i t=>a*ENNReal.ofReal (J₀ i t)):=by
      unfold recoveryBracket
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ac_rfl
    rw [hScale]
    refine (recoveryBracket_mono_ae P.indices P.list.weight (T l) (G:=g) ?_).trans ?_
    · intro i hi
      filter_upwards [Comparison.ae_time (T l)] with t ht
      have h:=S.p27_cost_ofReal hK (Finset.mem_Icc.mpr ⟨hj,Q.hJ k⟩) i hi ht
      have hZ:0≤p27Z (P:=P) i t:=integral_nonneg fun _=>sq_nonneg _
      have hY:0≤p27Y (P:=P) i t:=integral_nonneg fun _=>sq_nonneg _
      have hPSD:∀ᵐx∂τ,0≤⟪(I l).A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ:=
        (I l).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _
      have hF:0≤F i t:=integral_nonneg_of_ae hPSD
      have hFI:Integrable (fun x=>⟪(I l).A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ) τ:=
        weak_stress_energy_integrable (I l).pair (((S.wJets.hJet i hi t ht).2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p l).weighted_le)
      have hX:ENNReal.ofReal (F i t)=X i t:=ofReal_integral_eq_lintegral_ofReal hFI hPSD
      have he: s⁻¹*J₀ i t=C₁*(s⁻¹*p27Z (P:=P) i t)+C₂*(s*t*p27Y (P:=P) i t)+C₃*b^(49/100:ℝ)*F i t:=by
        unfold J₀ C₁ C₂ C₃
        field_simp [hs.ne']
      rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),he,ENNReal.ofReal_add (add_nonneg (mul_nonneg hC₁ (mul_nonneg (inv_nonneg.mpr hs.le) hZ)) (mul_nonneg hC₂ (mul_nonneg (mul_nonneg hs.le ht.1.le) hY))) (mul_nonneg (mul_nonneg hC₃ hPow) hF),
        ENNReal.ofReal_add (mul_nonneg hC₁ (mul_nonneg (inv_nonneg.mpr hs.le) hZ)) (mul_nonneg hC₂ (mul_nonneg (mul_nonneg hs.le ht.1.le) hY)),ENNReal.ofReal_mul hC₁,ENNReal.ofReal_mul hC₂,
        ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),ENNReal.ofReal_mul (mul_nonneg hs.le ht.1.le),
        ENNReal.ofReal_mul (mul_nonneg hC₃ hPow),h.1,h.2.1,hX]
      exact add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht.2 hs.le)) le_rfl))) le_rfl
    · have hZm(i:ℕ)(hi:i∈P.indices):Measurable (p27ZL (P:=P) i):=(S.p27_cost_measurable i hi).1
      have hYm(i:ℕ)(hi:i∈P.indices):Measurable (p27YL (P:=P) i):=(S.p27_cost_measurable i hi).2.1
      have hXm(i:ℕ)(hi:i∈P.indices):Measurable (X i):=
        (((continuous_fst.clm_apply continuous_snd).measurable.comp
          (((I l).pair.2.1.continuous.measurable.comp measurable_snd).prodMk (S.wJets.hdm i hi))).inner (S.wJets.hdm i hi)).ennreal_ofReal.lintegral_prod_right'
      have hX:recoveryBracket P.indices P.list.weight (T l) X≤ENNReal.ofReal C:=by
        apply le_trans _ S.combinedBudget
        refine (recoveryBracket_mono_ae P.indices P.list.weight (T l) (F:=X) (G:=S.wJets.formCost) ?_).trans ?_
        · intro i hi;filter_upwards [] with t
          exact le_add_of_nonneg_left bot_le
        · exact (le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans
            ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)))
      unfold g
      rw [recoveryBracket_add _ _ _ (F:=fun i t=>ENNReal.ofReal C₁*(a*p27ZL (P:=P) i t)+
        ENNReal.ofReal C₂*(ENNReal.ofReal (s*T l)*p27YL (P:=P) i t)) (fun i hi=>(((hZm i hi).const_mul a).const_mul _).add (((hYm i hi).const_mul _).const_mul _)),
        recoveryBracket_add _ _ _ (F:=fun i t=>ENNReal.ofReal C₁*(a*p27ZL (P:=P) i t)) (fun i hi=>((hZm i hi).const_mul a).const_mul _),
        recoveryBracket_const_mul _ _ _ (F:=fun i t=>a*p27ZL (P:=P) i t) (fun i hi=>(hZm i hi).const_mul _),
        recoveryBracket_const_mul _ _ _ hZm,
        recoveryBracket_const_mul _ _ _ (F:=fun i t=>ENNReal.ofReal (s*T l)*p27YL (P:=P) i t) (fun i hi=>(hYm i hi).const_mul _),
        recoveryBracket_const_mul _ _ _ hYm,recoveryBracket_const_mul _ _ _ hXm]
      change W k+ENNReal.ofReal (C₃*b^(49/100:ℝ))*recoveryBracket P.indices P.list.weight (T l) X≤_
      refine (add_le_add hk.le (mul_le_mul' le_rfl hX)).trans_eq ?_
      rw [←ENNReal.ofReal_mul (mul_nonneg hC₃ hPow),add_comm]
      congr 1
      unfold C₃ G
      ring
end YauGap.Recovery
