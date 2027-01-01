module
public import Gap.Recovery.Section10.ActualPhaseP27Algebra
public import Gap.Recovery.Section10.ActualPhaseP27CostLIntegral
public import Gap.Recovery.Section10.ActualPhaseFormCostMeasurable

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

set_option maxHeartbeats 2500000 in
/-- Uniform short fraction inequality with an explicit measurable
dominating cost, independent of which 0<b≤H is chosen per row. -/
theorem selected_actual_P27_uniform_row
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ A>0,∃ U≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IW:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(hδ₁:δ≤1)(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t b H:ℝ}(ht:t∈Ioc 0 T)(ht₁:t≤1)
      (hb:b∈Ioc 0 H)(hH:H≤1)(hδH:δ≤H^(49/100:ℝ))(hSmall:2*A*H^(49/100:ℝ)≤1),
      let n:=(I k).dim
      let hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
      let V:=S.second.enlargedValue i t
      ENNReal.ofReal ((r.s k)⁻¹*RoundNormal.angularI n hn (I k).ρ (I k).A (b*t) (V ∘ radial n) (V ∘ radial n))≤
      ENNReal.ofReal U*(ENNReal.ofReal ((r.s k)⁻¹)*ActualPhaseP18Data.p27ZL (P:=P) i t+
        ENNReal.ofReal ((r.s k)⁻¹)*ActualPhaseP18Data.p27NL (P:=P) i t+
        ENNReal.ofReal (r.s k*T)*ActualPhaseP18Data.p27YL (P:=P) i t+
        ENNReal.ofReal (H^(49/200:ℝ))*(S.p27FL i t+(3*S.wJets.formCost i t+2*S.second.formCost i t)+S.p27ML i t)):=by
  obtain ⟨N,hN,Q,hQ,R,hR,A,hA,hRow⟩:=selected_actual_P27_row L j hj c hc hK
  obtain ⟨U,hU,hAlg⟩:=p27_uniform_algebra hN hQ hR hA
  refine ⟨A,hA,U,hU,?_⟩
  intro I B r p Nmin J k T α hJ P IW IN δ C hδ hδ₁ S i hi t b H ht ht₁ hb hH hδH hSmall n hn V
  have hjJ:j∈Finset.Icc 2 J:=Finset.mem_Icc.mpr ⟨hj,hJ⟩
  let Z:=ActualPhaseP18Data.p27Z (P:=P) i t
  let Y:=ActualPhaseP18Data.p27Y (P:=P) i t
  let D:=ActualPhaseP18Data.p27Normal (P:=P) i t
  let F:=S.p27Fisher i t
  let J₀:=S.residualJ i t
  let dV:=S.second.enlargedGradient S.ψJets i t
  let M:=(∫x,V x∂weighted (I k).ρ)+(∫x,weakFisherDensity (I k).A V dV x∂weighted (I k).ρ)
  have hZ:0≤Z:=integral_nonneg fun _=>sq_nonneg _
  have hY:0≤Y:=integral_nonneg fun _=>sq_nonneg _
  have hD:0≤D:=integral_nonneg_of_ae (ae_restrict_of_ae ((round_support n).mono fun x hx=>
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (complement_hsSq_le_one hn hx ((I k).pair.2.2.2 x hx).2.1))))
  have hF:=S.p27Fisher_nonneg i t
  have hJ₀:=S.residualJ_nonneg i t
  have hM:0≤M:=add_nonneg
    (integral_nonneg fun x=>add_nonneg (activationEnlargement_between K _).1 (sq_nonneg _))
    (integral_nonneg_of_ae ((I k).pair.2.2.1.2.2.2.1.mono fun x hx=>
      div_nonneg (hx.2.2.1 _) (add_nonneg (activationEnlargement_between K _).1 (sq_nonneg _))))
  have hBound:= (hRow I r p Nmin hJ P IW IN hδ₁ S i hi ht ht₁ hb hH hδH hSmall).trans
    (hAlg (r.scale_pos k) ht.1.le ht.2 hb hH hδ.le hδH hZ hY hD hF hJ₀ hM)
  apply (ENNReal.ofReal_le_ofReal hBound).trans
  have hS:0≤r.s k:=(r.scale_pos k).le
  have hT:0≤T:=ht.1.le.trans ht.2
  have hh:0≤H^(49/200:ℝ):=Real.rpow_nonneg (hb.1.le.trans hb.2) _
  have he:=S.p27_cost_ofReal hK hjJ i hi ht
  change ENNReal.ofReal (U*((r.s k)⁻¹*Z+(r.s k)⁻¹*D+r.s k*T*Y+H^(49/200:ℝ)*(F+J₀+M)))≤_
  rw [ENNReal.ofReal_mul hU,
    ENNReal.ofReal_add (add_nonneg (add_nonneg (mul_nonneg (inv_nonneg.mpr hS) hZ) (mul_nonneg (inv_nonneg.mpr hS) hD))
      (mul_nonneg (mul_nonneg hS hT) hY)) (mul_nonneg hh (add_nonneg (add_nonneg hF hJ₀) hM)),
    ENNReal.ofReal_add (add_nonneg (mul_nonneg (inv_nonneg.mpr hS) hZ) (mul_nonneg (inv_nonneg.mpr hS) hD))
      (mul_nonneg (mul_nonneg hS hT) hY),
    ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hS) hZ) (mul_nonneg (inv_nonneg.mpr hS) hD),
    ENNReal.ofReal_mul (inv_nonneg.mpr hS),ENNReal.ofReal_mul (inv_nonneg.mpr hS),ENNReal.ofReal_mul (mul_nonneg hS hT),
    ENNReal.ofReal_mul hh,ENNReal.ofReal_add (add_nonneg hF hJ₀) hM,ENNReal.ofReal_add hF hJ₀]
  change ENNReal.ofReal Z=_ ∧ ENNReal.ofReal Y=_ ∧ ENNReal.ofReal D=_ ∧ ENNReal.ofReal F=_ ∧ ENNReal.ofReal M=_ at he
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2]
  exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl
    (add_le_add (add_le_add le_rfl (S.residualJ_form_row i hi ht)) le_rfl)))

end YauGap.Recovery
