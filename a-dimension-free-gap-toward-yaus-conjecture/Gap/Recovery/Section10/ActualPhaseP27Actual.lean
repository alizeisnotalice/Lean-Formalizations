module
public import Gap.Recovery.Section10.ActualPhaseP27Costs

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

set_option maxHeartbeats 2500000 in
/-- The original P27 row angular estimate on the same actual selected
retained row and physical enlarged marker. Every constant is fixed
before all varying rows, δ, and short heat fractions. -/
theorem selected_actual_P27_row
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ N≥0,∃ Q≥0,∃ R≥0,∃ A>0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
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
      let dV:=S.second.enlargedGradient S.ψJets i t
      let Dn:=N^2*ActualPhaseP18Data.p27Normal (P:=P) i t
      let Rq:=R*δ*(r.s k)*S.residualJ i t
      let Ec:=S.p27Current N Q b i t
      let Dc:=S.p27Curl N Q b i t
      (r.s k)⁻¹*RoundNormal.angularI n hn (I k).ρ (I k).A (b*t) (V ∘ radial n) (V ∘ radial n)≤
        perturbationDefectBudget (r.s k) (2*(Dn+Rq)) (4*(Ec+Rq)) (4*(Dc+Rq))+
        (2*perturbationFisherConstant*Real.sqrt (2*A))*H^(49/200:ℝ)*
          ((∫x,V x∂weighted (I k).ρ)+(∫x,weakFisherDensity (I k).A V dV x∂weighted (I k).ρ)):=by
  obtain ⟨N,hN,Q,hQ,hRatio⟩:=selected_nonoscillatory_ratio_joint L j hj c hc hK
  obtain ⟨R,hR,hResidual⟩:=selected_actual_residual_dual L j hj c hc hK
  obtain ⟨A,hA,hHeat⟩:=selected_enlarged_actual_heat L j hj c hc hK
  refine ⟨N,hN,Q,hQ,R,hR,A,hA,?_⟩
  intro I B r p Nmin J k T α hJ P IW IN δ C hδ hδ₁ S i hi t b H ht ht₁ hb hH hδH hSmall n hn V dV Dn Rq Ec Dc
  have hb₁:b∈Ioc 0 1:=⟨hb.1,hb.2.trans hH⟩
  have hsmall:b*t≤1:=(mul_le_of_le_one_left ht.1.le hb₁.2).trans ht₁
  have hjJ:j∈Finset.Icc 2 J:=Finset.mem_Icc.mpr ⟨hj,hJ⟩
  obtain ⟨hξ,hξB,hVal,hGrad,hZero,hMul⟩:=hRatio I r p Nmin hJ P IW IN S i hi ht
  obtain ⟨hN₀,hE₀,hu,hD₀⟩:=S.nonosc_actual_dual_row hjJ hK i hi (IN i hi) ht hb₁ hsmall hN hQ hξ
    hξB hVal hGrad hZero (fun η hη=>by simpa only [mul_comm (η _ ^2)] using hMul hη)
  obtain ⟨hN₁,hE₁,hq,hD₁⟩:=hResidual I r p Nmin hJ P IN hδ₁ S i hi ht ht₁
  have he:=S.enlarged_charge_ae i hi ht hq
  have hv:VolumeHOne V dV:=(S.second.enlarged_weak_fisher_slice S.ψJets i hi t ht).1
  have hRq:0≤Rq:=mul_nonneg (mul_nonneg (mul_nonneg hR hδ.le) (r.scale_pos k).le) (S.residualJ_nonneg i t)
  have hEc:0≤Ec:=S.p27Current_nonneg hQ hb.1.le ht.1.le i
  have hDc:0≤Dc:=S.p27Curl_nonneg hb.1.le ht.1.le i
  obtain ⟨hNv,hEv,hDv⟩:=enlarged_actual_dual_row hn (p k) (I k).pair hu hq hv he.1 he.2
    (mul_pos hb.1 ht.1) (mul_le_of_le_one_left ht.1.le hb₁.2) hRq hRq hN₀ hN₁ hE₀ hE₁ hD₀ hD₁
  have hRow:=S.actual_enlarged_P27_row i hi ht ht₁ hb hH hδH hA hSmall
    (mul_nonneg (by norm_num) (add_nonneg hEc hRq)) (mul_nonneg (by norm_num) (add_nonneg hDc hRq))
    (hHeat I r p Nmin hJ P IN S i hi ht hb₁) hEv hv hDv
  apply hRow.trans (add_le_add ?_ le_rfl)
  unfold perturbationDefectBudget
  change normalDefect (I k).ρ (I k).A V≤2*(Dn+Rq) at hNv
  have hN:=mul_le_mul_of_nonneg_left hNv (by norm_num:0≤(4:ℝ))
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (r.scale_pos k).le)
  rw [show 2*(2*(Ec+Rq))=4*(Ec+Rq) by ring,show 2*(2*(Dc+Rq))=4*(Dc+Rq) by ring]
  exact add_le_add (add_le_add hN le_rfl) le_rfl

end YauGap.Recovery
