module
public import Gap.Recovery.Section10.ActualRetainedPhaseAnnulusComplete
public import Gap.Recovery.Section10.ActualRetainedPhaseAnnulusScoreUniform

public import Gap.Recovery.Section10.ActualPhaseScoreIntegrability

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval

namespace RecoveryRetainedSelection

set_option maxHeartbeats 3000000 in
theorem sec10_phase_annulus_score_complete_uniform (j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ C≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(L:NNReal)(Nmin:ℕ→ℕ)
      {J k:ℕ}{T α:ℝ}(hJ:j≤J)
      (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc),
      ∀i∈P.indices,∀t∈Ioc 0 T,
      2*t≤(P.Q i).U→
      ((16:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)*t^48≤1→
      ∀h∈Ioc (0:ℝ) 1,∀x:Amb (I k).dim,‖x‖=Real.sqrt (I k).dim→
      ∀ zband:ℤ,x∈dyadicBand (r.s k) (P.Q i).scale zband t→
      ∀ e:Amb (I k).dim ⊗[ℝ] Amb (I k).dim,‖e‖=1→
      ∀ z:Amb (I k).dim→ℝ,Measurable z→(∀y,|z y|≤1)→
      let n:=(I k).dim
      let A:=(I k).A
      let τ:=weighted (I k).ρ
      let g:=fun y=>activatedFactor K (P.ctx i t y)*z y
      let d:=fun ℓ=>∫y,kernel n ℓ x y*P.sec10Psi i t y*projectedLineGap n A e y∂τ
      let q:=fun ℓ=>∫y,normalScoreEnergy n A x ℓ y*P.sec10ScoreWeight i t y∂τ
      let l:=h*t
      ‖∫ℓ in l/2..l,lineComplement e (normalScoreVector n τ A g ℓ x)‖^2≤
        C*(r.s k)*h^(49/100:ℝ)*
          Real.exp (-(Real.log 2)^2*(zband:ℝ)^2/491520000)*
          ((∫ℓ in l/2..l,d ℓ)/l):=by
  obtain ⟨C,hC,hAnn⟩:=sec10_phase_annulus_score_uniform j hj c hc hK
  refine ⟨C,hC,?_⟩
  intro I B r p L Nmin J k T α hJ P
  have hj : j∈Finset.Icc 2 J:=Finset.mem_Icc.mpr ⟨hj,hJ⟩
  have hAnn:=hAnn I r p L Nmin hJ P
  intro i hi t ht hTU hsmall h hh x hx zband hband e he z hz hzB n A τ g d q l
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  have hl:0<l:=mul_pos hh.1 ht.1
  have hle:l/2≤l:=by linarith
  have hψ:MemLp (P.sec10Psi i t) 2 τ:=
    MemLp.of_bound (P.sec10Psi_measurable i t).aestronglyMeasurable 1
      (Eventually.of_forall fun y=>by
        change ‖activationEnlargement K (P.ctx i t y)‖≤1
        rw [Real.norm_of_nonneg (activationEnlargement_between K _).1]
        exact (activationEnlargement_between K _).2)
  have hw:MemLp (P.sec10ScoreWeight i t) 2 τ:=by
    have hWB:∀ᵐy∂τ,‖P.sec10ScoreWeight i t y‖≤
        ∑zz∈(P.Q i).indices,(P.Q i).c zz*((P.Q i).component zz).M^4:=by
      filter_upwards [((P.Q i).weight_bounded (r.scale_pos k).le).2.2] with y hy
      unfold sec10ScoreWeight
      by_cases hyB:y∈centralBand (1/8) 16 (r.s k) (P.Q i).scale t
      · rw [indicator_of_mem hyB,Real.norm_of_nonneg (((P.Q i).weight_bounded (r.scale_pos k).le).1 y)]
        exact hy
      · rw [indicator_of_notMem hyB,norm_zero]
        exact (((P.Q i).weight_bounded (r.scale_pos k).le).1 y).trans hy
    exact MemLp.of_bound (P.sec10ScoreWeight_measurable i t).aestronglyMeasurable _ hWB
  have hd:IntervalIntegrable d volume (l/2) l:=actual_phase_angle_integrable_time hn (I k).pair
    (x:=x) (e:=e) (half_pos hl) hle hψ
  have hq:IntervalIntegrable q volume (l/2) l:=actual_phase_score_integrable_time hn (I k).pair hx
    (half_pos hl) hle hw
  exact hAnn i hi t ht hTU hsmall h hh x hx zband hband e he z hz hzB hd hq

end RecoveryRetainedSelection

end YauGap.Recovery
