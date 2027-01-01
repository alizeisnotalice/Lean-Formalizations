module

public import Gap.Recovery.Section10.ActualRetainedMarkerHeat
public import Gap.Recovery.Section10.ActualWeightedProjectedScore

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct

namespace RecoveryRetainedSelection
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

def sec10ScoreWeight (i:ℕ)(t:ℝ)(y:Amb (I k).dim):ℝ:=
  (centralBand (1/8) 16 (r.s k) (P.Q i).scale t).indicator ((P.Q i).weight) y

/-- Exactly the source factor used in P29: |g|²/W≤C ψ, for either
real component, with the score factor using the actual larger central
band of the same common weight. No frequency-dependent coefficient. -/
theorem sec10_phase_score_source (hj:j∈Finset.Icc 2 J)(hK:0<K)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ){z:Amb (I k).dim→ℝ}(hz:∀y,|z y|≤1)
    (y:Amb (I k).dim):
    let g:=activatedFactor K (P.ctx i t y)*z y
    let W:=P.sec10ScoreWeight i t y
    let a:=c j*(1/4:ℝ)^4
    (g≠0→0<W)∧g^2/W≤a⁻¹*P.sec10Psi i t y:=by
  intro g W a
  have ha:0<a:=mul_pos (hc j) (by norm_num)
  have hψ:0≤P.sec10Psi i t y:=(activationEnlargement_between K _).1
  by_cases h:g=0
  · simp only [h,ne_eq,not_true_eq_false,false_implies,true_and,zero_pow (by decide : 2≠0),zero_div]
    exact mul_nonneg (inv_nonneg.mpr ha.le) hψ
  have hw:P.sec10w i t y≠0:=by
    intro h0
    apply h
    change risingCutoff (1/3) (2/3) (P.sec10w i t y)*z y=0
    rw [h0,risingCutoff_zero (by norm_num) (by norm_num),zero_mul]
  have hψ1:P.sec10Psi i t y=1:=activationEnlargement_one_of_activation_ne_zero hK hw
  obtain ⟨hBand,hLower⟩:=P.sec10Psi_support hj hK i hi t y (by simp [hψ1])
  have hW:W=(P.Q i).weight y:=Set.indicator_of_mem hBand _
  have hPos:0<W:=ha.trans_le (hW.symm ▸ hLower)
  have hG:|g|≤1:=by
    change |activatedFactor K (P.ctx i t y)*z y|≤1
    rw [abs_mul,show |activatedFactor K (P.ctx i t y)|=activatedFactor K (P.ctx i t y)
      from abs_of_nonneg (risingCutoff_nonneg _ _ _)]
    exact mul_le_one₀ (risingCutoff_le_one _ _ _) (abs_nonneg _) (hz y)
  refine ⟨fun _=>hPos,?_⟩
  rw [hψ1,mul_one,←one_div]
  exact (div_le_div_of_nonneg_right (by rw [←sq_abs];exact pow_le_one₀ (abs_nonneg _) hG) hPos.le).trans
    (div_le_div_of_nonneg_left zero_le_one ha (hW.symm ▸ hLower))

end RecoveryRetainedSelection

end YauGap.Recovery
