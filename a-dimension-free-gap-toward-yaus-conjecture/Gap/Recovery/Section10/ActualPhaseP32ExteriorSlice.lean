module
public import Gap.Recovery.Section10.ActualPhaseP32Exterior
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

namespace ActualPhaseP32BaseData
variable {φ:ℝ→ℝ}{hφ:Measurable φ}{hφB:∀v,|φ v|≤1}{h:ℝ}
variable (Y:ActualPhaseP32BaseData P hφ hφB h)



set_option maxHeartbeats 1600000 in
theorem coefficientSlice (S:ActualPhaseP18Data P δ C hδ) (ℓ:ℕ)(hℓ:0<ℓ)
    (hZero:∀l≥P.O.N ℓ,P.O.up ℓ l=0∧P.O.un ℓ l=0)
    {Φ ζ:ℝ→ℝ}(hΦ:ContDiff ℝ 2 Φ)(hζ:ContDiff ℝ 2 ζ)
    {D:ℝ}(hD:0≤D)(hΦB:∀v,|Φ v|≤D)(hζB:∀v,|ζ v|≤D)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ)(ht:0≤h*t):
    ∃ (q:Form (I k).dim)(d:Two (I k).dim),
      (q=ᵐ[round (I k).dim] fun x=>Y.coefficientForm S ℓ Φ ζ (x,i,t))∧
      (d=ᵐ[round (I k).dim] fun x=>Y.coefficientDerivative S ℓ Φ ζ (x,i,t))∧
      Exterior q d:=by
  let n:=(I k).dim
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let F:=S.second.domain i t
  let J₀:=P.O.signedDomain ℓ i
  let H₀:=P.O.tailDomain ℓ i
  let L₀:=phaseScaledGraph (P:=P) hφ hφB h i t
  let B:=CommonOrderObstacleFamily.coefficientFixedBound ℓ
  have hB:0≤B:=zero_le_one.trans (CommonOrderObstacleFamily.coefficientFixedBound_pos ℓ)
  have hFB:∀ᵐx∂round n,|roundH2Value F x|≤1:=by
    filter_upwards [(phaseProduct_slice S i hi t).1] with x hx
    rw [hx]
    unfold phaseProductValue
    simp only [if_pos hi]
    have hb:=(S.second.fields i hi).2.2.2.2.1 (t,x)
    rw [abs_of_nonneg hb.1]
    exact hb.2
  obtain ⟨hJB,hHB⟩:=P.O.coefficient_domain_bounds hℓ hZero i
  have hLB:=phaseScaledGraph_value_bound (P:=P) hφ hφB ht i
  let E:ℝ:=(r.s k)⁻¹*(h*t*(p k).upper)
  have hE:0≤E:=by
    by_contra he
    obtain ⟨x,hx⟩:=(hLB.and (round_support n)).exists
    exact (not_le_of_gt (lt_of_not_ge he)) ((abs_nonneg _).trans hx.1)
  have hχ:ContDiff ℝ 2 χ32:=(risingCutoff_smooth (1/3) (2/3)).of_le (by simp)
  have hχB (v:ℝ) (_:|v|≤1):|χ32 v|≤1:=by
    rw [abs_of_nonneg (risingCutoff_nonneg _ _ _)]
    exact risingCutoff_le_one _ _ _
  obtain ⟨q,d,hq,hd,hExt⟩:=phase_three_profile_exterior hn F J₀ H₀ L₀
    (by norm_num) hB hB hE (by norm_num) hD hD hFB (hJB.mono fun _ hx=>hx.1)
    (hHB.mono fun _ hx=>by rw [abs_of_nonneg hx.1.1];exact hx.1.2) hLB hχ hΦ hζ
    hχB (fun v _=>hΦB v) (fun v _=>hζB v)
  let M:=amplitudeLevel i
  have hExt':Exterior (M • q) (M • d):=exterior_iff_mem_closedGraph.mpr
    ((smoothExteriorGraph n).topologicalClosure.smul_mem M (exterior_iff_mem_closedGraph.mp hExt))
  refine ⟨M • q,M • d,?_,?_,hExt'⟩
  · filter_upwards [Lp.coeFn_smul M q,hq,(phaseProduct_slice S i hi t).1,Y.grad_ae i t ht] with x hm hq hF hL
    rw [hm,Pi.smul_apply,hq]
    unfold coefficientForm base phaseCoefficientValue weakProfile
    rw [hF,hL]
    simp only [smul_smul]
    congr 1
    dsimp only [M,J₀,H₀]
    ring
  · filter_upwards [Lp.coeFn_smul M d,hd,(phaseProduct_slice S i hi t).1,
      (phaseProduct_slice S i hi t).2,Y.grad_ae i t ht] with x hm hd hF hG hL
    rw [hm,Pi.smul_apply,hd]
    unfold coefficientDerivative phaseCoefficientValue phaseCoefficientGradient defectCoefficientGradient
      weakProfileGradient weakProfile
    rw [hF,hG,hL]
    congr 2
    simp only [smul_add,smul_smul]
    dsimp only [J₀,H₀]
    module
end ActualPhaseP32BaseData
end YauGap.Recovery
