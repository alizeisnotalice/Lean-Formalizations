module
public import Gap.Recovery.Section10.ActualPhaseP27Costs

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

/-- The actual pointwise quotient has a universal literal bound 4
because ψ≠0 forces f>1/2, while both vanish on the complementary region. -/
theorem nonoscRatio_literal (hK:0<K)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):
    |nonoscRatio (P:=P) i t x|≤4 ∧
    (P.sec10Psi i t x=0→nonoscRatio (P:=P) i t x=0):=by
  have hB:=nonoscMarker_bounds (P:=P) hK i t x
  have hψ:=activationEnlargement_between K (P.ctx i t x)
  have hz (h:P.sec10Psi i t x=0):nonoscRatio (P:=P) i t x=0:=by
    unfold nonoscRatio
    rw [le_antisymm (hB.2.trans_eq (by rw [h,mul_zero])) hB.1,zero_div]
  refine ⟨?_,hz⟩
  by_cases h:P.sec10Psi i t x=0
  · rw [hz h,abs_zero];norm_num
  · have hf:1/2<P.list.f i x:=by
      have hh:1/2<(P.ctx i t x) 0:=(activationEnlargement_support hK h).1.1
      change 1/2<r.a k x/amplitudeLevel i at hh
      change 1/2<(amplitudeLevel i)⁻¹*r.a k x
      simpa only [div_eq_mul_inv,mul_comm] using hh
    unfold nonoscRatio
    rw [abs_div,abs_of_nonneg hB.1,abs_of_pos (by linarith only [hf])]
    apply (div_le_iff₀ (by linarith only [hf])).2
    have hψ':P.sec10Psi i t x≤1:=hψ.2
    linarith only [hB.2,hψ',hf]

theorem p27Fisher_sum (hj:j∈Finset.Icc 2 J)(hK:0<K)
    (hTU:∀i∈P.indices,2*T≤(P.Q i).U)
    (hNorm:(graphClipNorm (p k) (I k).pair (r.s k)
      (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4)(hC:0≤C):
    let v:=c j*(1/4:ℝ)^4
    let W:=3*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,
       ENNReal.ofReal (currentFisher (I k).A (S.nonoscD₀ i t) (P.Q i).weight x)∂weighted (I k).ρ)≤
      ENNReal.ofReal ((2/v)*(10*C)+(2*4^2/v)*(W*4)):=by
  apply S.nonoscFisher_sum hj hK hTU hNorm (N:=4) (by norm_num) hC
  intro i hi t ht
  exact ⟨Eventually.of_forall fun x=>(nonoscRatio_literal (P:=P) hK i t x).1,
     Eventually.of_forall fun x=>(nonoscRatio_literal (P:=P) hK i t x).2⟩

end ActualPhaseP18Data
end YauGap.Recovery
