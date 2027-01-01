module
public import Gap.Recovery.ActualPhaseLocalizedMultiplier
public import Gap.Recovery.Section10.ActualPhaseResidualDual
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 2500000
open ActualPhaseP18Data

/-- All three genuine P26 residual-source dual costs for q=e Ξ,
with the same actual regularized graph and the original multiplier,
uniformly in δ. The remaining row factor is the true intrinsic energy
of Ξ and the original w form costs, not an assumed abstract bound. -/
theorem selected_phase_localized_residual_dual
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K)
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ){N ℓ:ℝ}(hN:0≤N)(hℓ:0<ℓ)
    (hφB:∀ v,|φ v|≤1)(hφD:∀ v,|deriv φ v|≤N):
    ∃ R≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(hδ₁:δ≤1)(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T)(ht₁:t≤1),
      let n:=(I k).dim
      let hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
      let U:=S.second.domain i t
      let w:=P.sec10w i t
      let dw:=S.wJets.d i t
      let m:=S.localizedXi φ ℓ i t
      let dm:=S.localizedXiD φ ℓ i t
      let e:=roundH2Value U-w
      let de:=roundH2Gradient U-dw
      let q:=m*e
      let dq x:=e x • dm x+m x • de x
      let J₀:=r.s k*(∫x,‖dw x‖^2∂round n)+(∫x,⟪(I k).A x (dw x),dw x⟫_ℝ∂weighted (I k).ρ)+
        (∫x,⟪(I k).A x (dm x),dm x⟫_ℝ∂weighted (I k).ρ)
      let D:=R*δ*(r.s k)*J₀
      normalDefect (I k).ρ (I k).A q≤D∧
      (∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→(∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
        (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A dq) Y)^2≤D*roundFieldCost n t Y)∧
      ∃ hq:VolumeHOne q dq,∀Y:Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
        (roundRankThreePair n (weakAnnulusNormalCurl hn (I k).pair (hq.1.toLp q) (hq.2.1.toLp dq)) Y)^2≤
          D*(∫x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n):=by
  obtain ⟨H,hH,hHeat⟩:=selected_actual_residual_multiplier L j hj c hc hK
  obtain ⟨D₀,C₀,hD₀,hC₀,hM⟩:=selected_phase_localized_Xi_multiplier L j hj c hc hK hφ hN hℓ hφB hφD
  obtain ⟨R,hR,hD⟩:=actual_residual_dual_budget hD₀ hC₀ hH
  refine ⟨R,hR,?_⟩
  intro I B r p Nmin J k T α hJ P IN δ C hδ hδ₁ S i hi t ht ht₁ n hn U w dw m dm e de q dq J₀ D
  obtain ⟨hw,_,_,hHeat, _⟩:=hHeat I r p Nmin hJ P IN S i hi ht
  obtain ⟨hmB,hMul⟩:=hM I r p Nmin hJ P IN hδ₁ S i hi ht
  have hm:=S.localizedXi_jet hφ hℓ i hi ht
  have hW:S.second.W i t=ᵐ[weighted (I k).ρ] w:=by
    change S.second.W i t=ᵐ[weighted (I k).ρ] (fun x=>activationWeight K (P.ctx i t x))
    exact (S.second.fields i hi).2.2.2.2.2.2.1 t
  have hwB:∀ᵐx∂round n,w x∈Icc 0 1:=Eventually.of_forall fun x=>activationWeight_le_one K (P.ctx i t x)
  have hE:=weak_stress_energy_integrable (I k).pair ((hm.2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le)
  exact hD (I k).dim_ge (p k) (I k).pair (r.scale_pos k) ⟨hδ,hδ₁⟩ ⟨ht.1,ht₁⟩ (S.second.W i t) hW
    hw hwB hm (Eventually.of_forall hmB) hE hHeat (fun {η} hη=>by simpa only [mul_comm (η _ ^2)] using hMul η hη)
end YauGap.Recovery
