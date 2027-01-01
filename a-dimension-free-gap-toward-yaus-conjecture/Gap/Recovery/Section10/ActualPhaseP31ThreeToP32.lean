module
public import Gap.Recovery.Section10.ActualPhaseP31WedgeThreeReceiver
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
open ActualPhaseP18Data

set_option maxHeartbeats 2600000 in
theorem actual_P31_three_marker_to_P32 (j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ D≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(L:NNReal)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}(hJ:j≤J)
      (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (hTU:∀i∈P.indices,2*T≤(P.Q i).U)
      (hSmall:((16:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)*T^48≤1)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)(ℓ:ℕ)
      {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)
      {h:ℝ}(hh:h∈Ioc (0:ℝ) 1)(Y:ActualPhaseP32BaseData P hφ.continuous.measurable hφB h),
      let n:=(I k).dim;let s:=r.s k
      ∀(W:ℕ→Amb n→ℝ)(hW:∀i∈P.indices,Charge (W i))
      (hWL:∀i∈P.indices,W i=ᵐ[weighted (I k).ρ](P.Q i).weight)
      (hLaw:∀i∈P.indices,raw ((I k).ρ*W i)=(P.Q i).law)
      (Bwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
      {K₀ K₁ H:ℝ}(hK₀:0≤K₀)(hK₁:0≤K₁)(hH:0≤H)
      (hProj:∀q:Fin 3,∀β∈Ioc (0:ℝ) 1,recoveryBracket P.indices P.list.weight T
        (fun i t=>∫⁻x,ENNReal.ofReal (directionCost (zero_lt_two.trans_le (I k).dim_ge) (β*t) (I k).ρ (I k).A
          (W i*actualPhaseCenterBump (P.Q i) t) x (phaseP31WedgeMarker S ℓ q i t x))∂round n)≤ENNReal.ofReal K₀)
      (hGrad:ENNReal.ofReal s*recoveryBracket P.indices P.list.weight T
        (fun i t=>∫⁻x,ENNReal.ofReal (‖phaseP31WedgeMarker S ℓ 0 i t x‖^2)∂round n)≤ENNReal.ofReal K₁)
      (hFixed:∀q:Fin 3,q≠0→ENNReal.ofReal s*(∑i∈P.indices,P.list.weight i*
        (∫⁻x,ENNReal.ofReal (‖phaseP31WedgeMarker S ℓ q i 0 x‖^2)∂round n))≤ENNReal.ofReal K₁),
      let U m i t x:=∫v in shortDyadicFraction h m*t..h*t,
        fixedSpaceHeat n v (killingCurrent (weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t))) x
      (∀q:Fin 3,∀m:ℕ,recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
        (s*‖phaseP31WedgeMarker S ℓ q i t x‖^2*‖s⁻¹ • U m i t x‖^2)∂round n)≤ENNReal.ofReal H) →
      let M:=(2*K₀+3072*restrictedCoeff 1 64*(1+residence (1/256) 64)*K₁)/(c j*(3/16:ℝ)^4)
      recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
        (s*Y.unweightedWedgeCost S ℓ i t x)∂round n)≤ENNReal.ofReal (12*(H+D*h^(49/100:ℝ)*M)):=by
  obtain ⟨D,hD,hWedge⟩:=actual_P31_wedge_from_projection_transport j hj c hc hK
  refine ⟨D,hD,?_⟩
  intro I B r p L Nmin J k T α hJ P hTU hSmall δ C hδ S ℓ φ hφ hφB h hh Y n s W hW hWL hLaw Bwide K₀ K₁ H hK₀ hK₁ hH hProj hGrad hFixed U hTransport M
  obtain ⟨hM,hAngle⟩:=actual_P31_three_marker_projection_to_angle S ℓ hK (Finset.mem_Icc.mpr ⟨hj,hJ⟩) W hW hWL hLaw Bwide hK₀ hK₁ hProj hGrad hFixed
  let A:=2*(H+D*h^(49/100:ℝ)*M)
  have hA:0≤A:=mul_nonneg (by norm_num) (add_nonneg hH (mul_nonneg (mul_nonneg hD (Real.rpow_nonneg hh.1.le _)) hM))
  have he(q:Fin 3):recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
    (s*‖bivector (phaseP31WedgeMarker S ℓ q i t x) (roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t) x)‖^2)∂round n)≤ENNReal.ofReal A:=
    hWedge I r p L Nmin hJ P hTU hSmall S hφ hφB (phaseP31WedgeMarker S ℓ q) (phaseP31WedgeMarker_measurable S ℓ q) (phaseP31WedgeMarker_tangent S ℓ q)
      hh hM hH (hAngle q) (hTransport q)
  have h₀:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
    (s*‖bivector (S.second.G i (t,x)) (roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t) x)‖^2)∂round n)≤ENNReal.ofReal A:=by
    simpa [phaseP31WedgeMarker] using he 0
  have h₁:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
    (s*‖bivector (roundH2Gradient (P.O.signedDomain ℓ i) x) (roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t) x)‖^2)∂round n)≤ENNReal.ofReal A:=by
    simpa [phaseP31WedgeMarker] using he 1
  have h₂:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
    (s*‖bivector (roundH2Gradient (P.O.tailDomain ℓ i) x) (roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t) x)‖^2)∂round n)≤ENNReal.ofReal A:=by
    simpa [phaseP31WedgeMarker] using he 2
  exact (Y.three_wedge_to_P32 S ℓ hh.1.le hA hA hA h₀ h₁ h₂).trans_eq (by congr 1;unfold A;ring)
end YauGap.Recovery
