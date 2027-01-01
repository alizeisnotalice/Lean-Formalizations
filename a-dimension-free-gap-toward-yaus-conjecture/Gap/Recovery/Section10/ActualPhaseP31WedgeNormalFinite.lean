module
public import Gap.Recovery.Section10.ActualPhaseP31WedgeAnnulusBracket
public import Gap.Recovery.Section10.ActualPhaseP29NormalFinite
public import Gap.Recovery.Section10.PhaseNormCostBracketGeometric
public import Gap.Angular.ActualAngleComparison
public import Gap.Recovery.Section10.PhaseWedgeTensorMeas
public import Gap.Recovery.Section10.ActualPhaseOscillatingJet
public import Gap.Recovery.Section10.ActualPhaseP29NormalRow
public import Gap.Recovery.ActualPhaseP31AnnulusWedge
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
set_option maxHeartbeats 3000000 in
theorem actual_P31_wedge_normal_finite (j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ D≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(L:NNReal)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}(hJ:j≤J)
      (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (hTU:∀i∈P.indices,2*T≤(P.Q i).U)
      (hSmall:((16:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)*T^48≤1)
      {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
      (Y:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(hY:∀i∈P.indices,Measurable (Function.uncurry (Y i)))
      (hTan:∀i∈P.indices,∀ᵐt∂logTime T,∀ᵐx∂round (I k).dim,⟪Y i t x,x⟫_ℝ=0)
      {h:ℝ}(hh:h∈Ioc (0:ℝ) 1){M:ℝ}(hM:0≤M)
      (hAngle:∀β∈Ioc (0:ℝ) 1,recoveryBracket P.indices P.list.weight T
        (fun i t=>∫⁻x,ENNReal.ofReal (wedgeDensity (I k).dim (β*t) (I k).ρ (I k).A (P.sec10Psi i t) x (Y i t x))∂round (I k).dim)≤ENNReal.ofReal M)(m:ℕ),
      let n:=(I k).dim;let τ:=weighted (I k).ρ
      recoveryBracket P.indices P.list.weight T
        (fun i t=>∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Y i t x))
          (∑q∈Finset.range m,∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
            normalScoreVector n τ (I k).A (ActualPhaseP18Data.phaseOscillating (P:=P) φ i t) l x)‖^2)∂round n)≤
        ENNReal.ofReal (D*(r.s k)*h^(49/100:ℝ)*M):=by
  obtain ⟨D₀,hD₀,hAnn⟩:=actual_P31_wedge_annulus_bracket j hj c hc hK
  let b:ℝ:=(1/2:ℝ)^(49/200:ℝ)
  have hb:0<b:=Real.rpow_pos_of_pos (by norm_num) _
  have hb₁:b<1:=Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let D:=D₀*((1-b)⁻¹)^2
  refine ⟨D,by positivity,?_⟩
  intro I B r p L Nmin J k T α hJ P hTU hSmall φ hφ hφB Y hY hTan h hh M hM hAngle m n τ
  let s:=r.s k
  have hs:0<s:=r.scale_pos k
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let g:=ActualPhaseP18Data.phaseOscillating (P:=P) φ
  choose U hU hUE using fun (q i:ℕ)=>moving_phase_annulus_normal_borel hn (I k).pair
    (phaseOscillating_joint_measurable (P:=P) hφ i) (shortDyadicFraction_pos hh.1 q)
  let u q i t x:=bivector (sphereBivector n x (Y i t x)) (U q i (t,x))
  have hu:∀q i,i∈P.indices→Measurable (Function.uncurry (fun t x=>ENNReal.ofReal (‖u q i t x‖^2))):=by
    intro q i hi
    change Measurable (fun z:ℝ×Amb n=>ENNReal.ofReal (‖bivector (sphereBivector n z.2 (Y i z.1 z.2)) (U q i z)‖^2))
    exact phase_wedge_tensor_cost_measurable measurable_snd (hY i hi) (hU q i)
  have hPow (q:ℕ):(shortDyadicFraction h q)^(49/100:ℝ)=h^(49/100:ℝ)*(b^2)^q:=by
    have hB:b^2=(1/2:ℝ)^(49/100:ℝ):=by
      unfold b
      rw [←Real.rpow_mul_natCast (by norm_num:0≤(1/2:ℝ))]
      norm_num
    have he:(b^2)^q=((1/2:ℝ)^q)^(49/100:ℝ):=by
      rw [hB,←Real.rpow_mul_natCast (by norm_num:0≤(1/2:ℝ)),mul_comm,
        Real.rpow_natCast_mul (by norm_num:0≤(1/2:ℝ))]
    rw [he]
    unfold shortDyadicFraction
    rw [Real.mul_rpow hh.1.le (pow_nonneg (by norm_num) _)]

  have hA₀:0≤D₀*s*h^(49/100:ℝ)*M:=mul_nonneg (mul_nonneg (mul_nonneg hD₀ hs.le) (Real.rpow_nonneg hh.1.le _)) hM
  have hBin(q:ℕ):recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,
    ENNReal.ofReal (‖u q i t x‖^2)∂round n)≤ENNReal.ofReal (D₀*s*h^(49/100:ℝ)*M)*ENNReal.ofReal ((b^2)^q):=by
    let β:=shortDyadicFraction h q
    have hβ:β∈Ioc 0 1:=⟨shortDyadicFraction_pos hh.1 q,(shortDyadicFraction_le hh.1 q).trans hh.2⟩
    have he:=hAnn I r p L Nmin hJ P hTU hSmall hφ hφB Y hY hTan hβ hM hAngle
    rw [hPow q] at he
    rw [←ENNReal.ofReal_mul hA₀]
    refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>∫⁻x,
      ENNReal.ofReal (‖bivector (sphereBivector n x (Y i t x))
        (∫v in β*t/2..β*t,normalScoreVector n τ (I k).A (g i t) v x)‖^2)∂round n) ?_).trans ?_
    · intro i hi
      filter_upwards [Comparison.ae_time T] with t ht
      apply le_of_eq
      apply lintegral_congr
      intro x
      unfold u
      rw [hUE q i t ht.1 x]
    · exact he.trans_eq (by congr 1;ring)
  have he:=phase_norm_cost_bracket_geometric (round n) P.indices P.list.weight T u hu hb hb₁ hBin m
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>∫⁻x,
    ENNReal.ofReal (‖∑q∈Finset.range m,u q i t x‖^2)∂round n) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    apply le_of_eq
    apply lintegral_congr
    intro x
    simp only [u]
    simp_rw [←bivectorLinear_apply,←map_sum]
    simp_rw [show ∀q,U q i (t,x)=(∫v in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n τ (I k).A (g i t) v x) from fun q=>hUE q i t ht.1 x]
    rfl
  · exact he.trans_eq (by rw [←ENNReal.ofReal_pow (inv_nonneg.mpr (sub_nonneg.mpr hb₁.le)),←ENNReal.ofReal_mul hA₀];congr 1;unfold D;ring)
end YauGap.Recovery
