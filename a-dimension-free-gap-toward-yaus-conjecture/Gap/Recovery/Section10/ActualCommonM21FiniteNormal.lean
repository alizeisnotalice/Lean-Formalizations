module
public import Gap.Recovery.Section10.ActualCommonM21AnnulusBracket
public import Gap.Recovery.Section10.PhaseNormalBracketGeometric
public import Gap.Angular.ShortDyadicPrimitive
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval
set_option maxHeartbeats 3500000 in
theorem actual_common_M21_finite_normal {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
      (I:Finset ℕ)(m:ℕ→ℝ≥0∞)(Q:ℕ→CommonPhysicalSources hn p pair s ι)(hs:0<s)
      (hT:∀i∈I,2*T≤(Q i).U)(hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (W:ℕ→Amb n→ℝ)(hW:∀i∈I,Charge (W i))(hWL:∀i∈I,W i=ᵐ[weighted ρ](Q i).weight)
      {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfB:∀v,f v∈Icc 0 1)(hSupp:∀v,f v≠0→c≤v∧v≤C)
      {h:ℝ}(hh:h∈Ioc 0 1){M:ℝ}(hM:0≤M)
      (hAngle:∀β∈Ioc (0:ℝ) 1,
        (∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i) (commonScaleFactor (Q i) f))≤ENNReal.ofReal M)
      (N:ℕ),
      recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x
        (∑q∈Finset.range N,∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
          normalScoreVector n (weighted ρ) A (commonM21Weight (Q i) (W i) f t) l x))∂weighted ρ)≤
        ENNReal.ofReal (D*s*h^(49/100:ℝ)*M):=by
  obtain ⟨D,hD,hAnn⟩:=actual_common_M21_annulus_bracket hc hcc
  let b:ℝ:=(1/2:ℝ)^(49/200:ℝ)
  have hb:0<b:=Real.rpow_pos_of_pos (by norm_num) _
  have hb₁:b<1:=Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let G:=D*((1-b)⁻¹)^2
  refine ⟨G,by positivity,?_⟩
  intro n hn ρ A s T p pair ι I m Q hs hT hSmall W hW hWL f hf hfB hSupp h hh M hM hAngle N
  let τ:=weighted ρ
  let g i:=commonM21Weight (Q i) (W i) f
  let V i (_:ℝ) x:=W i x
  have hV:∀i∈I,Measurable (Function.uncurry (V i)):=fun i hi=>(hW i hi).meas.comp measurable_snd
  have hV₀:∀i∈I,∀t x,‖x‖=Real.sqrt n→0≤V i t x:=fun i hi _ x hx=>(hW i hi).pos x hx
  have hgm(i:ℕ)(hi:i∈I):Measurable (Function.uncurry (g i)):=commonM21Weight_measurable (Q i) hs (hW i hi).meas hf
  let U q i := if hi:i∈I then Classical.choose (moving_phase_annulus_normal_borel hn pair (hgm i hi)
    (shortDyadicFraction_pos hh.1 q)) else fun _=>0
  let u q i t x:=U q i (t,x)
  have hu:∀q i,i∈I→Measurable (Function.uncurry (u q i)):=by
    intro q i hi
    unfold u U
    rw [dif_pos hi]
    exact (Classical.choose_spec (moving_phase_annulus_normal_borel hn pair (hgm i hi) (shortDyadicFraction_pos hh.1 q))).1
  have hUE(q i:ℕ)(hi:i∈I)(t:ℝ)(ht:0<t)(x:Amb n):
      u q i t x=∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,normalScoreVector n τ A (g i t) l x:=by
    unfold u U
    rw [dif_pos hi]
    exact (Classical.choose_spec (moving_phase_annulus_normal_borel hn pair (hgm i hi) (shortDyadicFraction_pos hh.1 q))).2 t ht x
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
  have hBin(q:ℕ):recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal
      (V i t x*roundBivectorStressQuad n A x (u q i t x))∂τ)≤
        ENNReal.ofReal (D*s*h^(49/100:ℝ)*M)*ENNReal.ofReal ((b^2)^q):=by
    let β:=shortDyadicFraction h q
    have hβ:β∈Ioc 0 1:=⟨shortDyadicFraction_pos hh.1 q,(shortDyadicFraction_le hh.1 q).trans hh.2⟩
    have he:=hAnn hn I m Q hs hT hSmall W hW hWL hf hfB hSupp hβ hM hAngle
    refine (recoveryBracket_mono_ae I m T (G:=fun i t=>∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x
        (∫l in β*t/2..β*t,normalScoreVector n τ A (g i t) l x))∂τ) ?_).trans ?_
    · intro i hi
      filter_upwards [Comparison.ae_time T] with t ht
      apply le_of_eq
      apply lintegral_congr
      intro x
      rw [hUE q i hi t ht.1 x]
    · rw [hPow q] at he
      rw [←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hD hs.le) (Real.rpow_nonneg hh.1.le _)) hM)]
      exact he.trans_eq (by congr 1;ring)
  have he:=phase_normal_bracket_geometric hn pair I m T u hu V hV hV₀ hb hb₁ hBin N
  refine (recoveryBracket_mono_ae I m T (G:=fun i t=>∫⁻x,ENNReal.ofReal
    (V i t x*roundBivectorStressQuad n A x (∑q∈Finset.range N,u q i t x))∂τ) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    apply le_of_eq
    apply lintegral_congr
    intro x
    simp_rw [show ∀q,u q i t x=(∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n τ A (g i t) l x) from fun q=>hUE q i hi t ht.1 x]
    rfl
  · exact he.trans_eq (by rw [←ENNReal.ofReal_pow (inv_nonneg.mpr (sub_nonneg.mpr hb₁.le)),
      ←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hD hs.le) (Real.rpow_nonneg hh.1.le _)) hM)];congr 1;unfold G;ring)
end YauGap.Recovery
