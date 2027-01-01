module
public import Gap.Recovery.Section10.ActualCommonM21AccumulatedAnnulus
public import Gap.Recovery.Section10.PhaseNormalSpatialGeometric
public import Gap.Angular.ShortDyadicPrimitive
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval
set_option maxHeartbeats 3500000 in
theorem actual_common_M21_accumulated_normal {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{κ:Type*}
      (I:Finset κ)(m:κ→ℝ≥0∞)(Q:κ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))(hs:0<s)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (W:κ→Amb n→ℝ)(hW:∀i∈I,Charge (W i))(hWL:∀i∈I,W i=ᵐ[weighted ρ](Q i).weight)
      {f:ℝ→ℝ}(hf:Continuous f)(hfB:∀v,|f v|≤1)(hSupp:∀v,f v≠0→c≤v∧v≤C)
      (B:∀i,Transport.Range (Q i) c C T)(J:∀i,ActualP31CommonJet (B i) f)
      {h:ℝ}(hh:h∈Ioc 0 1){M:ℝ}(hM:0≤M)
      (hAngle:∀β∈Ioc (0:ℝ) 1,
        (∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i) (commonScaleFactor (Q i) (fun v=>f v^2)))≤ENNReal.ofReal M)(N:ℕ),
      (∑i∈I,m i*(∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x
        (∑q∈Finset.range N,∫t,(∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
          normalScoreVector n (weighted ρ) A ((J i).val t) l x)∂logTime T))∂weighted ρ))≤
        ENNReal.ofReal (D*s*h^(49/100:ℝ)*M):=by
  obtain ⟨D,hD,hAnn⟩:=actual_common_M21_accumulated_annulus_bracket hc hcc
  let b:ℝ:=(1/2:ℝ)^(49/200:ℝ)
  have hb:0<b:=Real.rpow_pos_of_pos (by norm_num) _
  have hb₁:b<1:=Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let G:=D*((1-b)⁻¹)^2
  refine ⟨G,by positivity,?_⟩
  intro n hn ρ A s T p pair κ I m Q hs hSmall W hW hWL f hf hfB hSupp B J h hh M hM hAngle N
  let τ:=weighted ρ
  let g i:=(J i).val
  have hβ(q:ℕ):shortDyadicFraction h q∈Ioc (0:ℝ) 1:=⟨shortDyadicFraction_pos hh.1 q,(shortDyadicFraction_le hh.1 q).trans hh.2⟩
  choose U hU hUE hUI using fun q i=>actual_common_M21_annulus_fields (B i) (J i) (hβ q)
  let u q i x:=∫t,U q i (t,x)∂logTime T
  have hu(q:ℕ)(i:κ)(hi:i∈I):Measurable (u q i):=(hU q i).stronglyMeasurable.integral_prod_left'.measurable
  have he(q:ℕ)(i:κ)(x:Amb n):u q i x=∫t,(∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,normalScoreVector n τ A (g i t) l x)∂logTime T:=by
    unfold u
    apply integral_congr_ae
    filter_upwards [Comparison.ae_time T] with t ht
    exact hUE q i t ht.1 x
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
  have hBin(q:ℕ):(∑i∈I,m i*(∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x (u q i x))∂τ))≤
      ENNReal.ofReal (D*s*h^(49/100:ℝ)*M)*ENNReal.ofReal ((b^2)^q):=by
    let β:=shortDyadicFraction h q
    have hA:=hAnn hn I m Q hs hSmall W hW hWL hf hfB hSupp B J (hβ q) hM hAngle
    have hE:(∑i∈I,m i*(∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x (u q i x))∂τ))=
      ∑i∈I,m i*(∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x
        (∫t,(∫l in β*t/2..β*t,normalScoreVector n τ A (g i t) l x)∂logTime T))∂τ):=by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      apply lintegral_congr
      intro x
      rw [he]
    rw [hE]
    refine hA.trans_eq ?_
    rw [hPow q,←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hD hs.le) (Real.rpow_nonneg hh.1.le _)) hM)]
    congr 1;ring
  have hMain:=phase_normal_spatial_geometric hn pair I m u hu W (fun i hi=>(hW i hi).meas) (fun i hi=>(hW i hi).pos) hb hb₁ hBin N
  simp_rw [he] at hMain
  refine hMain.trans_eq ?_
  rw [←ENNReal.ofReal_pow (inv_nonneg.mpr (sub_nonneg.mpr hb₁.le)),←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hD hs.le) (Real.rpow_nonneg hh.1.le _)) hM)]
  congr 1;unfold G;ring
end YauGap.Recovery
