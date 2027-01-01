module
public import Gap.Recovery.Section8.ActualM23GeneralAccumulatedWedgeBracket
public import Gap.Recovery.Section8.M23NormCostSpatialGeometricNoMeas
public import Gap.Recovery.Section10.PhaseWedgeTensorMeas
public import Gap.Angular.ShortDyadicPrimitive
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval
set_option maxHeartbeats 3500000 in
theorem actual_M23_general_accumulated_wedge_finite {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{κ ι:Type*}
      (I:Finset κ)(m:κ→ℝ≥0∞)(Q:κ→CommonPhysicalSources hn p pair s ι)(hs:0<s)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
            (B:∀i,Transport.Range (Q i) c C T){M₀:ℝ}(hM₀:0≤M₀)(J:∀i,M23GeneralSources (Q i) c C T M₀)
      (Y:κ→Amb n→Amb n)(hY:∀i∈I,Measurable (Y i))
      {h:ℝ}(hh:h∈Ioc 0 1){M:ℝ}(hM:0≤M)
      (hAngle:∀β∈Ioc (0:ℝ) 1,
        recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal (wedgeDensity n (β*t) ρ A ((J i).v t) x (Y i x))∂round n)≤ENNReal.ofReal M)(N:ℕ),
      (∑i∈I,m i*(∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Y i x))
        (∑q∈Finset.range N,∫t,(∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
          normalScoreVector n (weighted ρ) A ((J i).g t) l x)∂logTime T)‖^2)∂round n))≤
        ENNReal.ofReal (M₀^2*D*s*h^(49/100:ℝ)*M):=by
  obtain ⟨D,hD,hAnn⟩:=actual_M23_general_accumulated_wedge_bracket hc hcc
  let b:ℝ:=(1/2:ℝ)^(49/200:ℝ)
  have hb:0<b:=Real.rpow_pos_of_pos (by norm_num) _
  have hb₁:b<1:=Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let G:=D*((1-b)⁻¹)^2
  refine ⟨G,by positivity,?_⟩
  intro n hn ρ A s T p pair κ ι I m Q hs hSmall B M₀ hM₀ J Y hY h hh M hM hAngle N
  let τ:=weighted ρ
  let g i:=(J i).g
  have hβ(q:ℕ):shortDyadicFraction h q∈Ioc (0:ℝ) 1:=⟨shortDyadicFraction_pos hh.1 q,(shortDyadicFraction_le hh.1 q).trans hh.2⟩
  choose U hU hUE hUI using fun q i=>actual_M23_general_annulus_fields (B i) (J i) (hβ q)
  let u q i x:=∫t,U q i (t,x)∂logTime T
  let w q i x:=bivector (sphereBivector n x (Y i x)) (u q i x)
  have hu(q:ℕ)(i:κ)(hi:i∈I):Measurable (u q i):=(hU q i).stronglyMeasurable.integral_prod_left'.measurable
  have hw(q:ℕ)(i:κ)(hi:i∈I):Measurable (fun x=>ENNReal.ofReal (‖w q i x‖^2)):=
    phase_wedge_tensor_cost_measurable measurable_id (hY i hi) (hu q i hi)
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
  have hBin(q:ℕ):(∑i∈I,m i*(∫⁻x,ENNReal.ofReal (‖w q i x‖^2)∂round n))≤
      ENNReal.ofReal (M₀^2*D*s*h^(49/100:ℝ)*M)*ENNReal.ofReal ((b^2)^q):=by
    let β:=shortDyadicFraction h q
    have hA:=hAnn hn I m Q hs hSmall B hM₀ J Y hY (hβ q) hM hAngle
    have hE:(∑i∈I,m i*(∫⁻x,ENNReal.ofReal (‖w q i x‖^2)∂round n))=
      ∑i∈I,m i*(∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Y i x))
        (∫t,(∫l in β*t/2..β*t,normalScoreVector n τ A (g i t) l x)∂logTime T)‖^2)∂round n):=by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      apply lintegral_congr
      intro x
      unfold w
      rw [he]
    rw [hE]
    refine hA.trans_eq ?_
    rw [hPow q,←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M₀) hD) hs.le) (Real.rpow_nonneg hh.1.le _)) hM)]
    congr 1;ring
  have hMain:=M23_norm_cost_spatial_geometric_nomspace (round n) I m w hw hb hb₁ hBin N
  have hE(i:κ)(x:Amb n):bivector (sphereBivector n x (Y i x))
      (∑q∈Finset.range N,∫t,(∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
          normalScoreVector n τ A (g i t) l x)∂logTime T)=∑q∈Finset.range N,w q i x:=by
    unfold w
    simp_rw [he,←bivectorLinear_apply,←map_sum]
  refine le_trans ?_ (hMain.trans_eq ?_)
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    apply lintegral_congr
    intro x
    rw [hE]
  · rw [←ENNReal.ofReal_pow (inv_nonneg.mpr (sub_nonneg.mpr hb₁.le)),←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M₀) hD) hs.le) (Real.rpow_nonneg hh.1.le _)) hM)]
    congr 1;unfold G;ring
end YauGap.Recovery
