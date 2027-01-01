module
public import Gap.Recovery.Section8.ActualM23BeforeWedgeAnnulusBracket
public import Gap.Recovery.Section8.M23NormCostBracketGeometric
public import Gap.Recovery.Section10.ActualPhaseMovingNormalBorel
public import Gap.Recovery.Section10.PhaseWedgeTensorMeas
public import Gap.Recovery.Section8.ActualM23GeneralSources
public import Gap.Recovery.Section10.PhaseWedgeTime
public import Gap.Recovery.Section10.PhaseWedgeJoint
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
set_option maxHeartbeats 3500000 in
theorem actual_M23_before_wedge_finite {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{κ ι:Type*}
      (I:Finset κ)(m:κ→ℝ≥0∞)(Q:κ→CommonPhysicalSources hn p pair s ι)(hs:0<s)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (B:∀i,Transport.Range (Q i) c C T){M₀:ℝ}(hM₀:0≤M₀)(J:∀i,M23GeneralSources (Q i) c C T M₀)
      (Y:κ→ℝ→Amb n→Amb n)(hY:∀i∈I,Measurable (Function.uncurry (Y i)))
      (hTan:∀i∈I,∀ᵐt∂logTime T,∀ᵐx∂round n,⟪Y i t x,x⟫_ℝ=0)
      {h:ℝ}(hh:h∈Ioc (0:ℝ) 1){M:ℝ}(hM:0≤M)
      (hAngle:∀β∈Ioc (0:ℝ) 1,recoveryBracket I m T
        (fun i t=>∫⁻x,ENNReal.ofReal (wedgeDensity n (β*t) ρ A ((J i).v t) x (Y i t x))∂round n)≤ENNReal.ofReal M)(N:ℕ),
      recoveryBracket I m T
        (fun i t=>∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Y i t x))
          (∑q∈Finset.range N,∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,normalScoreVector n (weighted ρ) A ((J i).g t) l x)‖^2)∂round n)≤
        ENNReal.ofReal (M₀^2*D*s*h^(49/100:ℝ)*M):=by
  obtain ⟨D₀,hD₀,hAnn⟩:=actual_M23_before_wedge_annulus_bracket hc hcc
  let b:ℝ:=(1/2:ℝ)^(49/200:ℝ)
  have hb:0<b:=Real.rpow_pos_of_pos (by norm_num) _
  have hb₁:b<1:=Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let D:=D₀*((1-b)⁻¹)^2
  refine ⟨D,by positivity,?_⟩
  intro n hn ρ A s T p pair κ ι I m Q hs hSmall B M₀ hM₀ J Y hY hTan h hh M hM hAngle N
  let τ:=weighted ρ
  let g i:=(J i).g
  choose U hU hUE using fun (q:ℕ)(i:κ)=>moving_phase_annulus_normal_borel hn pair
    (J i).gm (shortDyadicFraction_pos hh.1 q)
  let u q i t x:=bivector (sphereBivector n x (Y i t x)) (U q i (t,x))
  have hu:∀q i,i∈I→Measurable (Function.uncurry (fun t x=>ENNReal.ofReal (‖u q i t x‖^2))):=by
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

  have hA₀:0≤M₀^2*D₀*s*h^(49/100:ℝ)*M:=mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M₀) hD₀) hs.le) (Real.rpow_nonneg hh.1.le _)) hM
  have hBin(q:ℕ):recoveryBracket I m T (fun i t=>∫⁻x,
    ENNReal.ofReal (‖u q i t x‖^2)∂round n)≤ENNReal.ofReal (M₀^2*D₀*s*h^(49/100:ℝ)*M)*ENNReal.ofReal ((b^2)^q):=by
    let β:=shortDyadicFraction h q
    have hβ:β∈Ioc 0 1:=⟨shortDyadicFraction_pos hh.1 q,(shortDyadicFraction_le hh.1 q).trans hh.2⟩
    have he:=hAnn hn I m Q hs hSmall B hM₀ J Y hY hTan hβ hM hAngle
    rw [hPow q] at he
    rw [←ENNReal.ofReal_mul hA₀]
    refine (recoveryBracket_mono_ae I m T (G:=fun i t=>∫⁻x,
      ENNReal.ofReal (‖bivector (sphereBivector n x (Y i t x))
        (∫v in β*t/2..β*t,normalScoreVector n τ A (g i t) v x)‖^2)∂round n) ?_).trans ?_
    · intro i hi
      filter_upwards [Comparison.ae_time T] with t ht
      apply le_of_eq
      apply lintegral_congr
      intro x
      unfold u
      rw [hUE q i t ht.1 x]
    · exact he.trans_eq (by congr 1;ring)
  have he:=M23_norm_cost_bracket_geometric (round n) I m T u hu hb hb₁ hBin N
  refine (recoveryBracket_mono_ae I m T (G:=fun i t=>∫⁻x,
    ENNReal.ofReal (‖∑q∈Finset.range N,u q i t x‖^2)∂round n) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    apply le_of_eq
    apply lintegral_congr
    intro x
    simp only [u]
    simp_rw [←bivectorLinear_apply,←map_sum]
    simp_rw [show ∀q,U q i (t,x)=(∫v in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n τ A (g i t) v x) from fun q=>hUE q i t ht.1 x]
    rfl
  · exact he.trans_eq (by rw [←ENNReal.ofReal_pow (inv_nonneg.mpr (sub_nonneg.mpr hb₁.le)),←ENNReal.ofReal_mul hA₀];congr 1;unfold D;ring)
end YauGap.Recovery
