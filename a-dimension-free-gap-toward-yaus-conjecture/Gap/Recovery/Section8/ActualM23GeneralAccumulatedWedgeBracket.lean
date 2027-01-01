module
public import Gap.Recovery.Section8.ActualM23GeneralAccumulatedWedgeIntegral
public import Gap.Recovery.Section8.M23TimeSpatialMarginal
public import Gap.Recovery.Section10.PhaseWedgeJoint
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
set_option maxHeartbeats 4000000 in
theorem actual_M23_general_accumulated_wedge_bracket {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{κ ι:Type*}
      (I:Finset κ)(m:κ→ℝ≥0∞)(Q:κ→CommonPhysicalSources hn p pair s ι)(hs:0<s)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (B:∀i,Transport.Range (Q i) c C T){M₀:ℝ}(hM₀:0≤M₀)(J:∀i,M23GeneralSources (Q i) c C T M₀)
      (Y:κ→Amb n→Amb n)(hY:∀i∈I,Measurable (Y i))
      {b:ℝ}(hb:b∈Ioc 0 1){M:ℝ}(hM:0≤M)
      (hAngle:∀β∈Ioc (0:ℝ) 1,recoveryBracket I m T
        (fun i t=>∫⁻x,ENNReal.ofReal (wedgeDensity n (β*t) ρ A ((J i).v t) x (Y i x))∂round n)≤ENNReal.ofReal M),
      (∑i∈I,m i*(∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Y i x))
        (∫t,(∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A ((J i).g t) l x)∂logTime T)‖^2)∂round n))≤
          ENNReal.ofReal (M₀^2*D*s*b^(49/100:ℝ)*M):=by
  obtain ⟨D,hD,hRow⟩:=actual_M23_general_accumulated_wedge_integral hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair κ ι I m Q hs hSmall B M₀ hM₀ J Y hY b hb M hM hAngle
  let v i:=(J i).v
  let q i β t x:=wedgeDensity n (β*t) ρ A (v i t) x (Y i x)
  let U:=Ioc (b/2) b
  let ν:=volume.restrict U
  let μ:=logTime T
  let K:=M₀^2*D*s*b^(49/100:ℝ)/b
  have hK:0≤K:=div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M₀) hD) hs.le) (Real.rpow_nonneg hb.1.le _)) hb.1.le
  let a i β t:=∫⁻x,ENNReal.ofReal (q i β t x)∂round n
  have hqm(i:κ)(hi:i∈I):Measurable (fun e:(ℝ×ℝ)×Amb n=>q i e.1.1 e.1.2 e.2):=
    phase_wedge_density_joint pair (Y:=fun (_:ℝ) x=>Y i x) (J i).vm ((hY i hi).comp measurable_snd)
  have ham(i:κ)(hi:i∈I):Measurable (Function.uncurry (a i)):=(hqm i hi).ennreal_ofReal.lintegral_prod_right'
  have hRow'(i:κ)(hi:i∈I):
      (∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Y i x))
      (∫t,(∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A ((J i).g t) l x)∂μ)‖^2)∂round n)≤
      ENNReal.ofReal K*(∫⁻t,∫⁻β,a i β t∂ν∂μ):=by
    exact hRow hn (Q i) (B i) hSmall (J i) (Y i) (hY i hi) hb
  refine (Finset.sum_le_sum fun i hi=>mul_le_mul' le_rfl (hRow' i hi)).trans ?_
  have hFactor:(∑i∈I,m i*(ENNReal.ofReal K*(∫⁻t,∫⁻β,a i β t∂ν∂μ)))=
      ENNReal.ofReal K*recoveryBracket I m T (fun i t=>∫⁻β,a i β t∂ν):=by
    unfold recoveryBracket
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi;ac_rfl
  rw [hFactor]
  have hSwap:recoveryBracket I m T (fun i t=>∫⁻β,a i β t∂ν)=
    ∫⁻β,∑i∈I,m i*(∫⁻t,a i β t∂μ)∂ν:=by
    unfold recoveryBracket
    have hm(i:κ)(hi:i∈I):Measurable (fun β=>m i*(∫⁻t,a i β t∂μ)):=
      measurable_const.mul (ham i hi).lintegral_prod_right'
    rw [lintegral_finsetSum _ hm]
    apply Finset.sum_congr rfl
    intro i hi
    have hmi:Measurable (fun β=>∫⁻t,a i β t∂μ):=(ham i hi).lintegral_prod_right'
    rw [lintegral_const_mul _ hmi]
    congr 1
    have he:Measurable (fun q:ℝ×ℝ=>a i q.2 q.1):=(ham i hi).comp measurable_swap
    exact lintegral_lintegral_swap he.aemeasurable
  rw [hSwap]
  have hA:(∫⁻β,∑i∈I,m i*(∫⁻t,a i β t∂μ)∂ν)≤ENNReal.ofReal M*ν univ:=by
    rw [←lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
    exact hAngle β ⟨(half_pos hb.1).trans hβ.1,hβ.2.trans hb.2⟩
  refine (mul_le_mul' le_rfl hA).trans ?_
  have hν:ν univ=ENNReal.ofReal (b/2):=by
    unfold ν U
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    congr 1;ring
  rw [hν,←ENNReal.ofReal_mul hM,←ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  have he:K*(M*(b/2))=M₀^2*D*s*b^(49/100:ℝ)*M/2:=by unfold K;field_simp [hb.1.ne']
  rw [he]
  exact div_le_self (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M₀) hD) hs.le) (Real.rpow_nonneg hb.1.le _)) hM) (by norm_num)
end YauGap.Recovery
