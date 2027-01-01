module

public import Gap.Recovery.Section10.ActualPhaseMarkerDerivative

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

namespace ActualPhaseSecondMarkerData
variable (D:ActualPhaseSecondMarkerData P δ C hδ)

theorem sec10Marker_gradient_budget :
    recoveryBracket P.indices P.list.weight T (fun i t=>
      ∫⁻x,ENNReal.ofReal (r.s k*‖D.G i (t,x)‖^2)∂round (I k).dim)≤ENNReal.ofReal C:=by
  let n:=(I k).dim
  let s:=r.s k
  let V:=weightedH2Value (p k)
  let E:=physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>
    ENNReal.ofReal (‖V (D.domain i t)‖^2+s*‖roundH2Gradient (D.domain i t)‖^2+
      E (roundH2Gradient (D.domain i t)))) ?_).trans D.formBudget
  intro i hi
  filter_upwards [] with t
  have hG:=((D.fields i hi).2.2.2.2.2.2.2 t).2.1
  have hCost:(∫⁻ x,ENNReal.ofReal (s*‖D.G i (t,x)‖^2)∂round n)=
      ENNReal.ofReal (s*‖roundH2Gradient (D.domain i t)‖^2):=by
    rw [hilbert_Lp_normSq,←integral_const_mul,ofReal_integral_eq_lintegral_ofReal
      (((Lp.memLp (roundH2Gradient (D.domain i t))).integrable_norm_pow (p:=2) (by norm_num)).const_mul s)
      (Eventually.of_forall fun _=>mul_nonneg (r.scale_pos k).le (sq_nonneg _))]
    apply lintegral_congr_ae
    filter_upwards [hG] with x hx
    change roundH2Gradient (D.domain i t) x=D.G i (t,x) at hx
    rw [hx]
  rw [hCost]
  apply ENNReal.ofReal_le_ofReal
  have hE:=D.domain_stress_nonneg i hi t
  change 0≤E (roundH2Gradient (D.domain i t)) at hE
  linarith only [sq_nonneg ‖V (D.domain i t)‖,hE]

/-- The original overlap of P18 controls the normalized amplitude derivative
after second-marker smoothing. The exact M_i² cancels the normalized f
derivative M_i^{-2}, before spatial integration; no support of smoothed F
is asserted. -/
theorem sec10Marker_amplitude_overlap :
    recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal (D.F i (t,x)*((amplitudeLevel i)⁻¹)^2*
        (r.s k*‖gradS (r.a k) x‖^2))∂round (I k).dim)≤
      (2*ENNReal.ofReal (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)))*
      (∫⁻x,ENNReal.ofReal (r.s k*‖gradS (r.a k) x‖^2)∂round (I k).dim):=by
  let n:=(I k).dim
  let s:=r.s k
  let V x:=ENNReal.ofReal (s*‖gradS (r.a k) x‖^2)
  let F i t x:=ENNReal.ofReal (D.F i (t,x))
  let H:=2*ENNReal.ofReal (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48))
  let _ : SFinite (logTime T):=by unfold logTime;infer_instance
  have hV:Measurable V:=(((contDiff_gradS (r.smooth k).2.1).continuous.measurable.norm.pow_const 2).const_mul s).ennreal_ofReal
  have hF (i:ℕ)(hi:i∈P.indices):Measurable (Function.uncurry (F i)):=(D.fields i hi).1.ennreal_ofReal
  have hF₀(i:ℕ)(hi:i∈P.indices)(t:ℝ)(x:Amb n):0≤D.F i (t,x):=
    ((D.fields i hi).2.2.2.2.1 _).1
  have hL (i:ℕ)(hi:i∈P.indices):
      P.list.weight i*(∫⁻t,∫⁻x,ENNReal.ofReal (D.F i (t,x)*((amplitudeLevel i)⁻¹)^2*
        (s*‖gradS (r.a k) x‖^2))∂round n∂logTime T)=
        ∫⁻x,V x*(∫⁻t,F i t x∂logTime T)∂round n:=by
    have hm:Measurable (fun z:ℝ×Amb n=>F i z.1 z.2*V z.2):=
      (hF i hi).mul (hV.comp measurable_snd)
    let b:=ENNReal.ofReal (((amplitudeLevel i)⁻¹)^2)
    have he:∀t x,ENNReal.ofReal (D.F i (t,x)*((amplitudeLevel i)⁻¹)^2*
        (s*‖gradS (r.a k) x‖^2))=b*(F i t x*V x):=by
      intro t x
      rw [ENNReal.ofReal_mul (mul_nonneg (hF₀ i hi t x) (sq_nonneg _)),ENNReal.ofReal_mul (hF₀ i hi t x)]
      dsimp [F,V,b];ac_rfl
    simp_rw [he]
    have hRow (t:ℝ):Measurable (fun x=>F i t x*V x):=hm.comp (measurable_const.prodMk measurable_id)
    have hRowM:Measurable (fun t=>∫⁻x,F i t x*V x∂round n):=hm.lintegral_prod_right'
    have hInt(t:ℝ):(∫⁻x,b*(F i t x*V x)∂round n)=b*(∫⁻x,F i t x*V x∂round n):=lintegral_const_mul _ (hRow t)
    simp_rw [hInt]
    rw [lintegral_const_mul _ hRowM,←mul_assoc]
    have hb:P.list.weight i*b=1:=by
      change ENNReal.ofReal (amplitudeLevel i)^2*ENNReal.ofReal (((amplitudeLevel i)⁻¹)^2)=1
      rw [←ENNReal.ofReal_pow (amplitudeLevel_pos i).le,←ENNReal.ofReal_mul (sq_nonneg _),
        ←mul_pow,mul_inv_cancel₀ (amplitudeLevel_pos i).ne',one_pow,ENNReal.ofReal_one]
    rw [hb,one_mul,lintegral_lintegral_swap hm.aemeasurable]
    apply lintegral_congr
    intro x
    have hFx:Measurable (fun t=>F i t x):=(hF i hi).comp (measurable_id.prodMk measurable_const)
    simp_rw [mul_comm (F i _ x) (V x)]
    rw [lintegral_const_mul _ hFx]
  change recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (D.F i (t,x)*((amplitudeLevel i)⁻¹)^2*
        (s*‖gradS (r.a k) x‖^2))∂round n)≤H*(∫⁻x,V x∂round n)
  unfold recoveryBracket
  rw [Finset.sum_congr rfl hL,←lintegral_finsetSum]
  · calc
      _ ≤ ∫⁻x,H*V x∂round n:=by
        apply lintegral_mono_ae
        filter_upwards [D.overlap] with x hx
        have hsum:(∑ i∈P.indices,∫⁻t,F i t x∂logTime T)≤H:=
          (Finset.sum_le_sum fun i hi=>lintegral_mono fun t=>ENNReal.ofReal_le_ofReal
            (le_add_of_nonneg_left (activationWeight_le_one K (P.ctx i t x)).1)).trans hx
        rw [←Finset.mul_sum,mul_comm H]
        exact mul_le_mul' le_rfl hsum
      _ = _:=lintegral_const_mul _ hV
  · intro i hi
    exact hV.mul ((hF i hi).lintegral_prod_left')

/-- Total true rδ volume-gradient cost. The coefficient in front of the
second-marker energy and the original response volume involve only
the two fixed scalar cutoff derivative bounds and the P18 overlap. -/
theorem sec10Marker_total_gradient_budget
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀x,φ x∈Icc 0 1)
    {A₀ A₁:ℝ}(hA₀:0≤A₀)(hA₁:0≤A₁)
    (hDχ:∀v,|deriv (risingCutoff (1/3) (2/3)) v|≤A₀)
    (hDφ:∀v,|deriv φ v|≤A₁):
    recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (r.s k*‖D.displacementMarkerGradient φ i t x‖^2)∂round (I k).dim)≤
    ENNReal.ofReal (2*A₀^2)*ENNReal.ofReal C+
    ENNReal.ofReal (6*A₁^2)*(2*ENNReal.ofReal (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)))*
      (∫⁻x,ENNReal.ofReal (r.s k*‖gradS (r.a k) x‖^2)∂round (I k).dim):=by
  let n:=(I k).dim
  let s:=r.s k
  let X i t:=∫⁻x,ENNReal.ofReal (s*‖D.G i (t,x)‖^2)∂round n
  let Y i t:=∫⁻x,ENNReal.ofReal (D.F i (t,x)*((amplitudeLevel i)⁻¹)^2*
    (s*‖gradS (r.a k) x‖^2))∂round n
  let a₀:=2*A₀^2
  let a₁:=6*A₁^2
  have ha₀:0≤a₀:=by dsimp [a₀];positivity
  have ha₁:0≤a₁:=by dsimp [a₁];positivity
  have hs:0≤s:=(r.scale_pos k).le
  have hXm (i:ℕ)(hi:i∈P.indices):Measurable (X i):=
    ((((D.fields i hi).2.1.norm.pow_const 2).const_mul s).ennreal_ofReal).lintegral_prod_right'
  have hYm (i:ℕ)(hi:i∈P.indices):Measurable (Y i):=
    ((((D.fields i hi).1.mul_const (((amplitudeLevel i)⁻¹)^2)).mul
      ((((contDiff_gradS (r.smooth k).2.1).continuous.measurable.norm.pow_const 2).const_mul s).comp measurable_snd)).ennreal_ofReal).lintegral_prod_right'
  refine (recoveryBracket_mono_ae P.indices P.list.weight T
    (G:=fun i t=>ENNReal.ofReal a₀*X i t+ENNReal.ofReal a₁*Y i t) ?_).trans ?_
  · intro i hi;filter_upwards [] with t
    let G x:=ENNReal.ofReal (s*‖D.G i (t,x)‖^2)
    let F x:=ENNReal.ofReal (D.F i (t,x)*((amplitudeLevel i)⁻¹)^2*(s*‖gradS (r.a k) x‖^2))
    have hmG:Measurable G:=(((D.fields i hi).2.1.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2
      |>.const_mul s).ennreal_ofReal
    have hmF:Measurable F:=((((D.fields i hi).1.comp (measurable_const.prodMk measurable_id)).mul_const
      (((amplitudeLevel i)⁻¹)^2)).mul (((contDiff_gradS (r.smooth k).2.1).continuous.measurable.norm.pow_const 2).const_mul s)).ennreal_ofReal
    calc
      _ ≤ ∫⁻x,ENNReal.ofReal a₀*G x+ENNReal.ofReal a₁*F x∂round n:=by
        apply lintegral_mono
        intro x
        have hF₀:=((D.fields i hi).2.2.2.2.1 (t,x)).1
        have hG₀:0≤s*‖D.G i (t,x)‖^2:=mul_nonneg hs (sq_nonneg _)
        have hY₀:0≤D.F i (t,x)*((amplitudeLevel i)⁻¹)^2*(s*‖gradS (r.a k) x‖^2):=
          mul_nonneg (mul_nonneg hF₀ (sq_nonneg _)) (mul_nonneg hs (sq_nonneg _))
        change ENNReal.ofReal (s*‖D.displacementMarkerGradient φ i t x‖^2)≤_
        change ENNReal.ofReal (s*‖D.displacementMarkerGradient φ i t x‖^2)≤ENNReal.ofReal a₀*G x+ENNReal.ofReal a₁*F x
        unfold G F
        rw [←ENNReal.ofReal_mul ha₀,←ENNReal.ofReal_mul ha₁,
          ←ENNReal.ofReal_add (mul_nonneg ha₀ hG₀) (mul_nonneg ha₁ hY₀)]
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_left (D.displacementMarkerGradient_point hφ hφB hA₀ hA₁ hDχ hDφ i hi t x) hs).trans_eq
          (by dsimp [a₀,a₁,s];ring)
      _ = _ :=by
        rw [lintegral_add_left (hmG.const_mul _),lintegral_const_mul _ hmG,lintegral_const_mul _ hmF]
  · rw [recoveryBracket_add _ _ _ (F:=fun i t=>ENNReal.ofReal a₀*X i t)
      (G:=fun i t=>ENNReal.ofReal a₁*Y i t) (fun i hi=>(hXm i hi).const_mul _),
      recoveryBracket_const_mul _ _ _ hXm,recoveryBracket_const_mul _ _ _ hYm]
    exact add_le_add (mul_le_mul' le_rfl D.sec10Marker_gradient_budget)
      ((mul_le_mul' le_rfl D.sec10Marker_amplitude_overlap).trans_eq (by dsimp [a₁];ac_rfl))

end ActualPhaseSecondMarkerData

end YauGap.Recovery
