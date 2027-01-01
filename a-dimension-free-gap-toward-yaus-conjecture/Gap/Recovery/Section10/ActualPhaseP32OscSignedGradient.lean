module

public import Gap.Recovery.Section10.ActualPhaseMovementGradientBound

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

theorem displacementMarkerGradient_abs_point {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)
    (hφB:∀x,|φ x|≤1)
    {A₀ A₁:ℝ}(hA₀:0≤A₀)(hA₁:0≤A₁)
    (hDχ:∀v,|deriv (risingCutoff (1/3) (2/3)) v|≤A₀)
    (hDφ:∀v,|deriv φ v|≤A₁)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ)(x:Amb (I k).dim):
    ‖D.displacementMarkerGradient φ i t x‖^2≤
      2*A₀^2*‖D.G i (t,x)‖^2+
      6*A₁^2*D.F i (t,x)*((amplitudeLevel i)⁻¹)^2*‖gradS (r.a k) x‖^2:=by
  let f:=P.list.f i
  let F:=D.F i (t,x)
  let G:=D.G i (t,x)
  let χ:=risingCutoff (1/3) (2/3)
  let X:=φ (f x) • (deriv χ F • G)
  let Y:=χ F • gradS (φ ∘ f) x
  have hF:F∈Icc (0:ℝ) 1:=(D.fields i hi).2.2.2.2.1 (t,x)
  have hχF:0≤χ F:=risingCutoff_nonneg _ _ _
  have hχF₁:χ F≤1:=risingCutoff_le_one _ _ _
  have hχF2:(χ F)^2≤3*F:=by
    by_cases hsmall:F≤1/3
    · rw [show χ F=0 from risingCutoff_zero (by norm_num) hsmall]
      simpa using (mul_nonneg (by norm_num : (0:ℝ)≤3) hF.1)
    · have hbig:1<3*F:=by linarith
      exact (pow_le_one₀ hχF hχF₁).trans hbig.le
  have hX:‖X‖^2≤A₀^2*‖G‖^2:=by
    unfold X
    rw [norm_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) (hφB _))).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hDχ _) 2) (sq_nonneg _)
  have hf:ContDiff ℝ ∞ f:=P.list.f_smooth i
  have hda:gradS f x=(amplitudeLevel i)⁻¹ • gradS (r.a k) x:=by
    change gradS ((amplitudeLevel i)⁻¹ • r.a k) x=_
    rw [gradS_smul _ (r.smooth k).2.1,Pi.smul_apply]
  have hY:‖Y‖^2≤3*A₁^2*F*((amplitudeLevel i)⁻¹)^2*‖gradS (r.a k) x‖^2:=by
    unfold Y
    rw [round_gradient_chain (hf.differentiable (by simp)) (hφ.differentiable (by simp))]
    change ‖χ F • (deriv φ (f x) • gradS f x)‖^2≤_
    rw [hda,
      norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg hχF,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,mul_pow,mul_pow,sq_abs]
    have hA:=pow_le_pow_left₀ (abs_nonneg _) (hDφ (f x)) 2
    rw [sq_abs] at hA
    simp only [sq_abs]
    let Z:=((amplitudeLevel i)⁻¹)^2*‖gradS (r.a k) x‖^2
    have hZ:0≤Z:=mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc
      _ = (χ F)^2*(deriv φ (f x))^2*Z:=by dsimp [Z];ring
      _ ≤ (3*F)*A₁^2*Z:=mul_le_mul_of_nonneg_right
        (mul_le_mul hχF2 hA (sq_nonneg _) (mul_nonneg (by norm_num) hF.1)) hZ
      _ = _:=by dsimp [Z];ring
  have htri:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X Y) 2
  change ‖X+Y‖^2≤_
  nlinarith only [htri,hX,hY,sq_nonneg (‖X‖-‖Y‖)]

theorem sec10Marker_abs_gradient_budget_of_form {C':ℝ}
    (hForm:recoveryBracket P.indices P.list.weight T D.formCost≤ENNReal.ofReal C')
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀x,|φ x|≤1)
    {A₀ A₁:ℝ}(hA₀:0≤A₀)(hA₁:0≤A₁)
    (hDχ:∀v,|deriv (risingCutoff (1/3) (2/3)) v|≤A₀)
    (hDφ:∀v,|deriv φ v|≤A₁):
    recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (r.s k*‖D.displacementMarkerGradient φ i t x‖^2)∂round (I k).dim)≤
    ENNReal.ofReal (2*A₀^2)*ENNReal.ofReal C'+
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
        exact (mul_le_mul_of_nonneg_left (D.displacementMarkerGradient_abs_point hφ hφB hA₀ hA₁ hDχ hDφ i hi t x) hs).trans_eq
          (by dsimp [a₀,a₁,s];ring)
      _ = _ :=by
        rw [lintegral_add_left (hmG.const_mul _),lintegral_const_mul _ hmG,lintegral_const_mul _ hmF]
  · rw [recoveryBracket_add _ _ _ (F:=fun i t=>ENNReal.ofReal a₀*X i t)
      (G:=fun i t=>ENNReal.ofReal a₁*Y i t) (fun i hi=>(hXm i hi).const_mul _),
      recoveryBracket_const_mul _ _ _ hXm,recoveryBracket_const_mul _ _ _ hYm]
    exact add_le_add (mul_le_mul' le_rfl (D.sec10Marker_gradient_budget_of_form hForm))
      ((mul_le_mul' le_rfl D.sec10Marker_amplitude_overlap).trans_eq (by dsimp [a₁];ac_rfl))

end ActualPhaseSecondMarkerData
end YauGap.Recovery
