module
public import R532.ActualCFJLZShearCoordinates

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def weightEnvelope (C:ℝ)(N:ℕ)(z:Plane):ℝ:=(1+C*(|z 0|+|z 1|))^N

def weightComparable (P:Plane→ℝ)(C v A H:ℝ)(N:ℕ):Prop:=
  ∀x y:Plane,P y ≤ (1+C*shearDistance v A (y-x)/H)^N*P x

theorem weightEnvelope_one_le {C:ℝ}(hC:0 ≤ C)(N:ℕ)(z:Plane):
    1 ≤ weightEnvelope C N z:=by
  unfold weightEnvelope
  exact one_le_pow₀ (show 1 ≤ 1+C*(|z 0|+|z 1|) by have hh:=mul_nonneg hC (add_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1))); linarith)

theorem physicalEnvelope_le {C v A H L:ℝ}(hC:0 ≤ C)(hA:0 < A)(hH:0 < H)(hL:0 < L)
    (hAH:A*L^2 ≤ H)(N:ℕ)(z:Plane):
    (1+C*shearDistance v A z/H)^N ≤ weightEnvelope C N (localizationMap v A L hA hL z):=by
  rw [localizationMap_distance v A L hA hL]
  unfold weightEnvelope
  apply pow_le_pow_left₀ (by positivity)
  apply add_le_add_right
  apply (div_le_iff₀ hH).2
  have h:=mul_le_mul_of_nonneg_left hAH (mul_nonneg hC (add_nonneg
    (abs_nonneg (localizationMap v A L hA hL z 0)) (abs_nonneg (localizationMap v A L hA hL z 1))))
  nlinarith only [h]

/-- Both inequalities in (2.23), in the normalized localization variables. -/
theorem comparable_localization {P:Plane→ℝ}{C v A H L:ℝ}{N:ℕ}
    (hC:0 ≤ C)(hA:0 < A)(hH:0 < H)(hL:0 < L)(hAH:A*L^2 ≤ H)
    (hP:∀x,0 < P x)(hComp:weightComparable P C v A H N)(x y:Plane):
    P y ≤ weightEnvelope C N (localizationMap v A L hA hL (x-y))*P x ∧
    P x ≤ weightEnvelope C N (localizationMap v A L hA hL (x-y))*P y:=by
  constructor
  · apply (hComp x y).trans
    apply mul_le_mul_of_nonneg_right _ (hP x).le
    rw [show y-x=-(x-y) by abel,shearDistance_neg]
    exact physicalEnvelope_le hC hA hH hL hAH N _
  · exact (hComp y x).trans (mul_le_mul_of_nonneg_right
      (physicalEnvelope_le hC hA hH hL hAH N _) (hP y).le)

theorem comparable_inverse_square {a b D:ℝ}(ha:0 < a)(hb:0 < b)(hD:1 ≤ D)
    (hab:b ≤ D*a)(hba:a ≤ D*b):
    1/D^2*(1/a^2) ≤ 1/b^2 ∧ 1/b^2 ≤ D^2*(1/a^2):=by
  have hDp:0 < D:=lt_of_lt_of_le zero_lt_one hD
  constructor
  · have h:=pow_le_pow_left₀ hb.le hab 2
    field_simp [ha.ne',hb.ne',hDp.ne']
    nlinarith only [h]
  · have h:=pow_le_pow_left₀ ha.le hba 2
    field_simp [ha.ne',hb.ne']
    nlinarith only [h]

def kernelLowerMoment (ψ:Packet)(C:ℝ)(N:ℕ):ℝ≥0∞:=
  ∫⁻z,sixthDensity ψ z*ENNReal.ofReal (1/(weightEnvelope C N z)^2)

def kernelUpperMoment (ψ:Packet)(C:ℝ)(N:ℕ):ℝ≥0∞:=
  ∫⁻z,sixthDensity ψ z*ENNReal.ofReal ((weightEnvelope C N z)^2)

theorem weightEnvelope_continuous (C:ℝ)(N:ℕ):Continuous (weightEnvelope C N):=by
  unfold weightEnvelope
  fun_prop

theorem plane_lintegral_sub_left (x:Plane){f:Plane→ℝ≥0∞}(hf:Measurable f):
    (∫⁻y,f (x-y))=∫⁻y,f y:=by
  exact ((volume:Measure Plane).measurePreserving_sub_left x).lintegral_comp hf

/-- Exact weighted localization comparison, with its true common Haar
Jacobian and explicit base moments. -/
theorem localization_kernel_compare (ψ:Packet){P:Plane→ℝ}{C v A H L:ℝ}{N:ℕ}
    (hC:0 ≤ C)(hA:0 < A)(hH:0 < H)(hL:0 < L)(hAH:A*L^2 ≤ H)
    (hP:∀x,0 < P x)(hComp:weightComparable P C v A H N)(x:Plane):
    (planeFactor (localizationMap v A L hA hL):ℝ≥0∞)*kernelLowerMoment ψ C N*weightInv P x
       ≤ kernelWeight (localizationKernel ψ v A L hA hL) P x ∧
    kernelWeight (localizationKernel ψ v A L hA hL) P x
       ≤ (planeFactor (localizationMap v A L hA hL):ℝ≥0∞)*kernelUpperMoment ψ C N*weightInv P x:=by
  let D:=localizationMap v A L hA hL
  let l:=fun z:Plane=>sixthDensity ψ z*ENNReal.ofReal (1/(weightEnvelope C N z)^2)
  let U:=fun z:Plane=>sixthDensity ψ z*ENNReal.ofReal ((weightEnvelope C N z)^2)
  have hl:Measurable l:=(sixthDensity_measurable ψ.continuous.measurable).mul
    (ENNReal.measurable_ofReal.comp (measurable_const.div ((weightEnvelope_continuous C N).measurable.pow_const 2)))
  have hU:Measurable U:=(sixthDensity_measurable ψ.continuous.measurable).mul
    (ENNReal.measurable_ofReal.comp ((weightEnvelope_continuous C N).measurable.pow_const 2))
  have conv (f:Plane→ℝ≥0∞)(hf:Measurable f):
      (∫⁻y,f (D (x-y))*weightInv P x)=(planeFactor D:ℝ≥0∞)*(∫⁻z,f z)*weightInv P x:=by
    have hme:Measurable (fun y:Plane=>f (D (x-y))) :=hf.comp (D.continuous.measurable.comp (measurable_const.sub measurable_id))
    rw [lintegral_mul_const _ hme]
    have hh:=plane_lintegral_sub_left x (f:=fun y=>f (D y)) (hf.comp D.continuous.measurable)
    rw [hh,plane_lintegral_comp]
  have iq(y:Plane):=comparable_inverse_square (hP x) (hP y) (weightEnvelope_one_le hC N (D (x-y)))
    (comparable_localization hC hA hH hL hAH hP hComp x y).1
    (comparable_localization hC hA hH hL hAH hP hComp x y).2
  constructor
  · change (planeFactor D:ℝ≥0∞)*(∫⁻z,l z)*weightInv P x ≤ _
    rw [←conv l hl]
    unfold kernelWeight
    apply lintegral_mono
    intro y
    change sixthDensity ψ (D (x-y))*ENNReal.ofReal (1/(weightEnvelope C N (D (x-y)))^2)*weightInv P x ≤ sixthDensity ψ (D (x-y))*weightInv P y
    rw [mul_assoc,weightInv,weightInv,←ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (iq y).1) _
  · change _ ≤ (planeFactor D:ℝ≥0∞)*(∫⁻z,U z)*weightInv P x
    rw [←conv U hU]
    unfold kernelWeight
    apply lintegral_mono
    intro y
    change sixthDensity ψ (D (x-y))*weightInv P y ≤ sixthDensity ψ (D (x-y))*ENNReal.ofReal ((weightEnvelope C N (D (x-y)))^2)*weightInv P x
    rw [mul_assoc,weightInv,weightInv,←ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (iq y).2) _

end
end R532.Decoupling
