module
public import R532.ActualAnnularCubicWidthDecay

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section

def cubicInputMass (f:LineL2):ℝ:=∫y,‖f y‖^3

theorem cubicInputMass_nonneg (f:LineL2):0≤cubicInputMass f:=by unfold cubicInputMass;positivity

theorem cubic_input_L2_bound (f:LineL2)(hf:MemLp (f:ℝ→ℂ) 3)(X R:ℝ)(hR:0<R)
    (hSupp:∀ᵐy∂volume,y∈actualSpatialWindow X R∨f y=0):
    ‖f‖≤(2*R)^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ):=by
  let W:=actualSpatialWindow X R
  let μ:=volume.restrict W
  have hM:μ Set.univ=ENNReal.ofReal (R/Real.pi):=by
    dsimp[μ,W,actualSpatialWindow]
    rw[Measure.restrict_apply_univ,Real.volume_Icc]
    congr 1
    field_simp [Real.pi_ne_zero];ring
  have hMeas:MeasurableSet W:=actualSpatialWindow_measurable _ _
  have hV:volume W≠⊤:=by
    have he:μ Set.univ=volume W:=Measure.restrict_apply_univ _
    rw[he] at hM
    rw[hM];exact ENNReal.ofReal_ne_top
  haveI:IsFiniteMeasure μ:=⟨by rw[hM];exact ENNReal.ofReal_lt_top⟩
  have hf₃:MemLp (f:ℝ→ℂ) 3 μ:=hf.mono_measure Measure.restrict_le_self
  have hF:MemLp (fun y=>‖f y‖^2) (ENNReal.ofReal (3/2:ℝ)) μ:=by
    have H:=hf₃.norm_rpow_div (q:=2) (by norm_num) (by norm_num)
    simpa [Real.rpow_two,show (3:ℝ≥0∞)/2=ENNReal.ofReal (3/2:ℝ) by rw[ENNReal.ofReal_div_of_pos (by norm_num:0<(2:ℝ))];norm_num] using H
  have H:=integral_mul_norm_le_Lp_mul_Lq (p:=3/2) (q:=3) (μ:=μ) (by norm_num[Real.holderConjugate_iff])
    hF (show MemLp (fun _:ℝ=>(1:ℝ)) (ENNReal.ofReal 3) μ from memLp_const _)
  simp only[Real.norm_eq_abs,abs_pow,abs_of_nonneg (norm_nonneg _),abs_one,mul_one,←Real.rpow_natCast_mul (norm_nonneg _),
    integral_const,Real.rpow_one,one_pow,smul_eq_mul] at H
  have h2: (∫y,‖f y‖^2∂μ)=∫y,‖f y‖^2:=by
    rw[←integral_indicator hMeas]
    apply integral_congr_ae
    filter_upwards[hSupp] with y hy
    rcases hy with hy|hy
    · exact indicator_of_mem hy _
    · by_cases h:y∈W <;> simp[h,hy]
  have h3: (∫y,‖f y‖^3∂μ)=cubicInputMass f:=by
    unfold cubicInputMass
    rw[←integral_indicator hMeas]
    apply integral_congr_ae
    filter_upwards[hSupp] with y hy
    rcases hy with hy|hy
    · exact indicator_of_mem hy _
    · by_cases h:y∈W <;> simp[h,hy]
  have hpow:(fun y=> (‖f y‖^2)^(3/2:ℝ))=fun y=>‖f y‖^3:=by
    funext y
    rw[←Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num
  rw[h2,show ((2:ℕ):ℝ)*(3/2)=((3:ℕ):ℝ) by norm_num] at H
  simp only [Real.rpow_natCast] at H
  rw[h3,←frequencyL2_norm_sq] at H
  have hM':μ.real univ=R/Real.pi:=by rw[Measure.real,hM,ENNReal.toReal_ofReal (div_nonneg hR.le Real.pi_pos.le)]
  rw[hM'] at H
  have hMbound:R/Real.pi≤2*R:=by
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith[mul_le_mul_of_nonneg_right Real.two_le_pi hR.le]
  have hA:‖f‖^2≤(cubicInputMass f)^(2/3:ℝ)*(2*R)^(1/3:ℝ):=by
    have H':‖f‖^2≤(cubicInputMass f)^(2/3:ℝ)*(R/Real.pi)^(1/3:ℝ):=by
      convert H using 1 <;> norm_num
    exact H'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hR.le Real.pi_pos.le) hMbound (by norm_num))
      (Real.rpow_nonneg (cubicInputMass_nonneg f) _))
  have he:((2*R)^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ))^2=
      (cubicInputMass f)^(2/3:ℝ)*(2*R)^(1/3:ℝ):=by
    rw[mul_pow,←Real.rpow_mul_natCast (by positivity:0≤2*R),←Real.rpow_mul_natCast (cubicInputMass_nonneg f)]
    norm_num;ring
  rw[←he] at hA
  exact le_of_sq_le_sq hA (by positivity [cubicInputMass_nonneg f])

end
end R532.CFJLZSelection
