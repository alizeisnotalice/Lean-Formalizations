module
public import Gap.Recovery.Section8.ActualM23TransportMarkerUniform
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set
open scoped ENNReal
theorem m23_weighted_norm_row {E:Type*}[NormedAddCommGroup E](a:ℝ)(ha:0≤a)(u v:E):
    ENNReal.ofReal (a*‖u+v‖^2)≤2*(ENNReal.ofReal (a*‖u‖^2)+ENNReal.ofReal (a*‖v‖^2)):=by
  have hA:‖u+v‖^2≤2*(‖u‖^2+‖v‖^2):=by
    have h:=pow_le_pow_left₀ (norm_nonneg (u+v)) (norm_add_le u v) 2
    nlinarith only [h,sq_nonneg (‖u‖-‖v‖)]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hA ha)).trans_eq ?_
  rw [show a*(2*(‖u‖^2+‖v‖^2))=2*(a*‖u‖^2+a*‖v‖^2) by ring,
    ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_add (mul_nonneg ha (sq_nonneg _)) (mul_nonneg ha (sq_nonneg _)),ENNReal.ofReal_ofNat]

theorem m23_weighted_norm_split {X E:Type*}[MeasurableSpace X][NormedAddCommGroup E]{μ:Measure X}
    {a:X→ℝ}{U V W:X→E}(ha:∀ᵐx∂μ,0≤a x)(hA:Measurable (fun x=>ENNReal.ofReal (a x*‖U x‖^2)))
    (he:W=ᵐ[μ]U+V):
    (∫⁻x,ENNReal.ofReal (a x*‖W x‖^2)∂μ)≤2*((∫⁻x,ENNReal.ofReal (a x*‖U x‖^2)∂μ)+(∫⁻x,ENNReal.ofReal (a x*‖V x‖^2)∂μ)):=by
  rw [←lintegral_add_left hA,←lintegral_const_mul' _ _ (by norm_num:(2:ℝ≥0∞)≠⊤)]
  apply lintegral_mono_ae
  filter_upwards [ha,he] with x hx h
  rw [h]
  exact m23_weighted_norm_row (a x) hx (U x) (V x)
end YauGap.Recovery
