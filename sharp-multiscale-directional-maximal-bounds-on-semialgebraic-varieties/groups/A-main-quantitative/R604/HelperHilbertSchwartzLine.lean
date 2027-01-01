module
public import R604.ActualHilbertSmoothDiff
public import R604.ActualFormalKernelMajorant
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped ENNReal SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000

theorem radialEnvelope_one_integrable:Integrable (radialEnvelope 1) volume:=by
  have hM:Measurable (radialEnvelope 1):=by unfold radialEnvelope;fun_prop
  refine ⟨hM.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hI:=radialEnvelope_integral_uniform (w:=1) (by norm_num) 0
  simp only [sub_zero] at hI
  have hEq:(fun x=>ENNReal.ofReal ‖radialEnvelope 1 x‖)=fun x=>ENNReal.ofReal (radialEnvelope 1 x):=by
    funext x;rw [Real.norm_eq_abs,abs_of_nonneg];unfold radialEnvelope;positivity
  rw [hEq]
  exact hI.trans_lt (by norm_num)

theorem actual_schwartz_line_integrable {n:ℕ}(v:Ambient n)(hv:v≠0)(f:AmbientPacket n)(x:Ambient n):
    Integrable (fun t:ℝ=>f (x-t • v)):=by
  let A:=SchwartzMap.seminorm ℝ 0 0 f
  let B:=SchwartzMap.seminorm ℝ 2 0 f
  let C:=A+(2*(B+‖x‖^2*A))/‖v‖^2
  have hV:0<‖v‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hC:0≤C:=by unfold C A B;positivity
  apply (radialEnvelope_one_integrable.const_mul C).mono'
    (f.continuous.comp (by fun_prop)).aestronglyMeasurable
  filter_upwards [] with t
  let z:=x-t • v
  have hA:‖f z‖≤A:=SchwartzMap.norm_le_seminorm ℝ f z
  have hB:‖z‖^2*‖f z‖≤B:=by simpa using SchwartzMap.le_seminorm ℝ 2 0 f z
  have hT:|t| *‖v‖≤‖x‖+‖z‖:=by
    rw [←Real.norm_eq_abs,←norm_smul]
    have he:t • v=x-z:=by unfold z;abel
    rw [he]
    exact norm_sub_le _ _
  have hSq:(|t| *‖v‖)^2≤2*(‖x‖^2+‖z‖^2):=by
    apply (pow_le_pow_left₀ (by positivity) hT 2).trans
    nlinarith [sq_nonneg (‖x‖-‖z‖)]
  rw [mul_pow,sq_abs] at hSq
  have hMain:t^2*‖v‖^2*‖f z‖≤2*(‖x‖^2*A+B):=by
    apply (mul_le_mul_of_nonneg_right hSq (norm_nonneg _)).trans
    nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg ‖x‖)]
  have hT':t^2*‖f z‖≤2*(B+‖x‖^2*A)/‖v‖^2:=by
    apply (le_div_iff₀ hV).mpr
    calc _=t^2*‖v‖^2*‖f z‖:=by ring
         _≤_:=by convert hMain using 1 <;> ring
  change ‖f z‖≤C*radialEnvelope 1 t
  unfold radialEnvelope
  rw [mul_one_div]
  apply (le_div_iff₀ (by positivity:0<(1:ℝ)^2+t^2)).mpr
  unfold C
  nlinarith [hA,hT']

end
end R604
