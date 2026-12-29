module
public import R532.ActualDiagonalDualLevel
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset
open scoped Classical ENNReal NNReal Topology BigOperators ComplexConjugate
noncomputable section

theorem diagonalDualLevel_finite (F:ℝ→ℂ)(p:ℝ)(K:ℕ)(i:ℤ):volume (diagonalDualLevel F p K i)≠⊤:=
  ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono inter_subset_left)

theorem diagonalDualLevel_integrable (F:ℝ→ℂ)(hF:Measurable F){p:ℝ}(hp:1<p)(K:ℕ)(i:ℤ):
    IntegrableOn (fun x=>‖F x‖^p) (diagonalDualLevel F p K i):=by
  let S:=diagonalDualLevel F p K i
  have hSV:=diagonalDualLevel_finite F p K i
  have :IsFiniteMeasure (volume.restrict S):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hSV⟩
  apply Integrable.of_bound ((hF.norm.pow_const p).aestronglyMeasurable) ((((2:ℝ)^(i:ℝ))^(1/(p-1)))^p)
  filter_upwards [ae_restrict_mem (diagonalDualLevel_measurable F hF p K i)] with x hx
  have hP:0<p-1:=sub_pos.mpr hp
  have H:=Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hx.2.2.le (one_div_nonneg.mpr hP.le)
  rw[←Real.rpow_mul (norm_nonneg _),mul_one_div_cancel hP.ne',Real.rpow_one] at H
  rw[Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) H (by linarith)

theorem diagonalDualLevel_pair_integral (F:ℝ→ℂ)(hF:Measurable F){p:ℝ}(hp:1<p)(K:ℕ)(i:ℤ):
    (2^(i:ℝ):ℝ)•(∫x in diagonalDualLevel F p K i,conj (diagonalDualTest F p K i x)*F x)=
      ((∫x in diagonalDualLevel F p K i,‖F x‖^p):ℝ):=by
  rw[←integral_smul]
  calc
    _=∫x in diagonalDualLevel F p K i,((‖F x‖^p:ℝ):ℂ):=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (diagonalDualLevel_measurable F hF p K i)] with x hx
      exact diagonalDualTest_pair F hp K i x hx
    _=_:=integral_ofReal

theorem diagonalDualLevel_input_integral (F:ℝ→ℂ)(hF:Measurable F){p r:ℝ}(hpr:p.HolderConjugate r)(K:ℕ)(i:ℤ):
    (2^(i:ℝ):ℝ)^r*volume.real (diagonalDualLevel F p K i)≤
      2^r*(∫x in diagonalDualLevel F p K i,‖F x‖^p):=by
  let S:=diagonalDualLevel F p K i
  have :IsFiniteMeasure (volume.restrict S):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr (diagonalDualLevel_finite F p K i)⟩
  have H:=(integral_mono_ae (integrable_const ((2^(i:ℝ):ℝ)^r))
    ((diagonalDualLevel_integrable F hF hpr.lt K i).const_mul (2^r))
    (ae_restrict_mem (diagonalDualLevel_measurable F hF p K i) |>.mono fun x hx=>diagonalDualLevel_input hpr hx))
  rw[integral_const,smul_eq_mul,integral_const_mul,show (volume.restrict S).real univ=volume.real S by unfold Measure.real;rw[Measure.restrict_apply_univ],mul_comm (volume.real S)] at H
  exact H

theorem diagonalDualLevel_exhaust {F:ℝ→ℂ}{p:ℝ}(hp:1<p)(x:ℝ)(hx:F x≠0):
    ∃K:ℕ,∃i:ℤ,i∈Finset.Icc (-(K:ℤ)) K∧x∈diagonalDualLevel F p K i:=by
  let a:=‖F x‖^(p-1)
  have ha:0<a:=Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _
  let t:=Real.log a/Real.log 2
  let i:ℤ:=⌊t⌋+1
  have ht:(2:ℝ)^t=a:=by
    rw[Real.rpow_def_of_pos (by norm_num)]
    unfold t
    rw[show Real.log 2*(Real.log a/Real.log 2)=Real.log a by field_simp [Real.log_pos (by norm_num:1<(2:ℝ)) |>.ne'],Real.exp_log ha]
  have hi:(i:ℝ)-1≤t:=by unfold i;push_cast;simpa using Int.floor_le t
  have hi':t<(i:ℝ):=by unfold i;push_cast;exact Int.lt_floor_add_one t
  obtain ⟨K,hK⟩:=exists_nat_gt (max |x| |(i:ℝ)|)
  have hxK:|x|<(K:ℝ):=lt_of_le_of_lt (le_max_left _ _) hK
  have hiK:|(i:ℝ)|<(K:ℝ):=lt_of_le_of_lt (le_max_right _ _) hK
  refine ⟨K,i,Finset.mem_Icc.mpr ⟨?_,?_⟩,⟨⟨(abs_lt.mp hxK).1.le,(abs_lt.mp hxK).2⟩,?_⟩⟩
  · exact_mod_cast (abs_lt.mp hiK).1.le
  · exact_mod_cast (abs_lt.mp hiK).2.le
  change (2:ℝ)^((i:ℝ)-1)≤a ∧ a<2^(i:ℝ)
  rw[←ht]
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) hi,Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hi'⟩

end
end R532
