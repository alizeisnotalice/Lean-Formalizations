module
public import R532.OtherEdge.GoodFunction
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter Metric Function
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

def badPart (f:ℝ→ℂ)(lam:ℝ):ℝ→ℂ:=f-goodPart f lam

theorem goodPart_integrable {f:ℝ→ℂ}(hf:Measurable f)(hI:Integrable f)(lam:ℝ):Integrable (goodPart f lam):=by
  apply memLp_one_iff_integrable.mp
  apply (memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞)<1)).2
  rw [eLpNorm_one_eq_lintegral_eNorm (goodPart_measurable hf _).aestronglyMeasurable]
  simp_rw [←ofReal_norm]
  exact (goodPart_mass hf hI lam).trans_lt (by rw [←ofReal_integral_eq_lintegral_ofReal hI.norm (ae_of_all _ (fun _=>norm_nonneg _))];exact ENNReal.ofReal_lt_top)

theorem goodPart_square_integral {f:ℝ→ℂ}(hf:Continuous f)(hI:Integrable f){lam:ℝ}(hlam:0<lam):
    (∫⁻x,ENNReal.ofReal (‖goodPart f lam x‖^2))≤
      ENNReal.ofReal (2*lam)*(∫⁻x,ENNReal.ofReal ‖f x‖):=by
  have hm:Measurable (fun x=>ENNReal.ofReal ‖goodPart f lam x‖):=(goodPart_measurable hf.measurable _).norm.ennreal_ofReal
  calc
    _≤∫⁻x,ENNReal.ofReal (2*lam)*ENNReal.ofReal ‖goodPart f lam x‖:=by
      apply lintegral_mono
      intro x
      dsimp only
      rw [←ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right (goodPart_bound hf hI hlam x) (norm_nonneg (goodPart f lam x))])
    _≤_:=by rw [lintegral_const_mul _ hm];exact mul_le_mul_right (goodPart_mass hf.measurable hI lam) _

theorem goodPart_memLp_two {f:ℝ→ℂ}(hf:Continuous f)(hI:Integrable f){lam:ℝ}(hlam:0<lam):
    MemLp (goodPart f lam) 2 volume:=by
  apply (memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞)<2)).2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num:(2:ℝ≥0∞)≠0) (by norm_num)
    (goodPart_measurable hf.measurable _).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have he:(∫⁻x,‖goodPart f lam x‖ₑ^(2:ℝ))=∫⁻x,ENNReal.ofReal (‖goodPart f lam x‖^2):=by
    apply lintegral_congr;intro x;rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),Real.rpow_two]
  rw [he]
  apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
  apply ne_of_lt
  refine (goodPart_square_integral hf hI hlam).trans_lt ?_
  rw [←ofReal_integral_eq_lintegral_ofReal hI.norm (ae_of_all _ (fun _=>norm_nonneg _))]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem badPart_integrable {f:ℝ→ℂ}(hf:Measurable f)(hI:Integrable f)(lam:ℝ):Integrable (badPart f lam):=
  hI.sub (goodPart_integrable hf hI lam)

theorem badPart_measurable {f:ℝ→ℂ}(hf:Measurable f)(lam:ℝ):Measurable (badPart f lam):=
  hf.sub (goodPart_measurable hf lam)

theorem badPart_off {f:ℝ→ℂ}{lam x:ℝ}(hx:x∉maximalBadSet f lam):badPart f lam x=0:=by
  unfold badPart;change f x-goodPart f lam x=0;rw [goodPart_off hx,sub_self]

theorem badPart_mean_zero {f:ℝ→ℂ}(hf:Measurable f)(hI:Integrable f){lam:ℝ}(I:BadIndex f lam):
    (∫x in dyadicCell I.val,badPart f lam x)=0:=by
  have hEq:(∫x in dyadicCell I.val,badPart f lam x)=∫x in dyadicCell I.val,f x-dyadicAverage f I.val:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (dyadicCell_measurable I.val)] with x hx
    unfold badPart;change f x-goodPart f lam x=f x-dyadicAverage f I.val;rw [goodPart_on hx]
  rw [hEq,integral_sub hI.integrableOn (integrableOn_const (by rw [dyadicCell_volume];exact ENNReal.ofReal_ne_top)),
      setIntegral_const,Measure.real,dyadicCell_volume,ENNReal.toReal_ofReal (dyadicWidth_pos _).le]
  unfold dyadicAverage
  rw [Complex.real_smul]
  have he:(dyadicWidth I.val:ℂ)*((∫x in dyadicCell I.val,f x)/(dyadicWidth I.val:ℂ))=∫x in dyadicCell I.val,f x:=by
    field_simp [Complex.ofReal_ne_zero.mpr (dyadicWidth_pos _).ne']
  rw [he,sub_self]

theorem badPart_mass {f:ℝ→ℂ}(hf:Measurable f)(hI:Integrable f)(lam:ℝ):
    (∫⁻x,ENNReal.ofReal ‖badPart f lam x‖)≤2*(∫⁻x,ENNReal.ofReal ‖f x‖):=by
  let F:=fun x=>ENNReal.ofReal ‖f x‖
  let G:=fun x=>ENNReal.ofReal ‖goodPart f lam x‖
  have hF:Measurable F:=hf.norm.ennreal_ofReal
  have H:(∫⁻x,ENNReal.ofReal ‖badPart f lam x‖)≤∫⁻x,F x+G x:=by
    apply lintegral_mono
    intro x
    change ENNReal.ofReal ‖f x-goodPart f lam x‖≤ENNReal.ofReal ‖f x‖+ENNReal.ofReal ‖goodPart f lam x‖
    rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
  rw [lintegral_add_left hF] at H
  exact (H.trans (add_le_add_right (goodPart_mass hf hI lam) _)).trans_eq (by rw [two_mul])

def enlargedCell (I:DyadicInterval):Set ℝ:=ball (dyadicCenter I) (2*dyadicWidth I)

def enlargedBadSet (f:ℝ→ℂ)(lam:ℝ):Set ℝ:=⋃I:BadIndex f lam,enlargedCell I.val

theorem enlargedCell_volume (I:DyadicInterval):volume (enlargedCell I)=
    ENNReal.ofReal 4*volume (dyadicCell I):=by
  unfold enlargedCell
  rw [Real.volume_ball,dyadicCell_volume,←ENNReal.ofReal_mul (by norm_num)]
  congr 1;ring

theorem enlargedBadSet_measurable (f:ℝ→ℂ)(lam:ℝ):MeasurableSet (enlargedBadSet f lam):=
  MeasurableSet.iUnion (fun _=>measurableSet_ball)

theorem enlargedBadSet_budget {f:ℝ→ℂ}(hI:Integrable f){lam:ℝ}(hlam:0<lam):
    volume (enlargedBadSet f lam)≤ENNReal.ofReal (4/lam)*(∫⁻x,ENNReal.ofReal ‖f x‖):=by
  let F:=fun x=>ENNReal.ofReal ‖f x‖
  let E:=maximalBadSet f lam
  have hB(I:BadIndex f lam):ENNReal.ofReal lam*volume (dyadicCell I.val)≤∫⁻x in dyadicCell I.val,F x:=by
    rw [dyadicCell_volume,←ENNReal.ofReal_mul hlam.le]
    exact (ENNReal.ofReal_le_ofReal I.property.1.le).trans_eq
      (ofReal_integral_eq_lintegral_ofReal hI.norm.integrableOn (ae_of_all _ (fun _=>norm_nonneg _)))
  have hWidth:ENNReal.ofReal lam*(∑'I:BadIndex f lam,volume (dyadicCell I.val))≤∫⁻x,F x:=by
    rw [←ENNReal.tsum_mul_left]
    refine (tsum_le_tsum hB).trans ?_
    rw [←lintegral_iUnion (s:=fun I:BadIndex f lam=>dyadicCell I.val) (fun I=>dyadicCell_measurable _) (badIndex_disjoint f lam) F]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hA:0<4/lam:=div_pos (by norm_num) hlam
  unfold enlargedBadSet
  refine (measure_iUnion_le _).trans ?_
  simp_rw [enlargedCell_volume]
  rw [ENNReal.tsum_mul_left]
  have H:=mul_le_mul_right hWidth (ENNReal.ofReal (4/lam))
  rw [←mul_assoc,←ENNReal.ofReal_mul hA.le,div_mul_cancel₀ _ hlam.ne'] at H
  exact H

end
end R532.OtherEdge
