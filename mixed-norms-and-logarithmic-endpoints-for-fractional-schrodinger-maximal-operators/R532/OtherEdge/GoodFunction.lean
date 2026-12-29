module
public import R532.OtherEdge.DyadicBad
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter Metric Function
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

abbrev BadIndex (f:ℝ→ℂ)(lam:ℝ):={I:DyadicInterval//dyadicMaximalBad f lam I}

def dyadicAverage (f:ℝ→ℂ)(I:DyadicInterval):ℂ:=
    (∫x in dyadicCell I,f x)/((dyadicWidth I:ℝ):ℂ)

theorem dyadicAverage_bound {f:ℝ→ℂ}(hI:Integrable f){lam:ℝ}(hlam:0<lam)(I:BadIndex f lam):
    ‖dyadicAverage f I.val‖≤2*lam:=by
  have hW:=dyadicWidth_pos I.val
  have hParent:¬dyadicBad f lam (dyadicParent I.val):=I.property.2 1 (by norm_num)
  have hAv:∫x in dyadicCell (dyadicParent I.val),‖f x‖≤lam*dyadicWidth (dyadicParent I.val):=le_of_not_gt hParent
  have hSubset:=dyadicParent_contains I.val
  have H:=setIntegral_mono_set hI.norm.integrableOn (ae_of_all _ (fun _=>norm_nonneg _)) (ae_of_all _ hSubset)
  unfold dyadicAverage
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hW.le]
  apply (div_le_iff₀ hW).2
  calc
    _≤∫x in dyadicCell I.val,‖f x‖:=norm_integral_le_integral_norm _
    _≤lam*dyadicWidth (dyadicParent I.val):=H.trans hAv
    _=_:=by rw [dyadicParent_width];ring

theorem badIndex_disjoint (f:ℝ→ℂ)(lam:ℝ):
    Pairwise (Disjoint on fun I:BadIndex f lam=>dyadicCell I.val):=
  fun I J h=>dyadicMaximalBad_disjoint I.property J.property (fun he=>h (Subtype.ext he))

theorem badIndex_unique (f:ℝ→ℂ)(lam:ℝ){I J:BadIndex f lam}{x:ℝ}
    (hI:x∈dyadicCell I.val)(hJ:x∈dyadicCell J.val):I=J:=by
  by_contra h
  exact Set.disjoint_left.mp (badIndex_disjoint f lam h) hI hJ

def goodPart (f:ℝ→ℂ)(lam:ℝ)(x:ℝ):ℂ:=
  (maximalBadSet f lam)ᶜ.indicator f x+
    ∑'I:BadIndex f lam,(dyadicCell I.val).indicator (fun _=>dyadicAverage f I.val) x

theorem goodPart_measurable {f:ℝ→ℂ}(hf:Measurable f)(lam:ℝ):Measurable (goodPart f lam):=
  (hf.indicator (maximalBadSet_measurable f lam).compl).add (Measurable.tsum (fun I=>
     measurable_const.indicator (dyadicCell_measurable I.val)))

theorem goodPart_on {f:ℝ→ℂ}{lam:ℝ}{I:BadIndex f lam}{x:ℝ}(hx:x∈dyadicCell I.val):
    goodPart f lam x=dyadicAverage f I.val:=by
  have hX:x∈maximalBadSet f lam:=mem_iUnion.mpr ⟨I,hx⟩
  unfold goodPart
  rw [indicator_of_notMem (show x∉(maximalBadSet f lam)ᶜ from by simp [hX]),zero_add,tsum_eq_single I,indicator_of_mem hx]
  intro J hj
  exact indicator_of_notMem (fun hy=>hj (badIndex_unique f lam hy hx)) _

theorem goodPart_off {f:ℝ→ℂ}{lam:ℝ}{x:ℝ}(hx:x∉maximalBadSet f lam):
    goodPart f lam x=f x:=by
  unfold goodPart
  rw [indicator_of_mem (show x∈(maximalBadSet f lam)ᶜ from hx)]
  have H:∀I:BadIndex f lam,(dyadicCell I.val).indicator (fun _=>dyadicAverage f I.val) x=0:=
    fun I=>indicator_of_notMem (fun hy=>hx (mem_iUnion.mpr ⟨I,hy⟩)) _
  simp_rw [H,tsum_zero,add_zero]

theorem goodPart_bound {f:ℝ→ℂ}(hf:Continuous f)(hI:Integrable f){lam:ℝ}(hlam:0<lam)(x:ℝ):
    ‖goodPart f lam x‖≤2*lam:=by
  by_cases hx:x∈maximalBadSet f lam
  · obtain ⟨I,hx⟩:=mem_iUnion.mp hx
    rw [goodPart_on hx]
    exact dyadicAverage_bound hI hlam I
  · rw [goodPart_off hx]
    have H:‖f x‖≤lam:=le_of_not_gt (fun h=>hx (continuous_large_covered hf hI hlam h))
    linarith

theorem dyadicAverage_mass {f:ℝ→ℂ}(hI:Integrable f)(I:DyadicInterval):
    ENNReal.ofReal ‖dyadicAverage f I‖*volume (dyadicCell I)≤
      ∫⁻x in dyadicCell I,ENNReal.ofReal ‖f x‖:=by
  have hW:=dyadicWidth_pos I
  rw [dyadicAverage,norm_div,Complex.norm_real,Real.norm_of_nonneg hW.le,dyadicCell_volume,
    ←ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) hW.le),div_mul_cancel₀ _ hW.ne']
  exact (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hI.norm.integrableOn (ae_of_all _ (fun _=>norm_nonneg _)))

theorem goodPart_mass {f:ℝ→ℂ}(hf:Measurable f)(hI:Integrable f)(lam:ℝ):
    (∫⁻x,ENNReal.ofReal ‖goodPart f lam x‖)≤∫⁻x,ENNReal.ofReal ‖f x‖:=by
  let E:=maximalBadSet f lam
  have hE:=maximalBadSet_measurable f lam
  let G:=fun x=>ENNReal.ofReal ‖goodPart f lam x‖
  let F:=fun x=>ENNReal.ofReal ‖f x‖
  have hG:Measurable G:=(goodPart_measurable hf _).norm.ennreal_ofReal
  have hF:Measurable F:=hf.norm.ennreal_ofReal
  have hOn(I:BadIndex f lam):(∫⁻x in dyadicCell I.val,G x)≤∫⁻x in dyadicCell I.val,F x:=by
    have he:(∫⁻x in dyadicCell I.val,G x)=∫⁻x in dyadicCell I.val,ENNReal.ofReal ‖dyadicAverage f I.val‖:=by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (dyadicCell_measurable I.val)] with x hx
      unfold G;rw [goodPart_on hx]
    rw [he,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact dyadicAverage_mass hI I.val
  have hOff:(∫⁻x in Eᶜ,G x)=(∫⁻x in Eᶜ,F x):=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) hE.compl] with x hx
    unfold G F;rw [goodPart_off (show x∉E from hx)]
  have hOnE:(∫⁻x in E,G x)≤∫⁻x in E,F x:=by
    unfold E maximalBadSet
    rw [lintegral_iUnion (s:=fun I:BadIndex f lam=>dyadicCell I.val) (fun I=>dyadicCell_measurable I.val) (badIndex_disjoint f lam) G,
      lintegral_iUnion (s:=fun I:BadIndex f lam=>dyadicCell I.val) (fun I=>dyadicCell_measurable I.val) (badIndex_disjoint f lam) F]
    exact tsum_le_tsum hOn
  rw [←lintegral_add_compl G hE,←lintegral_add_compl F hE,hOff]
  exact add_le_add_left hOnE _

end
end R532.OtherEdge
