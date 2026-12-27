module

public import R543.ActualUniformPerfect

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def uniformSegmentInput : Measure ℝ := (1/2:ℝ≥0∞) • volume.restrict (Icc (-1) 1)

instance uniformSegmentInput_probability : IsProbabilityMeasure uniformSegmentInput := by
  refine ⟨?_⟩
  unfold uniformSegmentInput
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem uniformSegmentInput_ae : ∀ᵐu∂uniformSegmentInput,|u| ≤ 1 := by
  unfold uniformSegmentInput
  have h : ∀ᵐu∂volume.restrict (Icc (-1) 1),u∈Icc (-1:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have h' : ∀ᵐu∂(1/2:ℝ≥0∞) • volume.restrict (Icc (-1) 1),u∈Icc (-1:ℝ) 1 :=
    h.filter_mono (Measure.ae_smul_measure_le (1/2:ℝ≥0∞))
  filter_upwards [h'] with u hu
  exact abs_le.mpr hu

def conditionalUniform (a l:ℝ) : Measure ℝ :=
  uniformSegmentInput.map (fun u=>a+l*u)

instance conditionalUniform_probability (a l:ℝ):IsProbabilityMeasure (conditionalUniform a l) :=
  inferInstanceAs (IsProbabilityMeasure (uniformSegmentInput.map (fun u=>a+l*u)))

theorem affineLine_volume_map (a l:ℝ)(hl:0 < l):
    (volume:Measure ℝ).map (fun u=>a+l*u) = ENNReal.ofReal l⁻¹ • volume := by
  have he : (fun u:ℝ=>a+l*u) = (fun v:ℝ=>a+v) ∘ (fun u:ℝ=>l•u) := rfl
  rw [he,←Measure.map_map (by fun_prop) (by fun_prop),Measure.map_addHaar_smul (volume:Measure ℝ) hl.ne']
  rw [Measure.map_smul _ (by fun_prop),map_add_left_eq_self]
  simp [Module.finrank_self,abs_of_nonneg (inv_nonneg.mpr hl.le)]

theorem affineLine_segment_preimage (a l:ℝ)(hl:0 < l):
    (fun u:ℝ=>a+l*u)⁻¹' Icc (a-l) (a+l)=Icc (-1) 1 := by
  ext u
  simp only [mem_preimage,mem_Icc]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨?_,?_⟩
    · apply (mul_le_mul_iff_right₀ hl).mp
      nlinarith
    · apply (mul_le_mul_iff_right₀ hl).mp
      nlinarith
  · rintro ⟨h₁,h₂⟩
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h₁ hl.le],
      by nlinarith [mul_le_mul_of_nonneg_left h₂ hl.le]⟩

/-- Uniform conditional output with the exact length normalization. -/
theorem conditionalUniform_apply (a l:ℝ)(hl:0 < l)(S:Set ℝ)(hS:MeasurableSet S):
    conditionalUniform a l S =
      ENNReal.ofReal (1/(2*l))*volume (S∩Icc (a-l) (a+l)) := by
  unfold conditionalUniform uniformSegmentInput
  rw [Measure.map_apply (by fun_prop) hS,smul_apply,smul_eq_mul,Measure.restrict_apply ((show Measurable (fun u:ℝ=>a+l*u) from by fun_prop) hS)]
  rw [←affineLine_segment_preimage a l hl,←Set.preimage_inter,←Measure.map_apply (by fun_prop)
    (hS.inter measurableSet_Icc),affineLine_volume_map a l hl,smul_apply,smul_eq_mul,←mul_assoc]
  have h : (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2) := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [h,←ENNReal.ofReal_mul (by norm_num :0 ≤ (1/2:ℝ))]
  congr 2
  ring

theorem conditionalUniform_support (a l:ℝ)(hl:0 ≤ l) :
    ∀ᵐx∂conditionalUniform a l,dist x a ≤ l := by
  unfold conditionalUniform
  rw [ae_map_iff (by fun_prop) (show MeasurableSet {x:ℝ|dist x a ≤ l} from
    measurableSet_le (by fun_prop) measurable_const)]
  filter_upwards [uniformSegmentInput_ae] with u hu
  rw [Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_nonneg hl]
  exact mul_le_of_le_one_right hl hu

theorem conditionalUniform_miss (a l b s:ℝ)(hl:0 ≤ l)(hmiss:s+l ≤ |a-b|):
    conditionalUniform a l (ball b s)=0 := by
  have h := conditionalUniform_support a l hl
  rw [←compl_mem_ae_iff]
  filter_upwards [h] with x hx
  intro hball
  have hh := dist_triangle a x b
  rw [dist_comm a x,Real.dist_eq a b] at hh
  have hx':dist x b < s:=hball
  linarith

theorem conditionalUniform_big (a l b R:ℝ)(hl:0 ≤ l)(hfit:|a-b|+l<R):
    conditionalUniform a l (ball b R)=1 := by
  rw [←mem_ae_iff_prob_eq_one measurableSet_ball]
  filter_upwards [conditionalUniform_support a l hl] with x hx
  have hh:=dist_triangle x a b
  exact mem_ball.mpr (hh.trans_lt (by rw [Real.dist_eq a b];linarith))

/-- For a long uniform interval intersecting the tested small interval,
a concrete interval of length min(l,r) lies inside both its support
and the actual large test interval. -/
theorem line_intersection_volume_lower {a l b r t:ℝ}(hl:0 < l)(hr:0 < r)(ht:0 < t)(ht1:t < 1)
    (hmeet:(ball b (t*r)∩Icc (a-l) (a+l)).Nonempty):
    ENNReal.ofReal (min l r) ≤ volume (ball b (25*r)∩Icc (a-l) (a+l)) := by
  obtain ⟨z,hz,hzI⟩:=hmeet
  have hz':|z-b| < t*r:=by simpa [mem_ball,Real.dist_eq] using hz
  let m:=min l r
  have hm:0 < m:=lt_min hl hr
  rcases le_or_gt z a with hza|hza
  · have hSub:Icc z (z+m) ⊆ ball b (25*r)∩Icc (a-l) (a+l) := by
      intro x hx
      refine ⟨?_,⟨by linarith [hzI.1,hx.1],by linarith [hx.2,min_le_left l r]⟩⟩
      have hdist:dist x z ≤ m := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith [hx.2]
      refine mem_ball.mpr ((dist_triangle x z b).trans_lt ?_)
      rw [Real.dist_eq z b]
      nlinarith [min_le_right l r]
    refine (measure_mono hSub).trans' ?_
    rw [Real.volume_Icc,add_sub_cancel_left]
  · have hSub:Icc (z-m) z ⊆ ball b (25*r)∩Icc (a-l) (a+l) := by
      intro x hx
      refine ⟨?_,⟨by linarith [hx.1,min_le_left l r],by linarith [hzI.2,hx.2]⟩⟩
      have hdist:dist x z ≤ m := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.2)]
        linarith [hx.1]
      refine mem_ball.mpr ((dist_triangle x z b).trans_lt ?_)
      rw [Real.dist_eq z b]
      nlinarith [min_le_right l r]
    refine (measure_mono hSub).trans' ?_
    rw [Real.volume_Icc,sub_sub_cancel]

/-- True conditional large-distance estimate: no normalized restriction
is treated as uniformly perfect. -/
theorem conditionalUniform_far_ratio {a l b r t:ℝ}(hr:0 < r)(ht:0 < t)(ht1:t < 1)
    (hl:Real.sqrt t*r < l):
    conditionalUniform a l (ball b (t*r)) ≤ ENNReal.ofReal (2*Real.sqrt t)*
      conditionalUniform a l (ball b (25*r)) := by
  have hs:0 < Real.sqrt t:=Real.sqrt_pos.mpr ht
  have hs1:Real.sqrt t < 1:=by simpa using (Real.sqrt_lt_sqrt (show 0 ≤ t from ht.le) ht1)
  have hl0:0 < l:=(mul_pos hs hr).trans hl
  by_cases hmeet:(ball b (t*r)∩Icc (a-l) (a+l)).Nonempty
  · have hlo:=line_intersection_volume_lower hl0 hr ht ht1 hmeet
    have hhi : volume (ball b (t*r)∩Icc (a-l) (a+l)) ≤ ENNReal.ofReal (2*t*r) := by
      refine (measure_mono inter_subset_left).trans_eq ?_
      rw [Real.ball_eq_Ioo,Real.volume_Ioo]
      congr 1
      ring
    have hsmin : Real.sqrt t*r ≤ min l r := le_min hl.le (by nlinarith)
    have hComp : 2*t*r ≤ (2*Real.sqrt t)*min l r := by
      have hh:=mul_le_mul_of_nonneg_left hsmin (show 0 ≤ 2*Real.sqrt t by positivity)
      nlinarith [Real.sq_sqrt ht.le]
    have hProd : ENNReal.ofReal (2*t*r)  ≤  ENNReal.ofReal (2*Real.sqrt t)*
        volume (ball b (25*r)∩Icc (a-l) (a+l)) := by
      refine (ENNReal.ofReal_le_ofReal hComp).trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right hlo _
    rw [conditionalUniform_apply a l hl0 _ measurableSet_ball,
      conditionalUniform_apply a l hl0 _ measurableSet_ball]
    exact (mul_le_mul_right (hhi.trans hProd) _).trans_eq (by ac_rfl)
  · rw [conditionalUniform_apply a l hl0 _ measurableSet_ball,Set.not_nonempty_iff_eq_empty.mp hmeet,
      measure_empty,mul_zero]
    exact bot_le

end
end R543.Actual
