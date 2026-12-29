module
public import R532.Gliding.ShortTimeDualFinite

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def shortDualSign (z:ℂ):ℂ:=(starRingEnd ℂ z)/(‖z‖:ℂ)

theorem shortDualSign_norm (z:ℂ):‖shortDualSign z‖≤1:=by
  unfold shortDualSign
  rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  by_cases h:‖z‖=0
  · rw [h,zero_div];norm_num
  · rw [div_self h]

theorem shortDualSign_pair (z:ℂ):z*shortDualSign z=(‖z‖:ℂ):=by
  by_cases hz:z=0
  · simp [hz,shortDualSign]
  · unfold shortDualSign
    rw [←mul_div_assoc,Complex.mul_conj']
    have hn:((‖z‖:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp [hn]

theorem shortDualSign_measurable {K:ℝ→ℂ}(hK:Measurable K):
    Measurable (fun x=>shortDualSign (K x)):=
  (Complex.continuous_conj.measurable.comp hK).div (Complex.continuous_ofReal.measurable.comp hK.norm)

theorem shortDual_infty_restricted {K:ℝ→ℂ}(hK:Measurable K)(hI:Integrable K)(R:ℝ)(hR:0<R)
    {P:Set ℝ}(hP:MeasurableSet P)(hSub:P⊆Icc (-R) R)(S:ℝ≥0∞)
    (hBound:∀g:GlideSchwartz,‖∫x,K x*g x‖ₑ≤S*eLpNorm g ∞ volume):
    (∫⁻ x in P,‖K x‖ₑ)≤2*S:=by
  let h:=P.indicator (fun x=>shortDualSign (K x))
  have hm:Measurable h:=(shortDualSign_measurable hK).indicator hP
  have hn:∀x,‖h x‖≤1:=by
    intro x
    unfold h
    by_cases hx:x∈P
    · rw [indicator_of_mem hx];exact shortDualSign_norm _
    · rw [indicator_of_notMem hx,norm_zero];norm_num
  have hSupp:∀x:ℝ,R< |x|→h x=0:=by
    intro x hx
    exact indicator_of_notMem (fun H=>not_lt_of_ge (abs_le.mpr (hSub H)) hx) _
  have hEq:h=(Icc (-R) R).indicator h:=by
    funext x
    by_cases hx:x∈Icc (-R) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact hSupp x (lt_of_not_ge (fun hx'=>hx (abs_le.mp hx')))
  have hM:MemLp h 2 volume:=by
    rw [hEq]
    apply (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
    exact MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hn)
  have H:=shortDual_infty_extension hI hM hR hSupp S hBound
  let g:=fun x=>K x*shortDualSaturate 1 (h x)
  have hG:Integrable g:=hI.mul_bdd (c:=1) ((shortDualSaturate_smooth (B:=1) (by norm_num)).continuous.measurable.comp hm).aestronglyMeasurable (ae_of_all _ (fun x=>(shortDualSaturate_norm (B:=1) (by norm_num) _).1))
  let Q:=fun x:ℝ=>if x∈P then ‖K x‖/2 else 0
  have hQi:Integrable Q:=by
    have H:Q=P.indicator (fun x=>‖K x‖/2):=by funext x;by_cases h:x∈P <;> simp [Q,h]
    rw [H]
    exact (hI.norm.div_const 2).indicator hP
  have hRe:∀x:ℝ,Q x≤(g x).re:=by
    intro x
    by_cases hx:x∈P
    · have he:h x=shortDualSign (K x):=indicator_of_mem hx _
      have hp:1/2≤1/Real.sqrt (1^2+Complex.normSq (h x)):=shortDualSaturate_scale_lower (B:=1) (by norm_num) (hn x)
      have hg:g x=((1/Real.sqrt (1^2+Complex.normSq (h x)):ℝ):ℂ)*((‖K x‖:ℝ):ℂ):=by
        unfold g shortDualSaturate
        rw [←mul_assoc,mul_comm (K x),mul_assoc,he,shortDualSign_pair]
      rw [hg,←Complex.ofReal_mul,Complex.ofReal_re]
      change (if x∈P then ‖K x‖/2 else 0)≤_
      rw [if_pos hx]
      linarith only [mul_le_mul_of_nonneg_right hp (norm_nonneg (K x))]
    · rw [show g x=0 by unfold g h;rw [indicator_of_notMem hx,shortDualSaturate_zero,mul_zero],Complex.zero_re]
      simp [Q,hx]
  have Hre:(∫x,Q x)≤(∫x,g x).re:=by
    change (∫x,Q x)≤RCLike.re (∫x,g x)
    rw [←integral_re hG]
    exact integral_mono hQi hG.re hRe
  have hNorm:ENNReal.ofReal (∫x,Q x)≤‖∫x,g x‖ₑ:=by
    rw [←ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Hre.trans (Complex.re_le_norm _))
  have hQint: (∫x,Q x)=(∫x in P,‖K x‖)/2:=by
    have H:Q=P.indicator (fun x=>‖K x‖/2):=by funext x;by_cases h:x∈P <;> simp [Q,h]
    rw [H,integral_indicator hP,integral_div]
  have hHalf:(∫⁻ x in P,‖K x‖ₑ)/2≤S:=by
    have HH:=hNorm.trans H
    rw [hQint,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ofReal_integral_norm_eq_lintegral_eNorm hI.restrict,ENNReal.ofReal_ofNat] at HH
    exact HH
  have HH:=(ENNReal.div_le_iff (by norm_num: (2:ℝ≥0∞)≠0) (by norm_num:(2:ℝ≥0∞)≠∞)).mp hHalf
  simpa only [mul_comm] using HH

end
end R532
