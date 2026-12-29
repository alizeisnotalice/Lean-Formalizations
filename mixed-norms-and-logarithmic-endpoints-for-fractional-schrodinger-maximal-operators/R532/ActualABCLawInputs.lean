module
public import R532.ActualABCMixtureMass

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem abcPosLaw_probability {d:ℝ}(hd:0<d)(X Y:Finset ℤ)(hX:X.Nonempty)(hY:Y.Nonempty):
    IsProbabilityMeasure (abcPosLaw d X Y):=
  abcProductSmear_probability (show 0<d/4 by positivity) X Y hX hY _ _

theorem abcNegLaw_probability {d:ℝ}(hd:0<d)(X Y:Finset ℤ)(hX:X.Nonempty)(hY:Y.Nonempty):
    IsProbabilityMeasure (abcNegLaw d X Y):=
  abcProductSmear_probability (show 0<d/4 by positivity) X Y hX hY _ _

/-- The actual OSW starting hypotheses for the two smeared signed grid
products. All Frostman bounds apply to every positive radius; copies
are a fixed distance apart; the initial two-sided tube exponent is the
minimum input dimension. -/
theorem abcLaws_initial {d s t A B:ℝ}(hd:0<d)(hs : 0 ≤ s)(hs1 : s ≤ 1)(ht : 0 ≤ t)(ht1 : t ≤ 1)
    (hA:1≤A)(hB:1≤B)(X Y:Finset ℤ)(hX:X.Nonempty)(hY:Y.Nonempty)
    (hf:abcSlopeNC d s A X (fun x:ℤ=>d*(x:ℝ)))
    (hg:abcSlopeNC d t B Y (fun y:ℤ=>d*(y:ℝ))):
    (∀z:ℂ,∀r>0,(abcPosLaw d X Y).real (ball z r)≤16*(A*4^s)*(B*4^t)*r^(s+t)) ∧
    (∀z:ℂ,∀r>0,(abcNegLaw d X Y).real (ball z r)≤16*(A*4^s)*(B*4^t)*r^(s+t)) ∧
    oswPhysicalThin (abcNegLaw d X Y) (abcPosRect×ˢabcNegRect) (8*(A*4^s)*(B*4^t)) (min s t) ∧
    oswPhysicalThin (abcPosLaw d X Y) (abcNegRect×ˢabcPosRect) (8*(A*4^s)*(B*4^t)) (min s t):=by
  have hq:0<d/4:=by positivity
  have hAc:1≤A*4^s:=one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow (by norm_num) hs)
  have hBc:1≤B*4^t:=one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow (by norm_num) ht)
  have hfq:=abcSlopeNC_quarter hd X _ hf
  have hgq:=abcSlopeNC_quarter hd Y _ hg
  have hgn:=abcSlopeNC_neg Y _ hgq
  letI := abcPosLaw_probability hd X Y hX hY
  letI := abcNegLaw_probability hd X Y hX hY
  refine ⟨?_,?_,?_,?_⟩
  · intro z r hr
    have H:=abcProductSmear_frostman hq hs hs1 ht ht1 (zero_le_one.trans hAc) (zero_le_one.trans hBc)
      X Y hX hY _ _ hfq hgq z r hr
    have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
    rw [ENNReal.toReal_ofReal (by positivity)] at H'
    exact H'
  · intro z r hr
    have H:=abcProductSmear_frostman hq hs hs1 ht ht1 (zero_le_one.trans hAc) (zero_le_one.trans hBc)
      X Y hX hY _ _ hfq hgn z r hr
    have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
    rw [ENNReal.toReal_ofReal (by positivity)] at H'
    exact H'
  · exact abcProductSmear_initialThin hq hs hs1 ht ht1 hAc hBc X Y hX hY _ _ hfq hgn _
  · exact abcProductSmear_initialThin hq hs hs1 ht ht1 hAc hBc X Y hX hY _ _ hfq hgq _

theorem abcLaws_relation_full {d:ℝ}(hd:0<d)(hd1:d≤1)(X Y:Finset ℤ)(hX:X.Nonempty)(hY:Y.Nonempty)
    (hXb:∀x∈X,d*(x:ℝ)∈Icc (0:ℝ) 1)
    (hYb:∀y∈Y,d*(y:ℝ)∈Icc (1:ℝ) 2):
    ((abcPosLaw d X Y).prod (abcNegLaw d X Y)).real (abcPosRect×ˢabcNegRect)=1:=by
  letI := abcPosLaw_probability hd X Y hX hY
  letI := abcNegLaw_probability hd X Y hX hY
  obtain ⟨hp,hn⟩:=abcLaws_supported hd hd1 X Y hX hY hXb hYb
  rw [Measure.real,Measure.prod_prod,hp,hn,mul_one,ENNReal.toReal_one]

end
end R532.OS29
