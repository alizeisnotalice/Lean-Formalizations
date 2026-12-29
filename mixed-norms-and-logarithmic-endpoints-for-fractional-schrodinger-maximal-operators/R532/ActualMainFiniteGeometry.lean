module
public import R532.ActualMovingInterpolation
public import R532.ActualMixedNecessary
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMain_finite_critical_eq {α p q:ℝ}(hp:0<p)(hq:0<q):
    actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)=
      max (1/p-1/q) (max (actualMovingOrder α p q) (actualFocusingOrder α p q)):=by
  unfold actualMixedCriticalOrder actualMixedD actualMixedP actualMixedF actualMovingOrder actualFocusingOrder
  simp only [one_div,ENNReal.toReal_inv,ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal hq.le]
  ring_nf

theorem actualMain_order_diffs (α p q:ℝ):
    actualMovingOrder α p q-(1/p-1/q)=α*(1/q-1/p/2) ∧
      actualFocusingOrder α p q-(1/p-1/q)=α*(1/2-1/p) ∧
      actualMovingOrder α p q-actualFocusingOrder α p q=α*(1/p/2+1/q-1/2):=by
  unfold actualMovingOrder actualFocusingOrder
  constructor
  · ring
  constructor <;> ring

theorem actualMain_zero_order {α p q:ℝ}(hα:0<α)(hp:0<p)(hp2:p≤2)(hq:2*p≤q):
    actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)=1/p-1/q:=by
  have hq0:0<q:=lt_of_lt_of_le (by positivity) hq
  obtain ⟨hP,hF,_⟩:=actualMain_order_diffs α p q
  rw [actualMain_finite_critical_eq hp hq0,max_eq_left]
  have hQ:1/q≤1/p/2:=by
    have H:=one_div_le_one_div_of_le (by positivity:0<2*p) hq
    exact H.trans_eq (by ring)
  have hD:1/2≤1/p:=one_div_le_one_div_of_le hp hp2
  exact max_le (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr hQ)])
    (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr hD)])

theorem actualMain_moving_order {α p q:ℝ}(hα:0<α)(h:ActualMovingInterior p q):
    actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)=actualMovingOrder α p q:=by
  have hp:0<p:=by linarith [h.1]
  have hq:0<q:=hp.trans h.2.2.1
  obtain ⟨_,_,_,_,hv1,hv2⟩:=(actualMovingInterior_reciprocal hp hq).mp h
  obtain ⟨hP,_,hPF⟩:=actualMain_order_diffs α p q
  have hP':(1/p-1/q)≤actualMovingOrder α p q:=by nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hv1.le)]
  have hF':actualFocusingOrder α p q≤actualMovingOrder α p q:=by
    have H:0≤1/p/2+1/q-1/2:=by linarith
    nlinarith [mul_nonneg hα.le H]
  rw [actualMain_finite_critical_eq hp hq,max_eq_left hF',max_eq_right hP']

theorem actualMain_crossing_order {α p:ℝ}(hα:0<α)(hp:2<p)(hp3:p<3):
    actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal (2*p/(p-1)))=actualCrossingOrder α p:=by
  let q:=2*p/(p-1)
  have hp0:0<p:=by linarith
  have hq:0<q:=by unfold q;exact div_pos (by positivity) (by linarith)
  have he:1/q=(1-1/p)/2:=by unfold q;field_simp [hp0.ne',show p-1≠0 by linarith] <;> ring
  obtain ⟨_,hFD,hPF⟩:=actualMain_order_diffs α p q
  have hF':(1/p-1/q)≤actualFocusingOrder α p q:=by
    have H:1/p≤1/2:=(one_div_lt_one_div_of_lt zero_lt_two hp).le
    nlinarith [mul_nonneg hα.le (sub_nonneg.mpr H)]
  have hE:actualMovingOrder α p q=actualFocusingOrder α p q:=by rw [he] at hPF;nlinarith
  rw [actualMain_finite_critical_eq hp0 hq,hE,max_self,max_eq_right hF']
  unfold actualFocusingOrder actualCrossingOrder
  rw [show 1/q=(1-1/p)/2 from he,show (1-α)/p=(1-α)*(1/p) by ring,show (3/2-α)/p=(3/2-α)*(1/p) by ring]
  ring

theorem actualMain_focusing_order {α p q:ℝ}(hα:0<α)(hp:2<p)(hpq:p≤q)(hq:2*p/(p-1)<q):
    actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)=actualFocusingOrder α p q:=by
  have hp0:0<p:=by linarith
  have hq0:0<q:=hp0.trans_le hpq
  have hCrit:0<2*p/(p-1):=div_pos (by positivity) (by linarith)
  have hV:1/q<(1-1/p)/2:= (one_div_lt_one_div_of_lt hCrit hq).trans_eq (by field_simp [hp0.ne',show p-1≠0 by linarith] <;> ring)
  obtain ⟨_,hFD,hPF⟩:=actualMain_order_diffs α p q
  have hF':(1/p-1/q)≤actualFocusingOrder α p q:=by
    have H:1/p≤1/2:=(one_div_lt_one_div_of_lt zero_lt_two hp).le
    nlinarith [mul_nonneg hα.le (sub_nonneg.mpr H)]
  have hE:actualMovingOrder α p q≤actualFocusingOrder α p q:=by
    have H:1/p/2+1/q-1/2≤0:=by linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.le H]
  rw [actualMain_finite_critical_eq hp0 hq0,max_eq_right hE,max_eq_right hF']

theorem actualMain_diagonal_small_order {α p:ℝ}(hα:0<α)(hp:1<p)(hp3:p<3):
    actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal p)=α/(2*p):=by
  have hp0:0<p:=by linarith
  obtain ⟨hP,_,hPF⟩:=actualMain_order_diffs α p p
  have hP':(1/p-1/p)≤actualMovingOrder α p p:=by
    have H:0≤1/p-1/p/2:=by linarith [one_div_pos.mpr hp0]
    nlinarith [mul_nonneg hα.le H]
  have hF':actualFocusingOrder α p p≤actualMovingOrder α p p:=by
    have H:1/3<1/p:=one_div_lt_one_div_of_lt hp0 hp3
    have H':0≤1/p/2+1/p-1/2:=by linarith
    nlinarith [mul_nonneg hα.le H']
  rw [actualMain_finite_critical_eq hp0 hp0,max_eq_left hF',max_eq_right hP',actualMovingOrder_diag α hp0]

theorem actualMain_diagonal_large_order {α p:ℝ}(hα:0<α)(hp:3≤p):
    actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal p)=α*(1/2-1/p):=by
  have hp0:0<p:=by linarith
  obtain ⟨_,hFD,hPF⟩:=actualMain_order_diffs α p p
  have hF':(1/p-1/p)≤actualFocusingOrder α p p:=by
    have H:1/p≤1/2:=one_div_le_one_div_of_le zero_lt_two (by linarith)
    nlinarith [mul_nonneg hα.le (sub_nonneg.mpr H)]
  have hE:actualMovingOrder α p p≤actualFocusingOrder α p p:=by
    have H:1/p≤1/3:=one_div_le_one_div_of_le (by norm_num) hp
    have H':1/p/2+1/p-1/2≤0:=by linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.le H']
  rw [actualMain_finite_critical_eq hp0 hp0,max_eq_right hE,max_eq_right hF']
  unfold actualFocusingOrder;ring


/-- Exact representative coordinate regressions, not a substitute for
the preceding all-exponent geometry. -/
theorem actualMain_regression_orders {α:ℝ}(hα:0<α):
    actualMixedCriticalOrder α (ENNReal.ofReal (3/2)) 2=(1+α)/6 ∧
    actualMixedCriticalOrder α (ENNReal.ofReal (3/2)) 3=1/3 ∧
    actualMixedCriticalOrder α (ENNReal.ofReal (3/2)) 6=1/2 ∧
    actualMixedCriticalOrder α (ENNReal.ofReal (5/2)) (ENNReal.ofReal (10/3))=(1+α)/10 ∧
    actualMixedCriticalOrder α 2 4=1/4:=by
  have hI:ActualMovingInterior (3/2) 2:=by
    unfold ActualMovingInterior
    rw [actualMovingEdgeQ_eq_small (by norm_num: (3/2:ℝ)≤2)]
    norm_num
  have H₁:=actualMain_moving_order hα hI
  have H₂:=actualMain_zero_order (p:=3/2) (q:=3) hα (by norm_num) (by norm_num) (by norm_num)
  have H₃:=actualMain_zero_order (p:=3/2) (q:=6) hα (by norm_num) (by norm_num) (by norm_num)
  have H₄:=actualMain_crossing_order (p:=5/2) hα (by norm_num) (by norm_num)
  have H₅:=actualMain_zero_order (p:=2) (q:=4) hα (by norm_num) (by norm_num) (by norm_num)
  have hc₁:actualMovingOrder α (3/2) 2=(1+α)/6:=by unfold actualMovingOrder;ring
  have hc₄:actualCrossingOrder α (5/2)=(1+α)/10:=by unfold actualCrossingOrder;ring
  rw [hc₁] at H₁
  rw [hc₄] at H₄
  norm_num at H₁ H₂ H₃ H₄ H₅ ⊢
  exact ⟨H₁,H₂,H₃,H₄,H₅⟩

end
end R532
