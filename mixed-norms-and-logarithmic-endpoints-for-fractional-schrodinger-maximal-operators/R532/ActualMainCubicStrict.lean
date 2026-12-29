module
public import R532.ActualMainFinite
public import R532.ActualCriticalLogMonotone
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMain_paper_of_movingStrong {α s p q:ℝ}(H:ActualMovingStrong α s p q):
    mainPaperStrongBound α s 0 0 0 (ENNReal.ofReal p) (ENNReal.ofReal q) univ:=by
  unfold ActualMovingStrong at H
  unfold mainPaperStrongBound
  rwa [Measure.restrict_univ]

theorem actualMain_moving_of_paperStrong {α s p q:ℝ}(H:mainPaperStrongBound α s 0 0 0 (ENNReal.ofReal p) (ENNReal.ofReal q) univ):
    ActualMovingStrong α s p q:=by
  unfold mainPaperStrongBound at H
  rwa [Measure.restrict_univ] at H

theorem actualMain_movingStrong_smooth {α s s' p q:ℝ}(hp:1≤p)(hs:s<s')
    (H:ActualMovingStrong α s p q):ActualMovingStrong α s' p q:=
  actualMain_moving_of_paperStrong (mainPaperStrongBound_transfer hs
    (by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hp) (actualMain_paper_of_movingStrong H))

theorem actualMain_cubic_strict {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:α/6<s)
    (hLarge:ActualMainLargeDiagonal α):ActualMovingStrong α s 3 3:=by
  let ε:=min (1/2) ((s-α/6)/(2*(α+1)))
  have he:0<ε:=lt_min (by norm_num) (div_pos (sub_pos.mpr hs) (by positivity))
  have he1:ε≤1/2:=min_le_left _ _
  have he2 : ε * (2 * (α + 1)) ≤ s - α / 6 :=
    (le_div_iff₀ (show 0 < 2 * (α + 1) by positivity)).mp (min_le_right _ _)
  have he3:α*ε<s-α/6:=by nlinarith
  let p₀:=3-ε
  let p₁:=3+ε
  have hp₀:1<p₀:=by unfold p₀;linarith
  have hp03:p₀<3:=by unfold p₀;linarith
  have hp₁:3<p₁:=by unfold p₁;linarith
  have hp0:0<p₀:=by linarith
  have hp1:0<p₁:=by linarith
  have hd₀:α/(2*p₀)-α/6=α*ε/(6*p₀):=by unfold p₀;field_simp [show 3-ε≠0 by linarith];ring
  have hd₁:α*(1/2-1/p₁)-α/6=α*ε/(3*p₁):=by unfold p₁;field_simp [show 3+ε≠0 by linarith];ring
  have hs₀:α/(2*p₀)<s:=by
    have H:α*ε/(6*p₀)≤α*ε:=div_le_self (mul_nonneg hα.le he.le) (by linarith)
    linarith
  have hs₁:α*(1/2-1/p₁)<s:=by
    have H:α*ε/(3*p₁)≤α*ε:=div_le_self (mul_nonneg hα.le he.le) (by linarith)
    linarith
  have hsPos:0<s:=lt_trans (by positivity:0<α/6) hs
  have H₀:ActualMovingStrong α s p₀ p₀:=actualMain_movingStrong_smooth hp₀.le hs₀
    (diagonalCritical_strong_lt_three hα hα1 hp₀ hp03)
  have H₁:ActualMovingStrong α s p₁ p₁:=actualMain_movingStrong_smooth (by linarith) hs₁ (hLarge p₁ hp₁)
  have W₀:=actualMoving_weak_of_mass hα hsPos hp0 hp₀ (actualMoving_strong_mass hα hsPos hp₀ H₀)
  have W₁:=actualMoving_weak_of_mass hα hsPos hp1 (by linarith:1<p₁) (actualMoving_strong_mass hα hsPos (by linarith:1<p₁) H₁)
  exact actualMoving_strong_interpolation (ell:=1) hα hsPos hp0 hp03 hp₁ le_rfl le_rfl hp03 hp₁
    zero_lt_one (by rw [div_self hp0.ne',mul_one,one_mul]) (by rw [div_self hp1.ne',mul_one,one_mul]) W₀ W₁

theorem actualMain_finite_strict {α s γ κ τ p q:ℝ}(hα:0<α)(hα1:α<1)
    (hLarge:ActualMainLargeDiagonal α)(hZero:ActualMainZeroRegion α)
    (hp:1<p)(hpq:p≤q)(hs:actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)<s):
    mainPaperStrongBound α s γ κ τ (ENNReal.ofReal p) (ENNReal.ofReal q) univ:=by
  have hp1:1≤ENNReal.ofReal p:=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hp.le
  by_cases h:p=3∧q=3
  · obtain ⟨rfl,rfl⟩:=h
    rw [actualMain_diagonal_large_order hα (by norm_num)] at hs
    have hs':α/6<s:=by linarith
    let s₀:=(α/6+s)/2
    have hs₀:α/6<s₀:=by unfold s₀;linarith
    have hs₁:s₀<s:=by unfold s₀;linarith
    exact mainPaperStrongBound_transfer hs₁ hp1 (actualMain_paper_of_movingStrong (actualMain_cubic_strict hα hα1 hs₀ hLarge))
  exact mainPaperStrongBound_transfer hs hp1
    (actualMain_paper_of_movingStrong (actualMain_finite_critical_of_diagonal_zero hα hα1 hLarge hZero hp hpq h))

end
end R532
