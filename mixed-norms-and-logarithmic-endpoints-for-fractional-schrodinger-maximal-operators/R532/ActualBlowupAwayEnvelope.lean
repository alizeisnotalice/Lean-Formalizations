module
public import R532.ActualBlowupRadialIntegrals
public import R532.ActualEndpointStrong

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualBlowup_uniform_away {α slo D R:ℝ}
    (hα:0<α)(hα1:α<1)(hslo:0<slo)(hslo1:slo≤1/2)(hD:0≤D)(hR:0<R)(hR1:R<1):
    ∃C:ℝ,0<C∧∀s∈Icc slo (1/2),∀γ∈Icc 0 D,∀κ∈Icc 0 D,∀τ∈Icc 0 D,
      ∀t:ℝ,|t| ≤1→∀x:ℝ,R≤|x| →
        ‖actualFractionalKernel α s γ κ τ t x‖≤(if |x|≤1 then C else C*|x|^(-1-α)):=by
  let A:=max 1 (actualStarScale α 1 R)
  have hA:1≤A:=le_max_left _ _
  obtain ⟨B,hB,hNear⟩:=actualBlowup_bounded_scale_kernel hα hα1 hslo hslo1 hD hA
  obtain ⟨F,hF,hFar⟩:=actualBlowup_uniform_far hα hα1 hslo hslo1 hD
  let C:=B*R^(slo-1)+F
  have hC:0<C:=by dsimp[C];positivity
  refine ⟨C,hC,fun s hs γ hγ κ hκ τ hτ t ht x hx=>?_⟩
  have hX:0< |x|:=hR.trans_le hx
  have hγ':γ∈Icc (-D) D:=⟨by linarith [hγ.1],hγ.2⟩
  have hκ':κ∈Icc (-D) D:=⟨by linarith [hκ.1],hκ.2⟩
  have hτ':τ∈Icc (-D) D:=⟨by linarith [hτ.1],hτ.2⟩
  have hs0:0<s:=hslo.trans_le hs.1
  let r:=|x|
  have hr:0<r:=hX
  have hC':0≤B*R^(slo-1):=by positivity
  by_cases hr1:1<r
  · have H:=hFar s hs γ hγ κ hκ τ hτ t ht x hr1.le
    rw [if_neg (not_le.mpr hr1)]
    exact H.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC') (Real.rpow_nonneg hr.le _))
  · have hr1':r≤1:=le_of_not_gt hr1
    have hS:actualStarScale α |t| r≤A:=by
      have hN0:0≤α*|t|/r:=by positivity
      have hN:α*|t|/r≤α*1/R:=by
        calc
          _≤α*1/r:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hα.le) hr.le
          _≤_:=div_le_div_of_nonneg_left (by positivity) hR hx
      apply le_trans _ (le_max_right _ _)
      unfold actualStarScale
      apply Real.sqrt_le_sqrt
      have hN':actualStarFrequency α |t| r≤actualStarFrequency α 1 R:=
        Real.rpow_le_rpow hN0 hN (one_div_nonneg.mpr (sub_nonneg.mpr hα1.le))
      exact mul_le_mul ht (Real.rpow_le_rpow (Real.rpow_nonneg hN0 _) hN' hα.le)
        (Real.rpow_nonneg (Real.rpow_nonneg hN0 _) _) zero_le_one
    have H:=hNear s hs γ hγ' κ hκ' τ hτ' |t| ⟨abs_nonneg _,ht⟩ r ⟨hr,hr1'⟩ hS
    have hW:=actualBlowup_nonnegative_logWeight γ κ τ (1/r) hγ.1 hκ.1 hτ.1
    have H':‖actualFractionalKernel α s γ κ τ |t| r‖≤B*r^(s-1):=H.trans (div_le_self (by positivity) hW)
    have hEq:‖actualFractionalKernel α s γ κ τ t x‖=‖actualFractionalKernel α s γ κ τ |t| r‖:=by
      have he:actualFractionalKernel α s γ κ τ t x=actualFractionalKernel α s γ κ τ t r:=by
        rcases le_total 0 x with h|h
        · simp [r,abs_of_nonneg h]
        · simp [r,abs_of_nonpos h,actualFractionalKernel_even]
      rw [he]
      rcases le_total 0 t with h|h
      · rw [abs_of_nonneg h]
      · have E:=actualKernel_time_conj hα hα1 hs0 (neg_nonneg.mpr h) hr hr1' γ κ τ
        rw [neg_neg] at E
        rw [abs_of_nonpos h,E,Complex.norm_conj]
    rw [hEq]
    have hBound:r^(s-1)≤R^(slo-1):=
      (Real.rpow_le_rpow_of_exponent_ge hr hr1' (by linarith [hs.1])).trans
        (Real.rpow_le_rpow_of_nonpos hR hx (by linarith))
    rw [if_pos hr1']
    exact H'.trans ((mul_le_mul_of_nonneg_left hBound hB.le).trans (le_add_of_nonneg_right hF.le))

end
end R532
