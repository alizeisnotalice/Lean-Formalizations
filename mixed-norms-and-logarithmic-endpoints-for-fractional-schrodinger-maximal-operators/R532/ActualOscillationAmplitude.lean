module
public import R532.ActualOscillationSecond
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

/-- Weighted oscillatory integral estimate from actual primitive and
ordinary integration by parts. The derivative variation remains literal. -/
theorem actualOscillation_weighted {a b B:ℝ}(hab:a≤b)(hB:0≤B)
    (V A dA:ℝ→ℂ)(hV:ContinuousOn V (Icc a b))(hA:ContinuousOn A (Icc a b))
    (hdA:ContinuousOn dA (Icc a b))(hDA:∀x∈Icc a b,HasDerivAt A (dA x) x)
    (hPrim:∀x∈Icc a b,‖∫y in a..x,V y‖≤B):
    ‖∫x in a..b,A x*V x‖≤B*(‖A b‖+∫x in a..b,‖dA x‖):=by
  let U:ℝ→ℂ:=fun x=>∫y in a..x,V y
  have hInt:IntervalIntegrable V volume a b:=hV.intervalIntegrable_of_Icc hab
  have hU:ContinuousOn U (Icc a b):=by
    rw [←uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval' hInt left_mem_uIcc
  have hDU:∀x∈Ioo a b,HasDerivAt U (V x) x:=by
    intro x hx
    have hVX:ContinuousAt V x:=hV.continuousAt (Icc_mem_nhds hx.1 hx.2)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hV.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hV.mono Ioo_subset_Icc_self) x hx) hVX
  have hEq:∫x in a..b,A x*V x=A b*U b-A a*U a-∫x in a..b,dA x*U x:=by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa [uIcc_of_le hab] using hA
    · simpa [uIcc_of_le hab] using hU
    · rw [min_eq_left hab,max_eq_right hab];exact fun x hx=>hDA x (Ioo_subset_Icc_self hx)
    · simpa [min_eq_left hab,max_eq_right hab] using hDU
    · exact hdA.intervalIntegrable_of_Icc hab
    · exact hInt
  have hUa:U a=0:=intervalIntegral.integral_same
  rw [hUa,mul_zero,sub_zero] at hEq
  have hI:‖∫x in a..b,dA x*U x‖≤B*(∫x in a..b,‖dA x‖):=by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab ((hdA.mul hU).norm.intervalIntegrable_of_Icc hab)
      ((continuousOn_const.mul hdA.norm).intervalIntegrable_of_Icc hab)
    intro x hx
    change ‖dA x*U x‖≤B*‖dA x‖
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hPrim x hx) (norm_nonneg _)
  rw [hEq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,mul_add,mul_comm B ‖A b‖]
  exact add_le_add (mul_le_mul_of_nonneg_left (hPrim b ⟨hab,le_rfl⟩) (norm_nonneg _)) hI

theorem actualOscillation_first_weighted {a b lam:ℝ}(hab:a≤b)(hlam:0<lam)
    (f u du:ℝ→ℝ)(hf:ContinuousOn f (Icc a b))(hu:ContinuousOn u (Icc a b))
    (hdu:ContinuousOn du (Icc a b))(hfD:∀x∈Icc a b,HasDerivAt f (u x) x)
    (huD:∀x∈Icc a b,HasDerivAt u (du x) x)(hLower:∀x∈Icc a b,lam≤|u x|)
    (hSign:(∀x∈Icc a b,0≤du x)∨(∀x∈Icc a b,du x≤0))
    (A dA:ℝ→ℂ)(hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt A (dA x) x):
    ‖∫x in a..b,A x*actualPhaseExp f x‖≤(4/lam)*(‖A b‖+∫x in a..b,‖dA x‖):=by
  refine actualOscillation_weighted hab (by positivity) _ A dA (actualPhaseExp_continuousOn hf) hA hdA hDA ?_
  intro x hx
  have hSub:Icc a x⊆Icc a b:=Icc_subset_Icc le_rfl hx.2
  exact actualOscillation_first hx.1 hlam f u du (hf.mono hSub) (hu.mono hSub) (hdu.mono hSub)
    (fun y hy=>hfD y (hSub hy)) (fun y hy=>huD y (hSub hy)) (fun y hy=>hLower y (hSub hy))
    (hSign.imp (fun h y hy=>h y (hSub hy)) (fun h y hy=>h y (hSub hy)))

theorem actualOscillation_second_weighted {a b lam:ℝ}(hab:a≤b)(hlam:0<lam)
    (f u du:ℝ→ℝ)(hf:ContinuousOn f (Icc a b))(hu:ContinuousOn u (Icc a b))
    (hdu:ContinuousOn du (Icc a b))(hfD:∀x∈Icc a b,HasDerivAt f (u x) x)
    (huD:∀x∈Icc a b,HasDerivAt u (du x) x)
    (hLow:(∀x∈Icc a b,lam≤du x)∨(∀x∈Icc a b,du x≤ -lam))
    (A dA:ℝ→ℂ)(hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt A (dA x) x):
    ‖∫x in a..b,A x*actualPhaseExp f x‖≤(10/Real.sqrt lam)*(‖A b‖+∫x in a..b,‖dA x‖):=by
  refine actualOscillation_weighted hab (by positivity) _ A dA (actualPhaseExp_continuousOn hf) hA hdA hDA ?_
  intro x hx
  have hSub:Icc a x⊆Icc a b:=Icc_subset_Icc le_rfl hx.2
  exact actualOscillation_second hx.1 hlam f u du (hf.mono hSub) (hu.mono hSub) (hdu.mono hSub)
    (fun y hy=>hfD y (hSub hy)) (fun y hy=>huD y (hSub hy))
    (hLow.imp (fun h y hy=>h y (hSub hy)) (fun h y hy=>h y (hSub hy)))

end
end R532
