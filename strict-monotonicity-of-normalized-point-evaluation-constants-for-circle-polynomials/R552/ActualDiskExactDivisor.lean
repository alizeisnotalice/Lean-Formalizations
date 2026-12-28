module
public import R552.ActualDiskDerivativeRootBound
public import R552.ActualDiskZeroPhaseCount
public import R552.ActualDiskTransformWide
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_disk_transform_order_lower {n:ℕ}{p r I:ℝ}{α:Multiset ℂ}{A:Polynomial ℂ}
    (hp:0<p)(hr0:0<r)(hr1:r<1)(hcard:α.card=n)(hα:∀t∈α,‖t‖<1)
    (hfac:∀w:ℂ,A.eval w=(α.map fun t=>1-conj t*w).prod)
    (hAd:A.natDegree≤n)(hA0:A.eval 0=1)
    (hmin:∀D:Polynomial ℂ,D.natDegree≤n→D.eval 0=1→diskWeightedObjective n p r A≤diskWeightedObjective n p r D)
    (hfree:∀z:ℂ,‖z‖≤1→A.eval z≠0)(hI:0<I)
    (hMass:(∫x:CirclePoint,(diskBoundaryDensity α p r I (circleCoord x):ℂ)∂circleProbability)=1)
    {M:ℂ→ℂ}(hM:∀w:ℂ,‖w‖<1→M w=diskCauchyTransform α p r I w):
    ∀t:ℂ,‖t‖<1→(((0:ℂ)::ₘα).count t:ℕ∞)≤analyticOrderAt (fun z=>M z-1) t:=by
  classical
  intro t ht
  have hm:ContinuousOn (diskBoundaryDensity α p r I) (Metric.sphere 0 1):=
    (diskBoundaryDensity_continuousOn α p r I hα hr0 hr1).mono Metric.sphere_subset_closedBall
  have H:=actual_disk_transform_order hm hMass
    (fun w hw=>(hM w hw).trans (diskCauchyTransform_eq_weightedCauchy hMass hα hr0 hr1 hw)) ht (α.count t)
    (fun j hj hJ=>actual_conj_moment_zero
      (actual_disk_stationary_moments hp hr0 hr1 hcard hα hfac hAd hA0 hmin hfree hI ht hj hJ))
  by_cases he:t=0
  · subst t
    simpa [Multiset.count_cons_self,Nat.add_comm] using H
  · simpa [Multiset.count_cons,he,Ne.symm he] using H

theorem actual_disk_transform_real_zero_bound {α:Multiset ℂ}{p r I:ℝ}{M:ℂ→ℂ}
    (hp:0<p)(hI:0<I)(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1)
    (hMass:(∫x:CirclePoint,(diskBoundaryDensity α p r I (circleCoord x):ℂ)∂circleProbability)=1)
    (hM:AnalyticOnNhd ℂ M (Metric.closedBall 0 1))
    (hEq:∀w:ℂ,‖w‖<1→M w=diskCauchyTransform α p r I w):
    ({z:ℂ|‖z‖=1∧(M z-1).re=0}:Set ℂ).encard≤((2*(α.card+1):ℕ):ℕ∞):=by
  have hB:= (actual_disk_extended_transform_boundary hMass hα hr0 hr1 hM hEq).2
  refine (Set.encard_le_encard (t:={z:ℂ|‖z‖=1∧diskBoundaryDensity α p r I z-1=0}) ?_).trans
    (actual_disk_density_level_root_bound hp hI hα hr0 hr1)
  intro z hz
  refine⟨hz.1,?_⟩
  have H:=hB z hz.1
  have hh:=hz.2
  simp only [Complex.sub_re,Complex.one_re] at hh
  linarith

theorem actual_disk_transform_not_zero {α:Multiset ℂ}{p r I:ℝ}{M:ℂ→ℂ}
    (hp:0<p)(hI:0<I)(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1)
    (hMass:(∫x:CirclePoint,(diskBoundaryDensity α p r I (circleCoord x):ℂ)∂circleProbability)=1)
    (hM:AnalyticOnNhd ℂ M (Metric.closedBall 0 1))
    (hEq:∀w:ℂ,‖w‖<1→M w=diskCauchyTransform α p r I w):
    ∃z∈Metric.closedBall (0:ℂ) 1,M z-1≠0:=by
  by_contra! h
  obtain ⟨z,hz,hIm⟩:=diskK_im_not_identically_zero hp hα hr0 hr1
  let Z:Circle:=⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
  let s:=Complex.arg (Z:ℂ)
  have hs:Circle.exp s=Z:=Circle.exp_arg Z
  let f(t:ℝ):ℝ:=diskBoundaryDensity α p r I (Circle.exp t:ℂ)-1
  have hf:f=(fun _=>0):=by
    funext t
    have hu:‖(Circle.exp t:ℂ)‖=1:=Circle.norm_coe _
    have hC:(Circle.exp t:ℂ)∈Metric.closedBall (0:ℂ) 1:=by rw[Metric.mem_closedBall,dist_zero_right,hu]
    have he:=h _ hC
    have H:=(actual_disk_extended_transform_boundary hMass hα hr0 hr1 hM hEq).2 _ hu
    have hh:=congrArg Complex.re he
    simp only[Complex.sub_re,Complex.one_re,Complex.zero_re] at hh
    change diskBoundaryDensity α p r I (Circle.exp t:ℂ)-1=0
    linarith
  have hD:=diskK_angular_log_density α p r I hI hα hr0 hr1 s
  change HasDerivAt f _ s at hD
  rw[hf,hs] at hD
  have he:=hD.unique (hasDerivAt_const s (0:ℝ))
  change (-2*(diskK α p r z).im)*diskBoundaryDensity α p r I z=0 at he
  exact hIm ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (diskBoundaryDensity_pos α p r I hI z).ne')).resolve_left (by norm_num))

/-- Purely finite multiplicity saturation, with no extra boundary zero or
extra inner order. The upper bound is the actual cyclic half-turn count. -/
theorem actual_disk_order_saturates {f:ℂ→ℂ}{R:ℝ}(hR:1<R)
    (hf:AnalyticOnNhd ℂ f (Metric.closedBall 0 R))(hn:∃z∈Metric.closedBall (0:ℂ) R,f z≠0)
    (β:Multiset ℂ)(hβ:∀z∈β,‖z‖<1)
    (hLower:∀z:ℂ,‖z‖<1→(β.count z:ℕ∞)≤analyticOrderAt f z)
    (hUpper:({z:ℂ|‖z‖=1∧(f z).re=0}:Set ℂ).encard≤((2*β.card:ℕ):ℕ∞)):
    ∀z:ℂ,‖z‖≤1→analyticOrderAt f z=(β.count z:ℕ∞):=by
  classical
  obtain ⟨S,m,hOrd,hOut,hS,hCount⟩:=actual_disk_zero_order_count hR hf hn
  have hC(z:ℂ)(hz:‖z‖≤1):z∈Metric.closedBall (0:ℂ) R:=by
    rw[Metric.mem_closedBall,dist_zero_right];exact hz.trans hR.le
  have hL(z:ℂ)(hz:‖z‖<1):β.count z≤m z:=by
    have H:=hLower z hz
    rwa[hOrd z (hC z hz.le),Nat.cast_le] at H
  have hBS:∀z∈β,z∈S:=by
    intro z hz
    have H:=hL z (hβ z hz)
    have H':0<β.count z:=Multiset.count_pos.mpr hz
    by_contra! h
    rw[hOut z h] at H
    omega
  have hsum:∑z∈S,β.count z=β.card:=Multiset.sum_count_eq_card hBS
  have hle(z:ℂ)(hz:z∈S):2*β.count z≤m z*phaseFactorWeight z:=by
    by_cases he:z∈β
    · have hZ:=hβ z he
      simp only [phaseFactorWeight,ite_eq_left hZ]
      simpa only [mul_comm] using Nat.mul_le_mul_left 2 (hL z hZ)
    · rw[Multiset.count_eq_zero_of_notMem he, mul_zero]
      exact Nat.zero_le _
  have hsumLe:(∑z∈S,m z*phaseFactorWeight z)≤2*β.card:=by exact_mod_cast hCount.trans hUpper
  have hEq(z:ℂ)(hz:z∈S):m z*phaseFactorWeight z=2*β.count z:=by
    by_contra! h
    have hlt:2*β.count z<m z*phaseFactorWeight z:=lt_of_le_of_ne (hle z hz) (Ne.symm h)
    have H:=Finset.sum_lt_sum (fun x hx=>hle x hx) ⟨z,hz,hlt⟩
    rw[←Finset.mul_sum,hsum] at H
    omega
  intro z hz
  rw[hOrd z (hC z hz)]
  congr 1
  by_cases hs:z∈S
  · have H:=hEq z hs
    by_cases hi:‖z‖<1
    · simp only[phaseFactorWeight,ite_eq_left hi] at H
      omega
    · have hZ:‖z‖=1:=le_antisymm hz (le_of_not_gt hi)
      have he:z∉β:=fun h=>hi (hβ z h)
      simp only[phaseFactorWeight,ite_eq_right hi,ite_eq_left hZ,mul_one,Multiset.count_eq_zero_of_notMem he,mul_zero] at H
      have hm:=hS z hs
      omega
  · have he:z∉β:=fun h=>hs (hBS z h)
    rw[hOut z hs,Multiset.count_eq_zero_of_notMem he]
end R552
