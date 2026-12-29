module
public import R532.ActualStationaryLocal
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualStationary_deriv_lower {d k:ℝ}(hd:0<d)(hk:0<k)
    {f:ℝ→ℝ}(hf:ContDiff ℝ 2 f)(h0:deriv f 0=0)
    (hK:∀x∈Icc (-d) d,deriv (deriv f) x≤ -k):
    ∀x∈Icc (-d) d,k*|x|≤|deriv f x|:=by
  let g:ℝ→ℝ:=fun x=>deriv f x+k*x
  have hD(x:ℝ):HasDerivAt g (deriv (deriv f) x+k) x:=by
    have he:g=deriv f+(fun y:ℝ=>k*y):=rfl
    rw [he]
    simpa using ((hf.differentiable_deriv_two x).hasDerivAt.add
      ((hasDerivAt_id x).const_mul k))
  have hAnti:AntitoneOn g (Icc (-d) d):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact ((hf.continuous_deriv (by norm_num)).add (continuous_const.mul continuous_id)).continuousOn
    · exact fun x hx=>(hD x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hD x).deriv]
      have H:=hK x (interior_subset hx)
      linarith
  have hZ:(0:ℝ)∈Icc (-d) d:=⟨by linarith,hd.le⟩
  have hG:g 0=0:=by simp [g,h0]
  intro x hx
  rcases le_total x 0 with hx0|hx0
  · have H:=hAnti hx hZ hx0
    rw [hG] at H
    change 0≤deriv f x+k*x at H
    rw [abs_of_nonpos hx0]
    linarith [le_abs_self (deriv f x)]
  · have H:=hAnti hZ hx hx0
    rw [hG] at H
    change deriv f x+k*x≤0 at H
    rw [abs_of_nonneg hx0]
    linarith [neg_le_abs (deriv f x)]

/-- Genuine scaled nonstationary control on any subinterval away from
the stationary point. This uses the actual negative curvature and
bounded amplitude variation, not a stationary-phase remainder premise. -/
theorem actualStationary_outer_interval {d k M L R a b:ℝ}
    (hd:0<d)(hk:0<k)(hL:0<L)(hR:0<R)(hM:0≤M)
    (hab:a≤b)(hSub:Icc a b⊆Icc (-d) d)
    {f:ℝ→ℝ}(hf:ContDiff ℝ 2 f)(h0:deriv f 0=0)
    (hK:∀x∈Icc (-d) d,deriv (deriv f) x≤ -k)
    (A:ℝ→ℝ→ℂ)(hA:∀t,ContDiff ℝ 1 (A t))
    (hBound:∀x∈Icc (-d) d,‖A L x‖≤M ∧ ‖deriv (A L) x‖≤M)
    (hAway:∀x∈Icc a b,R/L≤|x|):
    ‖∫x in a..b,actualStationaryIntegrand f A L x‖≤(4/(k*L*R))*(M+2*d*M):=by
  have hG:Continuous (fun x=>L^2*(f x-f 0)):=by fun_prop
  have hU:Continuous (fun x=>L^2*deriv f x):=continuous_const.mul (hf.continuous_deriv (by norm_num))
  have hDU:Continuous (fun x=>L^2*deriv (deriv f) x):=
    continuous_const.mul ((hf.deriv' (n:=1)).continuous_deriv_one)
  have hDf(x:ℝ):HasDerivAt (fun y=>L^2*(f y-f 0)) (L^2*deriv f x) x:=by
    simpa using (((hf.differentiable (by norm_num) x).hasDerivAt.sub_const (f 0)).const_mul (L^2))
  have hDu(x:ℝ):HasDerivAt (fun y=>L^2*deriv f y) (L^2*deriv (deriv f) x) x:=
    (hf.differentiable_deriv_two x).hasDerivAt.const_mul _
  have hLow(x)(hx:x∈Icc a b):k*L*R≤|L^2*deriv f x|:=by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have H: k*(R/L)≤|deriv f x|:=
      (mul_le_mul_of_nonneg_left (hAway x hx) hk.le).trans
        (actualStationary_deriv_lower hd hk hf h0 hK x (hSub hx))
    have H':=mul_le_mul_of_nonneg_left H (sq_nonneg L)
    have Hx:L^2*(k*(R/L))=k*L*R:=by field_simp <;> ring
    rwa [Hx] at H'
  have hV:=actualOscillation_first_weighted hab (show 0<k*L*R by positivity)
    (fun x=>L^2*(f x-f 0)) (fun x=>L^2*deriv f x) (fun x=>L^2*deriv (deriv f) x)
    hG.continuousOn hU.continuousOn hDU.continuousOn (fun x _=>hDf x) (fun x _=>hDu x)
    hLow (Or.inr (fun x hx=>mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      ((hK x (hSub hx)).trans (neg_nonpos.mpr hk.le))))
    (A L) (deriv (A L)) (hA L).continuous.continuousOn (hA L).continuous_deriv_one.continuousOn
    (fun x _=>((hA L).differentiable (by norm_num) x).hasDerivAt)
  have hD:IntervalIntegrable (fun x=>‖deriv (A L) x‖) volume a b:=
    (hA L).continuous_deriv_one.norm.intervalIntegrable a b
  have hI:(∫x in a..b,‖deriv (A L) x‖)≤2*d*M:=by
    calc
      _ ≤ ∫x in a..b,M := intervalIntegral.integral_mono_on hab hD
        (intervalIntegrable_const) (fun x hx=>(hBound x (hSub hx)).2)
      _ = (b-a)*M := by simp
      _ ≤ 2*d*M := by
        apply mul_le_mul_of_nonneg_right _ hM
        linarith [(hSub (show a∈Icc a b from ⟨le_rfl,hab⟩)).1,
          (hSub (show b∈Icc a b from ⟨hab,le_rfl⟩)).2]
  exact hV.trans (mul_le_mul_of_nonneg_left (add_le_add ((hBound b
    (hSub ⟨hab,le_rfl⟩)).1) hI) (by positivity))

theorem actualStationary_outer_error {d k M L R:ℝ}
    (hd:0<d)(hk:0<k)(hL:0<L)(hR:0<R)(hM:0≤M)(hSize:R/L≤d)
    {f:ℝ→ℝ}(hf:ContDiff ℝ 2 f)(h0:deriv f 0=0)
    (hK:∀x∈Icc (-d) d,deriv (deriv f) x≤ -k)
    (A:ℝ→ℝ→ℂ)(hA:∀t,ContDiff ℝ 1 (A t))
    (hBound:∀x∈Icc (-d) d,‖A L x‖≤M ∧ ‖deriv (A L) x‖≤M):
    ‖(L:ℂ)*(∫x in -d..d,actualStationaryIntegrand f A L x)-
      (∫z in -R..R,actualStationaryIntegrand f A L (z/L))‖≤
      (8/(k*R))*(M+2*d*M):=by
  have hPos:0<R/L:=div_pos hR hL
  have hLe1:-d ≤ -R/L:=by rw [neg_div];linarith
  have hLe2:-R/L≤R/L:=by rw [neg_div];linarith
  let I:=actualStationaryIntegrand f A L
  have hI:Continuous I:=actualStationaryIntegrand_continuous hf.continuous (fun t=>(hA t).continuous) L
  have h1:=actualStationary_outer_interval hd hk hL hR hM hLe1
    (show Icc (-d) (-R/L)⊆Icc (-d) d from Icc_subset_Icc le_rfl (by linarith))
    hf h0 hK A hA hBound (fun x hx=>by
      have H:=hx.2;rw [neg_div] at H;linarith [neg_le_abs x])
  have h2:=actualStationary_outer_interval hd hk hL hR hM hSize
    (show Icc (R/L) d⊆Icc (-d) d from Icc_subset_Icc (by linarith) le_rfl)
    hf h0 hK A hA hBound (fun x hx=>hx.1.trans (le_abs_self _))
  have hSplit:(∫x in -d..d,I x)=(∫x in -d.. -R/L,I x)+
      (∫x in -R/L..R/L,I x)+(∫x in R/L..d,I x):=by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI.intervalIntegrable _ _) (hI.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI.intervalIntegrable _ _) (hI.intervalIntegrable _ _)]
  rw [actualStationary_local_change hL]
  change ‖(L:ℂ)*(∫x in -d..d,I x)-(L:ℂ)*(∫x in -R/L..R/L,I x)‖≤_
  rw [hSplit,show (L:ℂ)*((∫x in -d.. -R/L,I x)+(∫x in -R/L..R/L,I x)+(∫x in R/L..d,I x))-
    (L:ℂ)*(∫x in -R/L..R/L,I x)=(L:ℂ)*((∫x in -d.. -R/L,I x)+(∫x in R/L..d,I x)) by ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
  calc
    _ ≤ L*(‖∫x in -d.. -R/L,I x‖+‖∫x in R/L..d,I x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hL.le
    _ ≤ L*((4/(k*L*R))*(M+2*d*M)+(4/(k*L*R))*(M+2*d*M)) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) hL.le
    _ = _ := by field_simp [hk.ne',hR.ne',hL.ne'];ring

end
end R532
