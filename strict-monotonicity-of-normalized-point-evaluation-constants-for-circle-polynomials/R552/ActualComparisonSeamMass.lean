module
public import R552.ActualComparisonSymmetry
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def actualSeamXi0 (n : ℕ) (p : StrictExponent) (y : ℝ) :=
    if 0<y then actualComparisonXi n p y else 0

theorem actualComparisonXi_hasDerivAt {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {y : ℝ} (hy : 0<y) :
    HasDerivAt (actualComparisonXi n p) (deriv (actualComparisonXi n p) y) y := by
  let z := (y:ℂ)*Complex.I
  have hz : z∈upperHalfPlane := by simp [z,upperHalfPlane,Complex.mul_im,hy]
  have hd := actualComparisonL_domain hn p hp.le hz (by simp [z,Complex.mul_re]) (by simp [z,Complex.mul_re,Real.pi_pos.le])
  have hlin : HasDerivAt (fun y : ℝ=>(y:ℂ)*Complex.I) Complex.I y := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=y)).mul_const Complex.I
  have h := ((actualComparisonL_derivative hn p hz hd).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hlin
  have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h
  exact H.differentiableAt.hasDerivAt

theorem actualSeamXi0_hasDerivAt {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {y : ℝ} (hy : 0<y) :
    HasDerivAt (actualSeamXi0 n p) (deriv (actualComparisonXi n p) y) y :=
  (actualComparisonXi_hasDerivAt hn p hp hy).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds hy) fun y hy=>if_pos hy)

theorem actualSeamXi0_continuousOn {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) :
    ContinuousOn (actualSeamXi0 n p) (Ici 0) := by
  intro y hy
  rcases hy.out.eq_or_lt with H|H
  · subst y
    have h : ContinuousWithinAt (actualSeamXi0 n p) (Ioi 0) 0 := by
      change Tendsto (actualSeamXi0 n p) (𝓝[>] 0) (𝓝 (actualSeamXi0 n p 0))
      rw [show actualSeamXi0 n p 0=0 by simp [actualSeamXi0]]
      apply (actualComparisonXi_zero_limit hn p hp).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (if_pos hy).symm
    exact continuousWithinAt_Ioi_iff_Ici.mp h
  · exact (actualSeamXi0_hasDerivAt hn p hp H).continuousAt.continuousWithinAt

theorem actualSeamXi0_upper_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) :
    Tendsto (actualSeamXi0 n p) atTop (𝓝 (actualComparisonC p)) :=
  (actualComparisonXi_upper_limit hn p hp).congr' (Filter.Eventually.mono (eventually_gt_atTop (0:ℝ)) fun y hy=>(if_pos hy).symm)

theorem actualComparisonSeamMass_integrable {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) :
    IntegrableOn (deriv (actualComparisonXi n p)) (Ioi 0) := by
  apply integrableOn_Ioi_deriv_of_nonneg (g:=actualSeamXi0 n p) (actualSeamXi0_continuousOn hn p hp 0 le_rfl)
    (fun x hx=>actualSeamXi0_hasDerivAt hn p hp hx)
    (fun x hx=>(actualComparisonXi_derivative_pos hn p hp hx).le)
    (actualSeamXi0_upper_limit hn p hp)

theorem actualComparisonSeamMass_tail {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) {a : ℝ} (ha : 0≤a) :
    ∫ t in Ioi a,deriv (actualComparisonXi n p) t=actualComparisonC p-actualSeamXi0 n p a := by
  exact integral_Ioi_of_hasDerivAt_of_nonneg
    ((actualSeamXi0_continuousOn hn p hp a ha).mono (Ici_subset_Ici.mpr ha))
    (fun x hx=>actualSeamXi0_hasDerivAt hn p hp (ha.trans_lt hx))
    (fun x hx=>(actualComparisonXi_derivative_pos hn p hp (ha.trans_lt hx)).le)
    (actualSeamXi0_upper_limit hn p hp)

theorem actualComparisonSeamMass_total {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) :
    ∫ t in Ioi (0:ℝ),deriv (actualComparisonXi n p) t=actualComparisonC p := by
  rw [actualComparisonSeamMass_tail hn p hp le_rfl]
  simp [actualSeamXi0]

end R552
