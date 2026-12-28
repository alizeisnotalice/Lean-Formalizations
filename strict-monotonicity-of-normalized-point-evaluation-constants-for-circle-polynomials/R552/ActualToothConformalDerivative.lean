module
public import R552.ActualToothODE
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def upperHalfPlane : Set ℂ := {z|0<z.im}

def periodicExp (z : ℂ) : ℂ := Complex.exp (z*Complex.I)

theorem periodicExp_norm_lt {z : ℂ} (hz : z∈upperHalfPlane) : ‖periodicExp z‖<1 := by
  rw [periodicExp,Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_sub,←Real.exp_zero]
  exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hz)

theorem periodicExp_derivative (z : ℂ) :
    HasDerivAt periodicExp (Complex.I*periodicExp z) z := by
  unfold periodicExp
  convert (Complex.hasDerivAt_exp (z*Complex.I)).comp z ((hasDerivAt_id z).mul_const Complex.I) using 1
  · rfl
  · ring

def periodicRootLog (s z : ℂ) : ℂ := Complex.log (1-periodicExp z/s)

theorem periodicRootLog_derivative {s z : ℂ} (hs : ‖s‖=1) (hz : z∈upperHalfPlane) :
    HasDerivAt (periodicRootLog s) (-Complex.I*periodicExp z/(s-periodicExp z)) z := by
  have hn : s≠0 := by intro h; simp [h] at hs
  have hnorm : ‖periodicExp z/s‖<1 := by rw [norm_div,hs,div_one]; exact periodicExp_norm_lt hz
  have hslit : 1-periodicExp z/s∈Complex.slitPlane := by
    apply Or.inl
    simp only [Complex.sub_re,Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt hnorm)
  have hd := (hasDerivAt_const z (1:ℂ)).sub ((periodicExp_derivative z).div_const s)
  have h := (Complex.hasDerivAt_log hslit).comp z hd
  unfold periodicRootLog
  convert h using 1
  · rfl
  · field_simp [hn,Complex.slitPlane_ne_zero hslit]
    ring

/-- Holomorphic primitive of i/G, expressed in genuine principal logs of
nonzero factors. A constant fixes the manuscript's seam normalization later. -/
def periodicToothPrimitive (n : ℕ) (p : StrictExponent) (z : ℂ) : ℂ :=
  ((1+(n:ℝ)*(p:ℝ)/2:ℝ):ℂ)*z+
    Complex.I*(2*periodicRootLog 1 z+
      ((p:ℝ):ℂ)*(∑ s∈(extremalPolynomial n p).roots.toFinset,periodicRootLog s z)-
      Complex.log (diskToothHerglotz n p (periodicExp z)))

theorem periodicToothPrimitive_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent)
    {z : ℂ} (hz : z∈upperHalfPlane) :
    HasDerivAt (periodicToothPrimitive n p)
      (diskToothHerglotz n p (periodicExp z))⁻¹ z := by
  let w := periodicExp z
  let H := diskToothHerglotz n p
  let S := (extremalPolynomial n p).roots.toFinset
  let b : ℂ := ((1+(n:ℝ)*(p:ℝ)/2:ℝ):ℂ)
  have hw : ‖w‖<1 := periodicExp_norm_lt hz
  have hP : 0<(H w).re := by
    have h := diskToothG_positive_im (n:=n) p hw
    simpa [diskToothG,H,Complex.mul_im] using h
  have hH0 : H w≠0 := by intro h; simp [h] at hP
  have hW : w≠0 := Complex.exp_ne_zero _
  have hH : HasDerivAt H (deriv H w) w := by
    apply DifferentiableAt.hasDerivAt
    apply AnalyticAt.differentiableAt
    apply diskToothHerglotz_analytic
    simp [Metric.mem_sphere,dist_eq_norm,ne_of_lt hw]
  have hHd := (Complex.hasDerivAt_log (show H w∈Complex.slitPlane from Or.inl hP)).comp z
    (hH.comp z (periodicExp_derivative z))
  have hS (s : ℂ) (hs : s∈S) : ‖s‖=1 :=
    (actual_extremal_root_property p (by simpa [S] using hs)).1
  have hsum := HasDerivAt.fun_sum (u:=S) (fun s hs => periodicRootLog_derivative (hS s hs) hz)
  have h := ((hasDerivAt_id z).const_mul b).add
    ((((periodicRootLog_derivative (s:=1) (by simp) hz).const_mul 2).add
      (hsum.const_mul ((p:ℝ):ℂ))).sub hHd |>.const_mul Complex.I)
  have hcard : S.card=n := by
    rw [Multiset.toFinset_card_of_nodup (actual_extremal_roots_nodup n p)]
    exact actual_extremal_roots_card n p
  have hode := actual_diskToothHerglotz_ODE hn p hw
  have hcoeff : toothAngularCoeff n p w=
      -b-2*w/(1-w)-((p:ℝ):ℂ)*(∑ s∈S,w/(s-w)) := by
    have h1 : w≠1 := by intro he; simp [he] at hw
    have hK (s : ℂ) (hs : s∈S) : toothKernel s w=-1-2*w/(s-w) := by
      have hn : s-w≠0 := sub_ne_zero.mpr (fun e => by have H := hS s hs; rw [e] at H; linarith)
      unfold toothKernel
      have hn' : w-s≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hn))
      field_simp [hn,hn']
      ring
    have hK1 : toothKernel 1 w=-1-2*w/(1-w) := by
      unfold toothKernel
      field_simp [sub_ne_zero.mpr h1.symm]
      ring
    unfold toothAngularCoeff
    rw [hK1,Finset.sum_congr rfl hK,Finset.sum_sub_distrib,Finset.sum_const,hcard,nsmul_eq_mul]
    have He : (∑ s∈S,2*w/(s-w))=2*(∑ s∈S,w/(s-w)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s hs; ring
    rw [He]
    unfold b
    push_cast
    ring
  convert h using 1
  · funext u; unfold periodicToothPrimitive; simp [b,S,H,Function.comp_def,Pi.sub_apply,Pi.add_apply]
  · rw [mul_one]
    change _=b+Complex.I*(2*(-Complex.I*w/(1-w))+((p:ℝ):ℂ)*
    (∑ s∈S,-Complex.I*w/(s-w))-(H w)⁻¹*(deriv H w*(Complex.I*w)))
    rw [show (∑ s∈S,-Complex.I*w/(s-w))=(-Complex.I)*(∑ s∈S,w/(s-w)) by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s hs; ring]
    calc (H w)⁻¹= (H w)⁻¹*((w*deriv H w)-toothAngularCoeff n p w*H w) := by
            rw [actual_diskToothHerglotz_ODE hn p hw]
            ring
      _=_ := by
        rw [hcoeff]
        field_simp [hH0]
        ring_nf
        simp [Complex.I_sq]

theorem periodicToothPrimitive_deriv_re_pos {n : ℕ} (hn : 0<n) (p : StrictExponent)
    {z : ℂ} (hz : z∈upperHalfPlane) :
    0<(deriv (periodicToothPrimitive n p) z).re := by
  rw [(periodicToothPrimitive_derivative hn p hz).deriv,Complex.inv_re]
  apply div_pos
  · have h := diskToothG_positive_im (n:=n) p (periodicExp_norm_lt hz)
    simpa [diskToothG,Complex.mul_im] using h
  · apply Complex.normSq_pos.mpr
    intro he
    have h := diskToothG_positive_im (n:=n) p (periodicExp_norm_lt hz)
    simp [diskToothG,he] at h

theorem periodicToothPrimitive_injOn {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    InjOn (periodicToothPrimitive n p) upperHalfPlane := by
  intro x hx y hy hxy
  by_contra hne
  let F := periodicToothPrimitive n p
  let q (t : ℝ) : ℂ := x+(t:ℂ)*(y-x)
  let g (t : ℝ) : ℝ := (F (q t)/(y-x)).re
  have hv : y-x≠0 := sub_ne_zero.mpr (Ne.symm hne)
  have hq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : q t∈upperHalfPlane := by
    change 0<(q t).im
    simp [q,Complex.add_im,Complex.mul_im,Complex.sub_im]
    have h : 0≤1-t := by linarith [ht.2]
    have hx' : 0<x.im := hx
    have hy' : 0<y.im := hy
    have ht' : 0≤t := ht.1
    have H := mul_nonneg h hx'.le
    rcases lt_or_eq_of_le ht' with h0|h0
    · nlinarith [mul_pos h0 hy']
    · subst t; simpa using hx'
  have hlin (t : ℝ) : HasDerivAt q (y-x) t := by
    have H := (hasDerivAt_const t x).add ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul_const (y-x))
    change HasDerivAt q (0 + (1:ℂ)*(y-x)) t at H
    simpa only [zero_add,one_mul] using H
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (deriv F (q t)).re t := by
    have hF : HasDerivAt F (deriv F (q t)) (q t) := by
      exact (periodicToothPrimitive_derivative hn p (hq t ht)).differentiableAt.hasDerivAt
    have H := ((hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hlin t)).div_const (y-x)
    have H' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t H
    have H'' := H'
    simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,
      mul_div_cancel_left₀ _ hv] at H''
    exact H''
  have hmono : StrictMonoOn g (Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact periodicToothPrimitive_deriv_re_pos hn p (hq t (interior_subset ht))
  have hlt := hmono (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_lt_one
  simp [g,q,F,hxy] at hlt
end R552
