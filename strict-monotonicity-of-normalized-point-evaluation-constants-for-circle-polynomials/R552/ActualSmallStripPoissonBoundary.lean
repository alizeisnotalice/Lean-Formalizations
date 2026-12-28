module
public import R552.ActualSmallStripPoissonMixture
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem smallStripPoissonMixture_left {A : ℝ→ℝ} (hA : Integrable A) {B : ℝ}
    (hB : 0≤B) (hn : ∀ t,0≤A t) (hAB : ∀ t,A t≤B) {y : ℝ} (hy : ContinuousAt A y) :
    Tendsto (fun z=>(smallStripPoissonMixture A z).re) (𝓝[comparisonHalfStrip] ((y:ℂ)*Complex.I)) (𝓝 (A y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,hnear⟩ := Metric.continuousAt_iff.mp hy (ε/3) (by positivity)
  let δ := r/2
  have hδ : 0<δ := by positivity
  let S := Ioc (y-δ) (y+δ)
  have hS : MeasurableSet S := measurableSet_Ioc
  have hClose (t : ℝ) (ht : t∈S) : |A t-A y|<ε/3 := by
    have H : dist t y<r := by
      rw [Real.dist_eq,abs_lt]
      have h1 := ht.1; have h2 := ht.2
      change y-δ<t at h1
      change t≤y+δ at h2
      unfold δ at h1 h2
      exact ⟨by linarith,by linarith⟩
    simpa [Real.dist_eq] using hnear H
  let m (z : ℂ) := ∫ t in S,(smallStripPoissonKernel t z).re
  have hm : Tendsto m (𝓝[comparisonHalfStrip] ((y:ℂ)*Complex.I)) (𝓝 1) := smallStripPoisson_local_mass hδ
  have hη : 0<ε/(6*(B+1)) := div_pos hε (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp hm _ hη,self_mem_nhdsWithin] with z hzM hz
  let P (t : ℝ) := (smallStripPoissonKernel t z).re
  have hP := (smallStripPoisson_row hz).1
  have hPi : ∫ t,P t≤1 := (smallStripPoisson_row hz).2
  have hPn (t : ℝ) : 0≤P t := smallStripPoisson_re_nonneg t hz
  have hI : Integrable (fun t=>A t*P t) := by
    have H := (smallStripPoissonMixture_integrable hA hz).re
    simpa [P,Complex.mul_re] using H
  have hl : (A y-ε/3)*m z≤∫ t,A t*P t := by
    have H : ∫ t in S,(A y-ε/3)*P t≤∫ t in S,A t*P t :=
      setIntegral_mono_on (hP.const_mul _).integrableOn hI.integrableOn hS
        (fun t ht=>mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp (hClose t ht)).1]) (hPn t))
    rw [integral_const_mul] at H
    rw [←integral_add_compl hS hI]
    exact H.trans (le_add_of_nonneg_right (integral_nonneg fun t=>mul_nonneg (hn t) (hPn t)))
  have hu : ∫ t,A t*P t≤(A y+ε/3)*m z+B*(1-m z) := by
    have H1 : ∫ t in S,A t*P t≤∫ t in S,(A y+ε/3)*P t :=
      setIntegral_mono_on hI.integrableOn (hP.const_mul _).integrableOn hS
        (fun t ht=>mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp (hClose t ht)).2]) (hPn t))
    have H2 : ∫ t in Sᶜ,A t*P t≤∫ t in Sᶜ,B*P t :=
      integral_mono hI.integrableOn (hP.const_mul B).integrableOn (fun t=>mul_le_mul_of_nonneg_right (hAB t) (hPn t))
    rw [integral_const_mul] at H1 H2
    rw [setIntegral_compl hS hP] at H2
    rw [←integral_add_compl hS hI]
    have H3 : B*((∫ t,P t)-m z)≤B*(1-m z) := mul_le_mul_of_nonneg_left (by linarith) hB
    linarith
  have hm0 : 0≤m z := integral_nonneg hPn
  have hm1 : m z≤1 := by
    have H := setIntegral_compl hS hP
    have H' : 0≤∫ t in Sᶜ,P t := integral_nonneg hPn
    change (∫ t in Sᶜ,P t)=(∫ t,P t)-m z at H
    linarith
  have hmE := abs_lt.mp (by simpa [Real.dist_eq] using hzM : |m z-1|<ε/(6*(B+1)))
  have hE : B*(1-m z)<ε/6 := by
    have H := (lt_div_iff₀ (by positivity : 0<6*(B+1))).mp (show 1-m z<ε/(6*(B+1)) by linarith [hmE.1])
    nlinarith [mul_nonneg (show 0≤1-m z by linarith) (show 0≤(6:ℝ) by norm_num)]
  rw [smallStripPoissonMixture_re hA hz,Real.dist_eq,abs_lt]
  change _ < (∫ t,A t*P t)-A y ∧ (∫ t,A t*P t)-A y<_
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (hAB y) (show 0≤1-m z by linarith),
      mul_le_mul_of_nonneg_left hm1 (show 0≤ε/3 by positivity)]
  · nlinarith [mul_nonneg (hn y) (show 0≤1-m z by linarith),
      mul_le_mul_of_nonneg_left hm1 (show 0≤ε/3 by positivity)]

theorem smallStripPoissonMixture_right {A : ℝ→ℝ} (hA : Integrable A) (hn : ∀ t,0≤A t)
    (y : ℝ) : Tendsto (fun z=>(smallStripPoissonMixture A z).re)
      (𝓝[comparisonHalfStrip] ((Real.pi:ℂ)+(y:ℂ)*Complex.I)) (𝓝 0) := by
  let v := (Real.pi:ℂ)+(y:ℂ)*Complex.I
  let B (z : ℂ) := Real.sin z.re/(2*Real.pi*(1-Real.cos z.re))*(∫ t,A t)
  have hv : v.re=Real.pi := by simp [v,Complex.add_re,Complex.mul_re]
  have hBc : ContinuousAt B v := (ContinuousAt.div (Real.continuous_sin.comp Complex.continuous_re).continuousAt
    (continuousAt_const.mul (continuousAt_const.sub (Real.continuous_cos.comp Complex.continuous_re).continuousAt))
    (by change 2*Real.pi*(1-Real.cos v.re)≠0; rw [hv,Real.cos_pi]; positivity)).mul continuousAt_const
  have hBv : B v=0 := by simp [B,hv,Real.sin_pi]
  have hT := hBc.tendsto.mono_left (nhdsWithin_le_nhds (s:=comparisonHalfStrip))
  rw [hBv] at hT
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [smallStripPoissonMixture_re hA hz]
    exact integral_nonneg fun t=>mul_nonneg (hn t) (smallStripPoisson_re_nonneg t hz)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [smallStripPoissonMixture_re hA hz]
    have hI : Integrable (fun t=>A t*(smallStripPoissonKernel t z).re) := by
      simpa [Complex.mul_re] using (smallStripPoissonMixture_integrable hA hz).re
    let C := Real.sin z.re/(2*Real.pi*(1-Real.cos z.re))
    have hC (t : ℝ) : (smallStripPoissonKernel t z).re≤C := by
      rw [smallStripPoisson_re t hz]
      have hcos : 0<1-Real.cos z.re := by have H := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0≤(0:ℝ) by norm_num) hz.2.le hz.1; exact sub_pos.mpr (by simpa using H)
      apply div_le_div_of_nonneg_left (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Real.one_le_cosh (z.im-t)]
    calc
      _≤∫ t,C*A t := integral_mono hI (hA.const_mul C) (fun t=>(mul_le_mul_of_nonneg_left (hC t) (hn t)).trans_eq (mul_comm _ _))
      _=_ := by rw [integral_const_mul]

end R552
