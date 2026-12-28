module
public import R552.ActualComparisonFullL
public import R552.ActualStripMixtureRepresentation
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def actualComparisonDisplacement (n : ℕ) (p : StrictExponent) (z : ℂ) : ℂ :=
  actualComparisonFullL n p z-(actualComparisonLambda n p:ℝ)*z-(actualComparisonC p:ℝ)

theorem actualComparisonFullL_re_range {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ))
    {z : ℂ} (hz : z∈actualComparisonFullStrip) :
    0≤(actualComparisonFullL n p z).re ∧ (actualComparisonFullL n p z).re≤(n+1:ℝ) := by
  rcases lt_trichotomy 0 z.im with h|h|h
  · rw [actualComparisonReflectedL_upper_eq p h]
    exact ⟨(actualComparisonL_range hn p hp h hz.1 hz.2).1.le,(actualComparisonL_range hn p hp h hz.1 hz.2).2.le⟩
  · let u (i : ℕ) := z+(((1:ℝ)/(i+1):ℝ):ℂ)*Complex.I
    have hu (i : ℕ) : u i∈upperHalfPlane := by
      change 0<(u i).im
      simp only [u,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_one,add_zero,←h,zero_add]
      positivity
    have hs (i : ℕ) : (u i).re=z.re := by simp [u,Complex.add_re,Complex.mul_re]
    have hN : Tendsto (fun i : ℕ=>(1:ℝ)/(i+1)) atTop (𝓝 0) := by
      have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using H
    have hU : Tendsto u atTop (𝓝 z) := by
      have H := Complex.continuous_ofReal.tendsto 0 |>.comp hN
      have H' := (H.mul_const Complex.I).const_add z
      simpa [u] using H'
    have hF := (actualComparisonFullL_differentiable hn p hp hz).continuousAt.tendsto.comp hU
    have H := Complex.continuous_re.continuousAt.tendsto.comp hF
    have hB (i : ℕ) : 0≤(actualComparisonFullL n p (u i)).re ∧ (actualComparisonFullL n p (u i)).re≤(n+1:ℝ) := by
      rw [actualComparisonReflectedL_upper_eq p (hu i)]
      have h' := actualComparisonL_range hn p hp (hu i) (by rw [hs]; exact hz.1) (by rw [hs]; exact hz.2)
      exact ⟨h'.1.le,h'.2.le⟩
    exact ⟨ge_of_tendsto H (Eventually.of_forall fun i=>(hB i).1),le_of_tendsto H (Eventually.of_forall fun i=>(hB i).2)⟩
  · have hc : conj z∈upperHalfPlane := by simpa [upperHalfPlane,Complex.conj_im] using h
    have H := actualComparisonL_range hn p hp hc (by simpa [Complex.conj_re] using hz.1) (by simpa [Complex.conj_re] using hz.2)
    rw [←show (actualComparisonFullL n p (conj z)).re=(actualComparisonFullL n p z).re from by rw [actualComparisonFullL_conj hn p hp hz,Complex.conj_re],
      actualComparisonReflectedL_upper_eq p hc]
    exact ⟨H.1.le,H.2.le⟩

theorem actualComparisonDisplacement_analytic {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ)) :
    AnalyticOnNhd ℂ (actualComparisonDisplacement n p) comparisonHalfStrip := by
  intro z hz
  have h : z∈actualComparisonFullStrip := ⟨hz.1,hz.2.trans (by linarith [Real.pi_pos])⟩
  exact (((actualComparisonFullL_analytic hn p hp z h).sub (analyticAt_const.mul analyticAt_id)).sub analyticAt_const)

theorem actualComparisonDisplacement_bounded {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ)) :
    ∀ z∈comparisonHalfStrip, |(actualComparisonDisplacement n p z).re|≤(n+1:ℝ) + 
      |actualComparisonLambda n p| * Real.pi+|actualComparisonC p|  := by
  intro z hz
  have h : z∈actualComparisonFullStrip := ⟨hz.1,hz.2.trans (by linarith [Real.pi_pos])⟩
  have hr := actualComparisonFullL_re_range hn p hp h
  unfold actualComparisonDisplacement
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  calc _≤ |(actualComparisonFullL n p z).re-actualComparisonLambda n p*z.re| +|actualComparisonC p|  := abs_sub _ _
    _≤ |(actualComparisonFullL n p z).re| +|actualComparisonLambda n p*z.re| +|actualComparisonC p|  := by linarith [abs_sub (actualComparisonFullL n p z).re (actualComparisonLambda n p*z.re)]
    _≤_ := by rw [abs_of_nonneg hr.1,abs_mul,abs_of_pos hz.1]; nlinarith [mul_le_mul_of_nonneg_left hz.2.le (abs_nonneg (actualComparisonLambda n p))]

theorem actualComparisonDisplacement_left_boundary {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) {y : ℝ} (hy : 0<y) :
    Tendsto (fun z=>(actualComparisonDisplacement n p z).re) (𝓝[comparisonHalfStrip] ((y:ℂ)*Complex.I))
      (𝓝 (actualSeamXi0 n p y-actualComparisonC p)) := by
  let z := (y:ℂ)*Complex.I
  have hz : z∈upperHalfPlane := by simp [z,upperHalfPlane,Complex.mul_im,hy]
  have hdom := actualComparisonL_domain hn p hp.le hz (by simp [z,Complex.mul_re]) (by simp [z,Complex.mul_re,Real.pi_pos.le])
  have H : ContinuousAt (fun w=>(actualComparisonL n p w-(actualComparisonLambda n p:ℝ)*w-(actualComparisonC p:ℝ)).re) z :=
    Complex.continuous_re.continuousAt.comp (((actualComparisonL_derivative hn p hz hdom).continuousAt.sub
      (continuous_const.mul continuous_id).continuousAt).sub continuousAt_const)
  have H' := H.continuousWithinAt (s:=comparisonHalfStrip)
  change Tendsto _ _ (𝓝 ((actualComparisonL n p z-(actualComparisonLambda n p:ℝ)*z-(actualComparisonC p:ℝ)).re)) at H'
  have he : (actualComparisonL n p z-(actualComparisonLambda n p:ℝ)*z-(actualComparisonC p:ℝ)).re=
      actualSeamXi0 n p y-actualComparisonC p := by
    unfold z actualSeamXi0 actualComparisonXi
    simp [hy,Complex.sub_re,Complex.mul_re,Complex.mul_im]
  rw [he] at H'
  apply H'.congr'
  have hU : ∀ᶠ w in 𝓝[comparisonHalfStrip] z,w∈upperHalfPlane :=
    mem_nhdsWithin_of_mem_nhds (actual_upperHalfPlane_open.mem_nhds hz)
  filter_upwards [hU] with w hw
  unfold actualComparisonDisplacement
  rw [actualComparisonReflectedL_upper_eq p hw]

theorem actualComparisonDisplacement_right_boundary {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) {y : ℝ} (hy : 0<y) :
    Tendsto (fun z=>(actualComparisonDisplacement n p z).re) (𝓝[comparisonHalfStrip] ((Real.pi:ℂ)+(y:ℂ)*Complex.I))
      (𝓝 0) := by
  let z := (Real.pi:ℂ)+(y:ℂ)*Complex.I
  have hz : z∈upperHalfPlane := by simp [z,upperHalfPlane,Complex.add_im,Complex.mul_im,hy]
  have hdom := actualComparisonL_domain hn p hp.le hz (by simp [z,Complex.add_re,Complex.mul_re,Real.pi_pos.le])
    (by simp [z,Complex.add_re,Complex.mul_re]; linarith [Real.pi_pos])
  have H : ContinuousAt (fun w=>(actualComparisonL n p w-(actualComparisonLambda n p:ℝ)*w-(actualComparisonC p:ℝ)).re) z :=
    Complex.continuous_re.continuousAt.comp (((actualComparisonL_derivative hn p hz hdom).continuousAt.sub
      (continuous_const.mul continuous_id).continuousAt).sub continuousAt_const)
  have H' := H.continuousWithinAt (s:=comparisonHalfStrip)
  change Tendsto _ _ (𝓝 ((actualComparisonL n p z-(actualComparisonLambda n p:ℝ)*z-(actualComparisonC p:ℝ)).re)) at H'
  have he : (actualComparisonL n p z-(actualComparisonLambda n p:ℝ)*z-(actualComparisonC p:ℝ)).re=0 := by
    simp only [z,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero,
      actualComparisonL_midline hn p hp.le hy]
    unfold actualComparisonLambda actualComparisonC toothSlope
    field_simp [Real.pi_ne_zero,show (p:ℝ)≠0 by linarith]
    ring
  rw [he] at H'
  apply H'.congr'
  have hU : ∀ᶠ w in 𝓝[comparisonHalfStrip] z,w∈upperHalfPlane :=
    mem_nhdsWithin_of_mem_nhds (actual_upperHalfPlane_open.mem_nhds hz)
  filter_upwards [hU] with w hw
  unfold actualComparisonDisplacement
  rw [actualComparisonReflectedL_upper_eq p hw]

end R552
