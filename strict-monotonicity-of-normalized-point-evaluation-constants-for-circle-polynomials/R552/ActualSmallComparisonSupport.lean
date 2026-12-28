module
public import R552.ActualSmallComparisonPotential
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem analyticAt_conj_comp_conj {F : ℂ→ℂ} {z : ℂ} (hf : AnalyticAt ℂ F (conj z)) :
    AnalyticAt ℂ (conj ∘ F ∘ conj) z := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hD : DifferentiableOn ℂ (conj ∘ F ∘ conj) (Metric.ball z r) := by
    intro w hw
    have hc : conj w∈Metric.ball (conj z) r := by
      rw [Metric.mem_ball,dist_eq_norm,←map_sub,Complex.norm_conj]
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
    have H := (hball hc).differentiableAt.hasDerivAt.conj_conj
    rw [Complex.conj_conj] at H
    exact H.differentiableAt.differentiableWithinAt
  exact hD.analyticOnNhd Metric.isOpen_ball z (Metric.mem_ball_self hr)

theorem realAnalyticUpperSupport_conj {f : ℂ→ℝ} {z : ℂ}
    (hEq : ∀ w, f (conj w)=f w) (h : RealAnalyticUpperSupport f (conj z)) :
    RealAnalyticUpperSupport f z := by
  obtain ⟨F,hF,hEqF,hS⟩ := h
  refine ⟨conj ∘ F ∘ conj,analyticAt_conj_comp_conj hF,?_ ,?_⟩
  · change (conj (F (conj z))).re=f z
    rw [Complex.conj_re,hEqF,hEq]
  · filter_upwards [Complex.continuous_conj.continuousAt.tendsto.eventually hS] with w hw
    change f w≤(conj (F (conj w))).re
    rw [Complex.conj_re,←hEq w]
    exact hw

theorem smallComparisonPotential_right_local {n : ℕ} (hn : 0<n) (p : StrictExponent)
    (hp : (p:ℝ)≤2) {z : ℂ} (hz : z∈comparisonHalfStrip)
    (hR : uniformOffset (p:ℝ)<smallComparisonReflectX n p z) :
    ContinuousAt (smallComparisonPotential n p) z ∧ RealAnalyticUpperSupport (smallComparisonPotential n p) z := by
  have hr := smallComparisonReflectX_right hn p hz hR
  let F (w : ℂ) := (uniformOffset (p:ℝ):ℂ)+((Real.pi*(p:ℝ):ℝ):ℂ)*actualComparisonFullL n p w-(toothSlope n p:ℝ)*w
  have hA : AnalyticAt ℂ F z := (analyticAt_const.add (analyticAt_const.mul (smallComparisonFullL_analytic hn p hp z hr))).sub
    (analyticAt_const.mul analyticAt_id)
  have hEv : ∀ᶠ w in 𝓝 z,(F w).re=smallComparisonPotential n p w := by
    filter_upwards [(smallComparisonRight_open hn p).mem_nhds hr,comparisonHalfStrip_open.mem_nhds hz] with w hw hs
    have H := (smallComparisonRight_half_equiv hn p hs).mp hw
    rw [smallComparisonPotential_right_eq p H]
    simp [F,Complex.add_re,Complex.sub_re,Complex.mul_re]
  have hEq := hEv.self_of_nhds
  refine ⟨?_,⟨F,hA,hEq,hEv.mono fun _ h=>h.ge⟩⟩
  exact (Complex.continuous_re.continuousAt.comp hA.continuousAt).congr_of_eventuallyEq (hEv.mono (fun _ h=>h.symm))

theorem smallComparisonPotential_upper_local {n : ℕ} (hn : 0<n) (p : StrictExponent)
    (hp : (p:ℝ)≤2) {z : ℂ} (hz : z∈comparisonHalfStrip) (hy : z∈upperHalfPlane) :
    ContinuousAt (smallComparisonPotential n p) z ∧ RealAnalyticUpperSupport (smallComparisonPotential n p) z := by
  let W := actualToothMap n p
  let F (w : ℂ) := W w-(toothSlope n p:ℝ)*w
  have hW := (actualToothMap_derivative hn p hy).continuousAt
  have hA : AnalyticAt ℂ F z :=
    (actualToothMap_analytic hn p z hy).sub (analyticAt_const.mul analyticAt_id)
  have hX : ContinuousAt (fun w:ℂ=>(W w).re) z := Complex.continuous_re.continuousAt.comp hW
  rcases lt_trichotomy (W z).re (uniformOffset (p:ℝ)) with hl|he|hr
  · have hEv : ∀ᶠ w in 𝓝 z,(F w).re=smallComparisonPotential n p w := by
      filter_upwards [hX.tendsto.eventually (Iio_mem_nhds hl),actual_upperHalfPlane_open.mem_nhds hy] with w hw hw'
      change (W w).re<uniformOffset (p:ℝ) at hw
      unfold smallComparisonPotential
      rw [smallComparisonReflectX_upper p hw',if_pos hw.le]
      simp [F,W,Complex.sub_re,Complex.mul_re]
    exact ⟨(Complex.continuous_re.continuousAt.comp hA.continuousAt).congr_of_eventuallyEq (hEv.mono fun _ h=>h.symm),
      ⟨F,hA,hEv.self_of_nhds,hEv.mono fun _ h=>h.ge⟩⟩
  · have hOff := smallComparison_offset_half_lt (n:=n) p
    have hdom := smallComparison_local_domain hn p hp hy (by linarith : uniformOffset (p:ℝ)≤(W z).re)
      (by change (W z).re≤_; linarith)
    have hs := smallComparison_uniform_inverse_seam p hdom he
    have hL : (actualComparisonL n p z).re=0 := by
      unfold actualComparisonL
      rw [Complex.div_ofReal_re,hs,zero_div]
    let G (w : ℂ) := uniformOffset (p:ℝ)+Real.pi*(p:ℝ)*(actualComparisonL n p w).re-toothSlope n p*w.re
    have hGc : ContinuousAt G z := ((continuousAt_const.add (continuousAt_const.mul
      (Complex.continuous_re.continuousAt.comp (actualComparisonL_derivative hn p hy hdom).continuousAt))).sub
      (continuousAt_const.mul Complex.continuous_re.continuousAt))
    have hFc : ContinuousAt (fun w=>(F w).re) z := Complex.continuous_re.continuousAt.comp hA.continuousAt
    have hEq : (F z).re=smallComparisonPotential n p z := by
      unfold smallComparisonPotential
      rw [smallComparisonReflectX_upper p hy,if_pos he.le]
      simp [F,W,Complex.sub_re,Complex.mul_re]
    have hGz : G z=(F z).re := by
      unfold G
      rw [hL,mul_zero,add_zero]
      simp only [F,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      rw [he]
    have hEqEv : ∀ᶠ w in 𝓝 z, smallComparisonPotential n p w=(F w).re ∨ smallComparisonPotential n p w=G w := by
      filter_upwards [actual_upperHalfPlane_open.mem_nhds hy] with w hw
      unfold smallComparisonPotential
      rw [smallComparisonReflectX_upper p hw,actualComparisonReflectedL_upper_eq p hw]
      split
      · left; simp [F,W,Complex.sub_re,Complex.mul_re]
      · right; rfl
    have hCont : ContinuousAt (smallComparisonPotential n p) z := by
      rw [ContinuousAt,←hEq,←hGz]
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hFc.tendsto ε hε),
        (Metric.tendsto_nhds.mp hGc.tendsto ε hε),hEqEv] with w hf hg hh
      rcases hh with H|H
      · rw [H,hGz]; exact hf
      · rw [H]; exact hg
    have hS : ∀ᶠ w in 𝓝 z,smallComparisonPotential n p w≤(F w).re := by
      have hE := hW.tendsto.eventually (smallComparisonPhysicalR_local_nonpos p hdom he)
      filter_upwards [hE,actual_upperHalfPlane_open.mem_nhds hy] with w hw hyw
      unfold smallComparisonPotential
      rw [smallComparisonReflectX_upper p hyw]
      split
      · simp [F,W,Complex.sub_re,Complex.mul_re]
      · rename_i H
        have H' := hw (le_of_lt (lt_of_not_ge H))
        unfold smallComparisonPhysicalR at H'
        rw [actualComparisonReflectedL_upper_eq p hyw]
        unfold actualComparisonL
        rw [Complex.div_ofReal_re]
        simp only [F,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        have heq : Real.pi*(p:ℝ)*((uniformToothInverse (p:ℝ) p.2 (W w)).re/(2*Real.pi))=
            (p:ℝ)/2*(uniformToothInverse (p:ℝ) p.2 (W w)).re := by field_simp [Real.pi_ne_zero]
        rw [heq]
        linarith
    exact ⟨hCont,⟨F,hA,hEq,hS⟩⟩
  · exact smallComparisonPotential_right_local hn p hp hz (by rw [smallComparisonReflectX_upper p hy]; exact hr)

theorem smallComparisonPotential_local {n : ℕ} (hn : 0<n) (p : StrictExponent)
    (hp : (p:ℝ)≤2) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    ContinuousAt (smallComparisonPotential n p) z ∧ RealAnalyticUpperSupport (smallComparisonPotential n p) z := by
  rcases lt_trichotomy 0 z.im with hy|hy|hy
  · exact smallComparisonPotential_upper_local hn p hp hz hy
  · apply smallComparisonPotential_right_local hn p hp hz
    simp [smallComparisonReflectX,←hy,smallComparison_offset_half_lt (n:=n) p]
  · have hc : conj z∈upperHalfPlane := by simpa [upperHalfPlane,Complex.conj_im] using hy
    have h := smallComparisonPotential_upper_local hn p hp (comparisonHalfStrip_conj_mem hz) hc
    refine ⟨?_,realAnalyticUpperSupport_conj (smallComparisonPotential_conj n p) h.2⟩
    have H := h.1.comp Complex.continuous_conj.continuousAt
    exact H.congr_of_eventuallyEq (Eventually.of_forall fun w=>(smallComparisonPotential_conj n p w).symm)

end R552
