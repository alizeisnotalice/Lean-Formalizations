module
public import R552.ActualSmallForwardReflectRoots
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem smallForwardFullF_differentiable {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hz : z∈smallForwardStrip n) : DifferentiableAt ℂ (smallForwardFullF n hn p) z := by
  by_cases hR : z∈smallForwardRootSet n
  · let t := z.re
    have hreal : (t:ℂ)=z := Complex.ext rfl (by simpa using (smallForwardRootSet_real hR).symm)
    obtain ⟨r,hr,C,hC⟩ := smallForwardReflectedF_locally_bounded_root hn p hp hz hR
    let E := smallForwardRootSet n \ {z}
    have hE : IsClosed E := ((smallForwardRootSet_finite n).diff : E.Finite).isClosed
    have hzE : z∈Eᶜ := by simp [E]
    let S := Metric.ball z r∩smallForwardStrip n∩Eᶜ
    have hSo : IsOpen S := (Metric.isOpen_ball.inter (smallForwardStrip_open n)).inter hE.isOpen_compl
    have hzS : z∈S := ⟨⟨Metric.mem_ball_self hr,hz⟩,hzE⟩
    have hSn : S∈𝓝 z := hSo.mem_nhds hzS
    have hdiff : DifferentiableOn ℂ (smallForwardReflectedF n hn p) (S \ {z}) := by
      intro w hw
      have hwr : w∉smallForwardRootSet n := by
        intro h
        exact hw.1.2 ⟨h,hw.2⟩
      exact (smallForwardReflectedF_diff_off_roots hn p hp hw.1.1.2 hwr).differentiableWithinAt
    have hbdd : BddAbove (norm ∘ smallForwardReflectedF n hn p '' (S \ {z})) := by
      refine ⟨C,?_⟩
      rintro a ⟨w,hw,rfl⟩
      have hh := hw.1.1.1
      exact hC w hh
    have hd := (Complex.differentiableOn_update_limUnder_of_bddAbove hSn hdiff hbdd).differentiableAt hSn
    apply hd.congr_of_eventuallyEq
    filter_upwards [hSn] with w hw
    by_cases H : w=z
    · subst w
      simp [Function.update,smallForwardFullF,hR]
    · have hwr : w∉smallForwardRootSet n := fun h=>hw.2 ⟨h,H⟩
      simp [Function.update,hwr,H,smallForwardFullF]
  · have hRclosed := (smallForwardRootSet_finite n).isClosed
    apply (smallForwardReflectedF_diff_off_roots hn p hp hz hR).congr_of_eventuallyEq
    filter_upwards [hRclosed.isOpen_compl.mem_nhds hR] with w hw
    exact (if_neg (show w∉smallForwardRootSet n from hw))

theorem smallForwardFullF_analytic {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2) :
    AnalyticOnNhd ℂ (smallForwardFullF n hn p) (smallForwardStrip n) := by
  apply DifferentiableOn.analyticOnNhd _ (smallForwardStrip_open n)
  intro z hz
  exact (smallForwardFullF_differentiable hn p hp hz).differentiableWithinAt

theorem smallForwardFullF_conj {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2) {z : ℂ}
    (hz : z∈smallForwardStrip n) :
    smallForwardFullF n hn p (conj z)=conj (smallForwardFullF n hn p z) := by
  have hZ : conj z∈smallForwardStrip n := by simpa [smallForwardStrip,Complex.conj_re] using hz
  let F := smallForwardFullF n hn p
  by_cases hr : z∈smallForwardRootSet n
  · have hi := smallForwardRootSet_real hr
    have hc : conj z=z := Complex.ext (by simp) (by simp [hi])
    rw [hc]
    have htop : Tendsto F (𝓝[upperHalfPlane] (z:ℂ)) (𝓝 (F z)) :=
      (smallForwardFullF_differentiable hn p hp hz).continuousAt.continuousWithinAt
    have hbot : Tendsto (fun w=>conj (F (conj w))) (𝓝[upperHalfPlane] z) (𝓝 (conj (F z))) := by
      have hF : ContinuousAt F (conj z) := (smallForwardFullF_differentiable hn p hp hZ).continuousAt
      have hh : ContinuousAt (fun w=>conj (F (conj w))) z :=
        Complex.continuous_conj.continuousAt.comp (hF.comp Complex.continuous_conj.continuousAt)
      have H := hh.continuousWithinAt (s:=upperHalfPlane)
      change Tendsto (fun w=>conj (F (conj w))) (𝓝[upperHalfPlane] z) (𝓝 (conj (F (conj z)))) at H
      simpa only [hc] using H
    have hEq : F=ᶠ[𝓝[upperHalfPlane] z] (fun w=>conj (F (conj w))) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      change 0<w.im at hw
      have hwr : w∉smallForwardRootSet n := fun h=>by have H := smallForwardRootSet_real h; rw [H] at hw; exact lt_irrefl _ hw
      have hcr : conj w∉smallForwardRootSet n := fun h=>by
        have H := smallForwardRootSet_real h
        rw [Complex.conj_im,neg_eq_zero] at H
        rw [H] at hw; exact lt_irrefl _ hw
      unfold F smallForwardFullF
      rw [if_neg hwr,if_neg hcr,smallForwardReflectedF_conj,Complex.conj_conj]
    haveI : NeBot (𝓝[upperHalfPlane] z) := by
      rw [←mem_closure_iff_nhdsWithin_neBot]
      have he : (z.re:ℂ)=z := Complex.ext rfl (by simpa using hi.symm)
      rw [←he]
      exact actual_real_mem_closure_upper _
    exact tendsto_nhds_unique htop (hbot.congr' hEq.symm)
  · have hcr : conj z∉smallForwardRootSet n := by
      intro H
      have hi := smallForwardRootSet_real H
      rw [Complex.conj_im,neg_eq_zero] at hi
      have hc : conj z=z := Complex.ext (by simp) (by simp [hi])
      exact hr (hc ▸ H)
    unfold smallForwardFullF
    rw [if_neg hr,if_neg hcr,smallForwardReflectedF_conj]

end R552
