module
public import R552.ActualComparisonReflectRoots
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def actualComparisonFullStrip : Set ℂ := {z | 0<z.re ∧ z.re<2*Real.pi}

theorem actualComparisonFullStrip_open : IsOpen actualComparisonFullStrip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

theorem actualComparisonRootSet_real {n : ℕ} (p : StrictExponent) {z : ℂ} (hz : z∈actualComparisonRootSet n p) :
    z.im=0 := by rcases hz with ⟨i,rfl⟩; simp

theorem actualComparisonRootSet_internal {n : ℕ} (p : StrictExponent) {z : ℂ}
    (hz : z∈actualComparisonRootSet n p) (hs : z∈actualComparisonFullStrip) :
    (extremalPolynomial n p).eval (periodicExp (z.re:ℂ))=0 := by
  rcases hz with ⟨i,rfl⟩
  have H := actual_toothNode_root p i
  have H' : toothNode n p i∈Ioo (0:ℝ) (2*Real.pi) := by simpa [actualComparisonFullStrip] using hs
  have HR := H.resolve_left (periodicExp_real_ne_one H'.1 H'.2)
  exact (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp HR

theorem actualComparisonFullL_differentiable {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ))
    {z : ℂ} (hz : z∈actualComparisonFullStrip) : DifferentiableAt ℂ (actualComparisonFullL n p) z := by
  by_cases hR : z∈actualComparisonRootSet n p
  · let t := z.re
    have hreal : (t:ℂ)=z := Complex.ext rfl (by simpa using (actualComparisonRootSet_real p hR).symm)
    have ht : t∈Ioo (0:ℝ) (2*Real.pi) := hz
    have hroot := actualComparisonRootSet_internal p hR hz
    obtain ⟨r,hr,C,hC⟩ := actualComparisonReflectedL_locally_bounded_root hn p hp ht hroot
    let E := actualComparisonRootSet n p \ {z}
    have hE : IsClosed E := ((actualComparisonRootSet_finite n p).diff : E.Finite).isClosed
    have hzE : z∈Eᶜ := by simp [E]
    let S := Metric.ball z r∩actualComparisonFullStrip∩Eᶜ
    have hSo : IsOpen S := (Metric.isOpen_ball.inter actualComparisonFullStrip_open).inter hE.isOpen_compl
    have hzS : z∈S := ⟨⟨Metric.mem_ball_self hr,hz⟩,hzE⟩
    have hSn : S∈𝓝 z := hSo.mem_nhds hzS
    have hdiff : DifferentiableOn ℂ (actualComparisonReflectedL n p) (S \ {z}) := by
      intro w hw
      have hwr : w∉actualComparisonRootSet n p := by
        intro h
        exact hw.1.2 ⟨h,hw.2⟩
      exact (actualComparisonReflectedL_diff_off_roots hn p hp hw.1.1.2.1 hw.1.1.2.2 hwr).differentiableWithinAt
    have hbdd : BddAbove (norm ∘ actualComparisonReflectedL n p '' (S \ {z})) := by
      refine ⟨C,?_⟩
      rintro a ⟨w,hw,rfl⟩
      have hh := hw.1.1.1
      rw [←hreal] at hh
      exact hC w hh
    have hd := (Complex.differentiableOn_update_limUnder_of_bddAbove hSn hdiff hbdd).differentiableAt hSn
    apply hd.congr_of_eventuallyEq
    filter_upwards [hSn] with w hw
    by_cases H : w=z
    · subst w
      simp [Function.update,actualComparisonFullL,hR]
    · have hwr : w∉actualComparisonRootSet n p := fun h=>hw.2 ⟨h,H⟩
      simp [Function.update,hwr,H,actualComparisonFullL]
  · have hRclosed := (actualComparisonRootSet_finite n p).isClosed
    apply (actualComparisonReflectedL_diff_off_roots hn p hp hz.1 hz.2 hR).congr_of_eventuallyEq
    filter_upwards [hRclosed.isOpen_compl.mem_nhds hR] with w hw
    exact (if_neg (show w∉actualComparisonRootSet n p from hw))

theorem actualComparisonFullL_analytic {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ)) :
    AnalyticOnNhd ℂ (actualComparisonFullL n p) actualComparisonFullStrip := by
  apply DifferentiableOn.analyticOnNhd _ actualComparisonFullStrip_open
  intro z hz
  exact (actualComparisonFullL_differentiable hn p hp hz).differentiableWithinAt

theorem actualComparisonFullL_conj {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ)) {z : ℂ}
    (hz : z∈actualComparisonFullStrip) :
    actualComparisonFullL n p (conj z)=conj (actualComparisonFullL n p z) := by
  have hZ : conj z∈actualComparisonFullStrip := by simpa [actualComparisonFullStrip,Complex.conj_re] using hz
  let F := actualComparisonFullL n p
  by_cases hr : z∈actualComparisonRootSet n p
  · have hi := actualComparisonRootSet_real p hr
    have hc : conj z=z := Complex.ext (by simp) (by simp [hi])
    rw [hc]
    have htop : Tendsto F (𝓝[upperHalfPlane] (z:ℂ)) (𝓝 (F z)) :=
      (actualComparisonFullL_differentiable hn p hp hz).continuousAt.continuousWithinAt
    have hbot : Tendsto (fun w=>conj (F (conj w))) (𝓝[upperHalfPlane] z) (𝓝 (conj (F z))) := by
      have hF : ContinuousAt F (conj z) := (actualComparisonFullL_differentiable hn p hp hZ).continuousAt
      have hh : ContinuousAt (fun w=>conj (F (conj w))) z :=
        Complex.continuous_conj.continuousAt.comp (hF.comp Complex.continuous_conj.continuousAt)
      have H := hh.continuousWithinAt (s:=upperHalfPlane)
      change Tendsto (fun w=>conj (F (conj w))) (𝓝[upperHalfPlane] z) (𝓝 (conj (F (conj z)))) at H
      simpa only [hc] using H
    have hEq : F=ᶠ[𝓝[upperHalfPlane] z] (fun w=>conj (F (conj w))) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      change 0<w.im at hw
      have hwr : w∉actualComparisonRootSet n p := fun h=>by have H := actualComparisonRootSet_real p h; rw [H] at hw; exact lt_irrefl _ hw
      have hcr : conj w∉actualComparisonRootSet n p := fun h=>by
        have H := actualComparisonRootSet_real p h
        rw [Complex.conj_im,neg_eq_zero] at H
        rw [H] at hw; exact lt_irrefl _ hw
      unfold F actualComparisonFullL
      rw [if_neg hwr,if_neg hcr,actualComparisonReflectedL_conj,Complex.conj_conj]
    haveI : NeBot (𝓝[upperHalfPlane] z) := by
      rw [←mem_closure_iff_nhdsWithin_neBot]
      have he : (z.re:ℂ)=z := Complex.ext rfl (by simpa using hi.symm)
      rw [←he]
      exact actual_real_mem_closure_upper _
    exact tendsto_nhds_unique htop (hbot.congr' hEq.symm)
  · have hcr : conj z∉actualComparisonRootSet n p := by
      intro H
      have hi := actualComparisonRootSet_real p H
      rw [Complex.conj_im,neg_eq_zero] at hi
      have hc : conj z=z := Complex.ext (by simp) (by simp [hi])
      exact hr (hc ▸ H)
    unfold actualComparisonFullL
    rw [if_neg hr,if_neg hcr,actualComparisonReflectedL_conj]

end R552
