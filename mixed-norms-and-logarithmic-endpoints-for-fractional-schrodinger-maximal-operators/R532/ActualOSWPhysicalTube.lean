module
public import R532.ActualOSWTubeRowPrune

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- The true ordinary Euclidean tube around a line with nonzero
direction: there is a real point on the line within Euclidean r. -/
def oswPhysicalTube (p u:ℂ)(r:ℝ):Set ℂ:=
  {z|∃t:ℝ,‖z-(p+(t:ℂ)*u)‖  ≤  r}

theorem oswCoord_norm_bound (v:Bool)(z:ℂ):
    |(oswCoord v z).1|  ≤  ‖z‖  ∧  |(oswCoord v z).2|  ≤  ‖z‖:=by
  cases v
  · exact ⟨Complex.abs_re_le_norm _,Complex.abs_im_le_norm _⟩
  · exact ⟨Complex.abs_im_le_norm _,Complex.abs_re_le_norm _⟩

theorem oswCoord_line_residual (v:Bool)(p u z:ℂ)(t a:ℝ)
    (h:(oswCoord v u).2=a*(oswCoord v u).1):
    (oswCoord v z).2-a*(oswCoord v z).1-((oswCoord v p).2-a*(oswCoord v p).1)=
      (oswCoord v (z-(p+(t:ℂ)*u))).2-a*(oswCoord v (z-(p+(t:ℂ)*u))).1:=by
  cases v <;> simp only [oswCoord,Bool.false_eq_true,if_false,if_true,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,zero_add,add_zero] at *
  all_goals linear_combination t*h

theorem oswDirection_chart (u:ℂ)(hu:u≠0):
    ∃v:Bool,∃a:ℝ,|a|  ≤  1  ∧  (oswCoord v u).1≠0  ∧ 
      (oswCoord v u).2=a*(oswCoord v u).1:=by
  have hZero:¬(u.re=0 ∧ u.im=0):=by
    rintro ⟨h1,h2⟩
    apply hu
    exact Complex.ext (by simpa using h1) (by simpa using h2)
  by_cases h:|u.im|  ≤  |u.re|
  · have hRe:u.re≠0:=by
      intro hh
      rw [hh,abs_zero] at h
      exact hZero ⟨hh,abs_eq_zero.mp (le_antisymm h (abs_nonneg _))⟩
    refine ⟨false,u.im/u.re,?_,hRe,?_⟩
    · rw [abs_div]
      exact (div_le_iff₀ (abs_pos.mpr hRe)).2 (by simpa only [one_mul] using h)
    · change u.im=u.im/u.re*u.re
      rw [div_mul_cancel₀ _ hRe]
  · have hIm:u.im≠0:=by
      intro hh
      rw [hh,abs_zero] at h
      exact h (abs_nonneg _)
    refine ⟨true,u.re/u.im,?_,hIm,?_⟩
    · rw [abs_div]
      exact (div_le_iff₀ (abs_pos.mpr hIm)).2 (by simpa only [one_mul] using (lt_of_not_ge h).le)
    · change u.re=u.re/u.im*u.im
      rw [div_mul_cancel₀ _ hIm]

theorem oswPhysicalTube_chart_cover (p u:ℂ)(hu:u≠0){r:ℝ}(hr:0 ≤ r)(hr1:r ≤ 1)
    (x:ℂ)(hx:x∈oswPhysicalTube p u r)(hxB:x∈oswBox):
    ∃v:Bool,∃a b:ℝ,|a| ≤ 1  ∧  |b| ≤ 4  ∧ 
      oswPhysicalTube p u r ⊆ oswStrip v a b (2*r):=by
  obtain ⟨v,a,ha,hU,hRel⟩:=oswDirection_chart u hu
  let b:ℝ:=(oswCoord v p).2-a*(oswCoord v p).1
  have hCov:oswPhysicalTube p u r ⊆ oswStrip v a b (2*r):=by
    intro z hz
    obtain ⟨t,ht⟩:=hz
    change |(oswCoord v z).2-a*(oswCoord v z).1-b| ≤ 2*r
    rw [oswCoord_line_residual v p u z t a hRel]
    have hN:=oswCoord_norm_bound v (z-(p+(t:ℂ)*u))
    refine (oswAbsSub _ _).trans ?_
    rw [abs_mul]
    have hh:|a| * |(oswCoord v (z-(p+(t:ℂ)*u))).1| ≤  r:=
      (mul_le_mul ha (hN.1.trans ht) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    linarith only [hN.2.trans ht,hh]
  have hxC:=oswCoord_box hxB (v:=v)
  have hxS:|(oswCoord v x).2-a*(oswCoord v x).1-b| ≤ 2*r:=hCov hx
  have hA:|a*(oswCoord v x).1| ≤ 1:=by
    rw [abs_mul]
    exact (mul_le_mul ha hxC.1 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hB:|b| ≤ 4:=by
    rw [show b=((oswCoord v x).2-a*(oswCoord v x).1)-((oswCoord v x).2-a*(oswCoord v x).1-b) by ring]
    refine (oswAbsSub _ _).trans ?_
    have H:=oswAbsSub (oswCoord v x).2 (a*(oswCoord v x).1)
    linarith only [H,hxC.2,hA,hxS,hr1]
  exact ⟨v,a,b,ha,hB,hCov⟩

theorem oswStrip_physicalTube_cover (v:Bool)(a b r:ℝ):
    ∃p u:ℂ,u≠0  ∧  oswStrip v a b r ⊆ oswPhysicalTube p u r:=by
  cases v
  · let p:ℂ:=⟨0,b⟩
    let u:ℂ:=⟨1,a⟩
    refine ⟨p,u,?_,?_⟩
    · intro h
      have hh:=congrArg Complex.re h
      norm_num [u] at hh
    · intro z hz
      refine ⟨z.re,?_⟩
      have hh:|z.im-a*z.re-b| ≤ r:=hz
      have he:z-(p+(z.re:ℂ)*u)=(⟨0,z.im-a*z.re-b⟩:ℂ):=by
        apply Complex.ext <;> simp [p,u,Complex.mul_re,Complex.mul_im] <;> ring
      rw [he]
      simpa [Complex.norm_def,Complex.normSq_apply,←pow_two,Real.sqrt_sq_eq_abs] using hh
  · let p:ℂ:=⟨b,0⟩
    let u:ℂ:=⟨a,1⟩
    refine ⟨p,u,?_,?_⟩
    · intro h
      have hh:=congrArg Complex.im h
      norm_num [u] at hh
    · intro z hz
      refine ⟨z.im,?_⟩
      have hh:|z.re-a*z.im-b| ≤ r:=hz
      have he:z-(p+(z.im:ℂ)*u)=(⟨z.re-a*z.im-b,0⟩:ℂ):=by
        apply Complex.ext <;> simp [p,u,Complex.mul_re,Complex.mul_im] <;> ring
      rw [he]
      simpa [Complex.norm_def,Complex.normSq_apply,←pow_two,Real.sqrt_sq_eq_abs] using hh

end
end R532
