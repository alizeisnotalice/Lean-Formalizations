module
public import R533.ActualFullSupportSidonLeading

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem circularDistance_antipodal (x:ℝ):circularDistance (x-π)=π-circularDistance x:=by
  rw[circularDistance_arccos,circularDistance_arccos,Real.cos_sub,Real.cos_pi,Real.sin_pi]
  simp[Real.arccos_neg]

/-- Every near-minimizer of the actual two-branch quadratic has the four
limiting contacts: the residual errors, phase shift and Cauchy penalty
are quantitatively forced small. -/
theorem full_rigidity_numeric (α β s E T η:ℝ)(hη:0≤η)(hE:β^2≤E)
    (h1:-T+E-circularDistance (s-(α-β))^2≤halfCircularDistance α^2-π^2+η)
    (h2:T+E-circularDistance (s+(α-β))^2≤halfCircularDistance α^2-π^2+η):
    let a:=halfCircularDistance α
    let a':=halfCircularDistance (α-β)
    a'≤2*η/π∧E-β^2≤η∧a^2-2*η≤β^2∧E≤a^2+η∧
      π-circularDistance (s-(α-β))≤6*η/π∧π-circularDistance (s+(α-β))≤6*η/π∧
      |T|≤3*η∧
      ∃j:ℤ, |α-β-(j:ℝ)*π|=a'∧circularDistance (s-((j:ℝ)+1)*π)≤8*η/π:=by
  let a:=halfCircularDistance α
  let a':=halfCircularDistance (α-β)
  let d1:=circularDistance (s-(α-β))
  let d2:=circularDistance (s+(α-β))
  have ha:=fullHalfDistance_bounds α
  have ha':=fullHalfDistance_bounds (α-β)
  have hd1:=circularDistance_bounds (s-(α-β))
  have hd2:=circularDistance_bounds (s+(α-β))
  change 0≤a∧a≤π/2 at ha
  change 0≤a'∧a'≤π/2 at ha'
  change 0≤d1∧d1≤π at hd1
  change 0≤d2∧d2≤π at hd2
  change -T+E-d1^2≤a^2-π^2+η at h1
  change T+E-d2^2≤a^2-π^2+η at h2
  have hM:=fullDistanceMean_bound (α-β) s
  change (d1^2+d2^2)/2≤π^2-2*π*a'+2*a'^2 at hM
  have hP:=fullDistance_beta_penalty α β
  change a^2+(π/2)*a'≤2*π*a'-2*a'^2+β^2 at hP
  have hA:a'≤2*η/π:=by
    apply (le_div_iff₀ Real.pi_pos).2
    linarith
  have hE':E-β^2≤η:=by nlinarith[mul_nonneg (show 0≤π/2 by positivity) ha'.1]
  have hβlow:a^2-π*a'≤β^2:=by
    have hh:=fullHalfDistance_tri α β
    change a≤a'+|β| at hh
    by_cases H:a≤|β|
    · nlinarith [pow_le_pow_left₀ ha.1 H 2,sq_abs β,mul_nonneg Real.pi_pos.le ha'.1]
    · have hba:|β|≤a:=le_of_not_ge H
      have H':0≤a-|β|:=sub_nonneg.mpr hba
      have hsum:a+|β|≤π:=by linarith[ha.2]
      have H2: (a-|β|)*(a+|β|)≤a'*π:=mul_le_mul (by linarith) hsum (add_nonneg ha.1 (abs_nonneg _)) ha'.1
      nlinarith[sq_abs β]
  have hβ':a^2-2*η≤β^2:=by
    have HH:=mul_le_mul_of_nonneg_left hA Real.pi_pos.le
    rw[mul_div_cancel₀ _ Real.pi_ne_zero] at HH
    linarith
  have hd1sq:d1^2≤π^2:=pow_le_pow_left₀ hd1.1 hd1.2 2
  have hd2sq:d2^2≤π^2:=pow_le_pow_left₀ hd2.1 hd2.2 2
  have hEU:E≤a^2+η:=by linarith
  have hD1:π^2-d1^2≤6*η:=by linarith
  have hD2:π^2-d2^2≤6*η:=by linarith
  have hd1':π-d1≤6*η/π:=by
    apply (le_div_iff₀ Real.pi_pos).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1.2) hd1.1]
  have hd2':π-d2≤6*η/π:=by
    apply (le_div_iff₀ Real.pi_pos).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hd2.2) hd2.1]
  have hT:|T|≤3*η:=abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨j,hj⟩:∃j:ℤ,|α-β-(j:ℝ)*π|=a':=(halfCircularDistance_isLeast (α-β)).1
  refine ⟨hA,hE',hβ',hEU,hd1',hd2',hT,j,hj,?_⟩
  have hLip:=circularDistance_lipschitz (s-((j:ℝ)+1)*π) (s-(α-β)-π)
  rw[circularDistance_antipodal] at hLip
  have he:s-((j:ℝ)+1)*π-(s-(α-β)-π)=α-β-(j:ℝ)*π:=by ring
  rw[he,hj] at hLip
  change |circularDistance (s-((j:ℝ)+1)*π)-(π-d1)|≤a' at hLip
  calc
    _≤π-d1+a':=by linarith[(abs_le.mp hLip).2]
    _≤6*η/π+2*η/π:=add_le_add hd1' hA
    _=_:=by ring

end
end R533.Actual
