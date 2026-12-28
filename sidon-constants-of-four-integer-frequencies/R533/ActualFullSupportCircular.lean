module
public import R533.ActualFullSupportWeightedGeometry

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def fullDistanceMean (α s:ℝ):ℝ:=((circularDistance (s-α))^2+(circularDistance (s+α))^2)/2

theorem fullDistanceMean_neg_alpha (α s:ℝ):fullDistanceMean (-α) s=fullDistanceMean α s:=by
  unfold fullDistanceMean
  rw[sub_neg_eq_add,show s+ -α=s-α by ring,add_comm]

theorem fullDistanceMean_neg_s (α s:ℝ):fullDistanceMean α (-s)=fullDistanceMean α s:=by
  unfold fullDistanceMean
  rw[show -s-α=-(s+α) by ring,show -s+α=-(s-α) by ring,circularDistance_neg,circularDistance_neg,add_comm]

theorem fullDistanceMean_shift (α s:ℝ)(q:ℤ):
    fullDistanceMean (α+(q:ℝ)*π) s=fullDistanceMean α (s-(q:ℝ)*π):=by
  unfold fullDistanceMean
  rw[show s-(α+(q:ℝ)*π)=s-(q:ℝ)*π-α by ring,
    circularDistance_congruent (show phaseCongruent (s+(α+(q:ℝ)*π)) (s-(q:ℝ)*π+α) from ⟨q,by ring⟩)]

theorem fullDistanceMean_canonical (α s:ℝ):fullDistanceMean α s=fullDistanceMean α (circularDistance s):=by
  obtain ⟨z,hz⟩:phaseCongruent s (wrappedAngle s):=⟨toIocDiv Real.two_pi_pos (-π) s,by rw[wrappedAngle_eq];ring⟩
  have he:fullDistanceMean α s=fullDistanceMean α (wrappedAngle s):=by
    unfold fullDistanceMean
    rw[circularDistance_congruent (show phaseCongruent (s-α) (wrappedAngle s-α) from ⟨z,by linarith⟩),
      circularDistance_congruent (show phaseCongruent (s+α) (wrappedAngle s+α) from ⟨z,by linarith⟩)]
  rw[he]
  unfold circularDistance
  by_cases h:0≤wrappedAngle s
  · rw[abs_of_nonneg h]
  · rw[abs_of_nonpos (le_of_not_ge h),fullDistanceMean_neg_s]

theorem fullDistanceMean_reduced {α s:ℝ}(ha:0≤α)(haπ:α≤π/2)(hs:0≤s)(hsπ:s≤π):
    fullDistanceMean α s≤π^2-2*π*α+2*α^2:=by
  have h1:|s-α|≤π:=abs_le.mpr ⟨by linarith[Real.pi_pos],by linarith⟩
  by_cases h:s≤π-α
  · have h2:|s+α|≤π:=abs_le.mpr ⟨by linarith[Real.pi_pos],by linarith⟩
    unfold fullDistanceMean
    rw[circularDistance_eq_abs h1,circularDistance_eq_abs h2,sq_abs,sq_abs]
    have H:=pow_le_pow_left₀ hs h 2
    nlinarith
  · have hh:π-α≤s:=le_of_not_ge h
    unfold fullDistanceMean
    rw[circularDistance_eq_abs h1,sq_abs,circularDistance_second_half (by linarith) (by linarith[Real.pi_pos])]
    have H:=pow_le_pow_left₀ (sub_nonneg.mpr hsπ) (show π-s≤α by linarith) 2
    nlinarith

theorem fullHalfDistance_bounds (α:ℝ):0≤halfCircularDistance α∧halfCircularDistance α≤π/2:=by
  unfold halfCircularDistance
  obtain ⟨h1,h2⟩:=circularDistance_bounds (2*α)
  constructor <;> linarith

theorem fullDistanceMean_bound (α s:ℝ):
    fullDistanceMean α s≤π^2-2*π*halfCircularDistance α+2*(halfCircularDistance α)^2:=by
  obtain ⟨j,hj⟩:∃j:ℤ,|α-(j:ℝ)*π|=halfCircularDistance α:=(halfCircularDistance_isLeast α).1
  let β:=α-(j:ℝ)*π
  have hβ:α=β+(j:ℝ)*π:=by unfold β;ring
  have hB:|β|=halfCircularDistance α:=hj
  conv_lhs=>rw[hβ,fullDistanceMean_shift]
  have hNeg:fullDistanceMean β (s-(j:ℝ)*π)=fullDistanceMean |β| (s-(j:ℝ)*π):=by
    by_cases h:0≤β
    · rw[abs_of_nonneg h]
    · rw[abs_of_nonpos (le_of_not_ge h),fullDistanceMean_neg_alpha]
  rw[hNeg,hB,fullDistanceMean_canonical]
  exact fullDistanceMean_reduced (fullHalfDistance_bounds α).1 (fullHalfDistance_bounds α).2
    (circularDistance_bounds _).1 (circularDistance_bounds _).2

theorem fullHalfDistance_tri (α β:ℝ):halfCircularDistance α≤halfCircularDistance (α-β)+|β|:=by
  obtain ⟨j,hj⟩:∃j:ℤ,|α-β-(j:ℝ)*π|=halfCircularDistance (α-β):=(halfCircularDistance_isLeast (α-β)).1
  calc
    _≤|α-(j:ℝ)*π|:=(halfCircularDistance_isLeast α).2 ⟨j,rfl⟩
    _=|(α-β-(j:ℝ)*π)+β|:=by ring_nf
    _≤|α-β-(j:ℝ)*π|+|β|:=abs_add_le _ _
    _=_:=by rw[hj]

/-- Quantitative strict equality forcing for the scalar two-branch
minimization; the strict defect is at least π a'/2. -/
theorem fullDistance_beta_penalty (α β:ℝ):
    halfCircularDistance α^2+(π/2)*halfCircularDistance (α-β)≤
      2*π*halfCircularDistance (α-β)-2*(halfCircularDistance (α-β))^2+β^2:=by
  let a:=halfCircularDistance α
  let a':=halfCircularDistance (α-β)
  have ha:0≤a∧a≤π/2:=fullHalfDistance_bounds α
  have ha':0≤a'∧a'≤π/2:=fullHalfDistance_bounds (α-β)
  have hT:a≤a'+|β|:=fullHalfDistance_tri α β
  change a^2+(π/2)*a'≤2*π*a'-2*a'^2+β^2
  by_cases h:a≤a'
  · have hsq:=pow_le_pow_left₀ ha.1 h 2
    nlinarith[mul_nonneg ha'.1 (sub_nonneg.mpr ha'.2),sq_nonneg β]
  · have hh:0≤a-a':=sub_nonneg.mpr (le_of_not_ge h)
    have hsq:=pow_le_pow_left₀ hh (show a-a'≤|β| by linarith) 2
    rw[sq_abs] at hsq
    nlinarith[mul_nonneg ha'.1 (sub_nonneg.mpr ha.2),mul_nonneg ha'.1 (sub_nonneg.mpr ha'.2)]

theorem fullDistance_antipodal_exact (α:ℝ):
    ∃j:ℤ,∃β:ℝ,α=β+(j:ℝ)*π∧|β|=halfCircularDistance α∧
      circularDistance (((j:ℝ)+1)*π-(α-β))=π∧
      circularDistance (((j:ℝ)+1)*π+(α-β))=π:=by
  obtain ⟨j,hj⟩:∃j:ℤ,|α-(j:ℝ)*π|=halfCircularDistance α:=(halfCircularDistance_isLeast α).1
  let β:=α-(j:ℝ)*π
  have hα:α=β+(j:ℝ)*π:=by unfold β;ring
  refine ⟨j,β,hα,hj,?_,?_⟩
  · rw[show ((j:ℝ)+1)*π-(α-β)=π by linarith[hα]]
    exact circularDistance_eq_abs (by rw[abs_of_pos Real.pi_pos]) |>.trans (abs_of_pos Real.pi_pos)
  · rw[circularDistance_congruent (show phaseCongruent (((j:ℝ)+1)*π+(α-β)) π from ⟨j,by linarith[hα]⟩),
      circularDistance_eq_abs (by rw[abs_of_pos Real.pi_pos]),abs_of_pos Real.pi_pos]

end
end R533.Actual
