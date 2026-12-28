module
public import R533.ActualFullSupportActivePoint

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem fullBranch_residual_quadratic {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hM:0<fullM k b)(Δ z:Fin m→ℝ)(hΔ:∑i,Δ i=0)(hz:relationDot k z=0)(T e:ℝ)(he:e=1∨e= -1):
    fullBranchQuadratic k Δ T e z≤
      cos (π/(relationLength k:ℝ))-e*sin (π/(relationLength k:ℝ))*T/(relationLength k:ℝ)+
      cos (π/(relationLength k:ℝ))/2*(tan (π/(relationLength k:ℝ)))^2*fullDeltaEnergy k Δ-
      cos (π/(relationLength k:ℝ))/(2*fullM k b)*(relationDot b z+e*fullBeta k b Δ)^2:=by
  let y:=fun i=>z i-fullZStar k Δ e i
  have hy:relationDot k y=0:=by
    unfold relationDot y
    simp_rw[mul_sub,Finset.sum_sub_distrib]
    change relationDot k z-relationDot k (fullZStar k Δ e)=_
    rw[hz,fullZStar_tangent k hl hk Δ hΔ e,sub_self]
  have hB:relationDot b y=relationDot b z+e*fullBeta k b Δ:=by
    unfold relationDot y
    simp_rw[mul_sub,Finset.sum_sub_distrib]
    change relationDot b z-relationDot b (fullZStar k Δ e)=relationDot b z+e*fullBeta k b Δ
    rw[fullZStar_transverse k b hl hk Δ hΔ e];ring
  have H:=fullM_weighted_cauchy k b hl hk y
  rw[fullB0_eval k b y hy,hB] at H
  let c:=cos (π/(relationLength k:ℝ))
  have hc:0<c:=(branch_theta_pos k hl).2.2
  have H':(relationDot b z+e*fullBeta k b Δ)^2/fullM k b≤∑i,relationWeight k i*(y i)^2:=
    (div_le_iff₀ hM).2 (by linarith only [H])
  have H'':=mul_le_mul_of_nonneg_left H' (show 0≤c/2 by positivity)
  rw[fullBranch_complete_square k hl hk Δ z T e he]
  change _≤_
  have hEq:c/2*((relationDot b z+e*fullBeta k b Δ)^2/fullM k b)=
    c/(2*fullM k b)*(relationDot b z+e*fullBeta k b Δ)^2:=by ring
  rw[hEq] at H''
  exact sub_le_sub_left H'' _

/-- A true congruence near an odd turn, with a quadratic upper bound, leaves
precisely the two adjacent turns. -/
theorem full_residual_sign {q d η:ℝ}(hd:|d|≤π/4)(hη:η≤π^2)
    (hQ:q^2≤π^2+η)(hCong:phaseCongruent q (π+d)):
    ∃δ:ℝ,(δ=1∨δ= -1)∧q=δ*π+d:=by
  obtain ⟨j,hj⟩:=hCong
  by_cases h0:j=0
  · exact ⟨1,Or.inl rfl,by rw[hj,h0];simp⟩
  by_cases h1:j= -1
  · exact ⟨-1,Or.inr rfl,by rw[hj,h1];push_cast;ring⟩
  have hBounds:=abs_le.mp hd
  have hAbs:2*π≤|q|:=by
    by_cases h:j≥1
    · have hJ:1≤(j:ℝ):=by exact_mod_cast h
      have HH:2*π≤q:=by rw[hj];nlinarith [mul_nonneg (sub_nonneg.mpr hJ) Real.pi_pos.le]
      exact HH.trans (le_abs_self _)
    · have h':j≤ -2:=by omega
      have hJ:(j:ℝ)≤ -2:=by exact_mod_cast h'
      have HH:2*π≤ -q:=by rw[hj];nlinarith [mul_nonneg (sub_nonneg.mpr hJ) Real.pi_pos.le]
      exact HH.trans (neg_le_abs _)
  have H:=pow_le_pow_left₀ (show 0≤2*π by positivity) hAbs 2
  rw[sq_abs] at H
  nlinarith [Real.pi_pos]

theorem full_residual_congruent (α β s q v:ℝ)(j:ℤ)(e:ℝ)(he:e=1∨e= -1)
    (hv:phaseCongruent s (((j:ℝ)+1)*π+v))(hq:phaseCongruent q (s-e*(α-β))):
    phaseCongruent q (π+(v-e*(α-β-(j:ℝ)*π))):=by
  obtain ⟨h,hh⟩:=hv
  obtain ⟨i,hi⟩:=hq
  rcases he with rfl|rfl
  · exact ⟨h+i,by rw[hi,hh];push_cast;ring⟩
  · exact ⟨j+h+i,by rw[hi,hh];push_cast;ring⟩

end
end R533.Actual
