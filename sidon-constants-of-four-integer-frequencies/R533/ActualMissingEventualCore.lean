module
public import R533.ActualMissingTwoBranches

@[expose] public section
namespace R533.Actual
open Real Set Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem first_phase_optimal_branch {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)
    (w:Fin m→ℝ)(hw:probabilityWeights w)(T:ℝ)(hT:|T|≤π):
    ∃x:Fin m→ℝ,phaseCongruent (relationDot k x) (π+T)∧
      cos ((π-|T|)/relationLength k)≤cosineWeight w x:=by
  let l:ℝ:=relationLength k
  have hL:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  let e:ℝ:=if 0≤T then -1 else 1
  let U:=e*(π/l)+T/l
  let x:Fin m→ℝ:=fun i=>angleSign (k i)*U
  have habs:|U|=(π-|T|)/l:=by
    by_cases h:0≤T
    · have hT':T≤π:=(abs_le.mp hT).2
      have he:e= -1:=if_pos h
      unfold U
      rw[he,abs_of_nonneg h,show -1*(π/l)+T/l=-(π-T)/l by ring,
        abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)]
      ring
    · have he:e=1:=if_neg h
      have hT':-π≤T:=(abs_le.mp hT).1
      unfold U
      rw[he,abs_of_nonpos (le_of_not_ge h),show 1*(π/l)+T/l=(π+T)/l by ring,
        abs_of_nonneg (div_nonneg (by linarith) hL.le)]
      ring
  have hU:|U|≤π:=by
    rw[habs]
    calc
      _≤π/l:=div_le_div_of_nonneg_right (by linarith[abs_nonneg T]) hL.le
      _≤π:=div_le_self Real.pi_pos.le (by unfold l;exact_mod_cast (show 1≤relationLength k by omega))
  refine ⟨x,?_,?_⟩
  · have hK:relationDot k x=e*π+T:=by
      unfold relationDot x
      simp_rw[←mul_assoc,angleSign_mul,←Finset.sum_mul,←Nat.cast_sum]
      change l*U=e*π+T
      unfold U
      field_simp <;> ring
    rw[hK]
    by_cases h:0≤T
    · refine ⟨-1,?_⟩
      rw[show e= -1 from if_pos h]
      push_cast;ring
    · refine ⟨0,?_⟩
      rw[show e=1 from if_neg h]
      push_cast;ring
  · have hc(i:Fin m):cos ((π-|T|)/l)≤cos (x i):=by
      have hx:|x i|≤|U|:=by
        unfold x
        rw[abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (angleSign_abs_le _)
      rw[←habs,←Real.cos_abs (x i)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hU hx
    unfold cosineWeight
    have H:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_left (hc i) (hw.1 i)
    rw[←Finset.sum_mul,hw.2,one_mul] at H
    exact H

/-- Numerical coercion of the two literal branch tests, plus the true two-row
quadratic correction. Given positive A_*−c, sufficiently large D forces all
feasible maxima to be at least c. -/
theorem missing_eventual_core {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(j:Fin m)
    (hj:k j=0)(hsupp:∀i,i≠j→k i≠0){g:ℤ}(hg:0<g)(hb:b j=g)
    (hD:0<transverseDistance k b)(γ:ℝ)(hγ:0<γ)
    (hA:cos (π/relationLength k)+γ≤missingAStar (g:ℝ) (relationDot b (branchCenter k 1)))
    (hLarge:π^2/(2*transverseDistance k b^2)≤((1-cos (π/relationLength k))/π)^2*γ)
    (w:Fin m→ℝ)(hw:probabilityWeights w)(t s M:ℝ)
    (hMax:∀x:Fin m→ℝ,phaseCongruent (relationDot k x) t→phaseCongruent (relationDot b x) s→cosineWeight w x≤M):
    cos (π/relationLength k)≤M:=by
  let l:ℝ:=relationLength k
  let c:=cos (π/l)
  let a:ℝ:=(1-c)/π
  let α:=relationDot b (branchCenter k 1)
  let T:=wrappedAngle (t-π)
  let s':=s-(T/l)*relationDot b (fun i=>angleSign (k i))
  let W:=w j
  have hL:1≤l:=by unfold l;exact_mod_cast (show 1≤relationLength k by omega)
  have hc:0<c:=(branch_theta_pos k hl).2.2
  have hc1:c≤1:=Real.cos_le_one _
  have ha:0<a:=first_phase_gain_pos k hl
  have hW:0≤W:=hw.1 j
  have hW1:W≤1:=by
    unfold W
    rw[←hw.2]
    exact Finset.single_le_sum (f:=w) (fun i _=>hw.1 i) (mem_univ j)
  have hT:|T|≤π:=abs_le.mpr (wrappedAngle_mem _)
  have hcong:phaseCongruent (π+T) t:=by
    refine ⟨-toIocDiv Real.two_pi_pos (-π) (t-π),?_⟩
    unfold T
    rw[wrappedAngle_eq]
    push_cast;ring
  have hU:∀x:Fin m→ℝ,phaseCongruent (relationDot k x) (π+T)→phaseCongruent (relationDot b x) s→cosineWeight w x≤M:=
    fun x hx hy=>hMax x (phaseCongruent_trans hx hcong) hy
  by_contra! hBad
  change M<c at hBad
  obtain ⟨x,y,hx,hX,hy,hy',hLoss⟩:=two_row_phase_loss k b hl hD w hw (π+T) s
  obtain ⟨z,hz,hZ⟩:=first_phase_optimal_branch k hl w hw T hT
  have hGain:c+a*|T|≤cos ((π-|T|)/l):=first_phase_linear_gain k hl T hT
  have hh:=hX z hz
  have hY:=hU y hy hy'
  have hsmall:a*|T|≤a^2*γ:=by
    change π^2/(2*transverseDistance k b^2)≤a^2*γ at hLarge
    linarith
  have hTsmall:|T|≤a*γ:=by
    apply (mul_le_mul_iff_of_pos_left ha).1
    calc
      _≤a^2*γ:=hsmall
      _=_:=by ring
  obtain ⟨xp,hp,hp',hpEq⟩:=missing_two_branch_values k b hl j hj hsupp hg hb w hw T s 1 (Or.inl rfl)
  obtain ⟨xm,hm,hm',hmEq⟩:=missing_two_branch_values k b hl j hj hsupp hg hb w hw T s (-1) (Or.inr rfl)
  have hpU:=hU xp hp hp'
  have hmU:=hU xm hm hm'
  rw[hpEq] at hpU
  rw[hmEq] at hmU
  change (1-W)*cos (1*(π/l)+T/l)+W*cos (circularDistance (s'-1*α)/(g:ℝ))≤M at hpU
  change (1-W)*cos (-1*(π/l)+T/l)+W*cos (circularDistance (s'-(-1)*α)/(g:ℝ))≤M at hmU
  simp only[one_mul,neg_one_mul,sub_neg_eq_add] at hpU hmU
  have hAvg:(1-W)*c*cos (T/l)+W*missingAverage (g:ℝ) α s'≤M:=by
    unfold missingAverage
    change (1-W)*cos (π/l)*cos (T/l)+W*((cos (circularDistance (s'-α)/(g:ℝ))+cos (circularDistance (s'+α)/(g:ℝ)))/2)≤M
    rw[Real.cos_add] at hpU
    rw[Real.cos_add,Real.cos_neg,Real.sin_neg] at hmU
    linarith
  have hA' : c+γ≤missingAverage (g:ℝ) α s':=hA.trans (missingAverage_lower _ _ _)
  have hcos:1-(T/l)^2/2≤cos (T/l):=Real.one_sub_sq_div_two_le_cos
  have hsq:(T/l)^2≤T^2:=by
    rw[div_pow]
    exact div_le_self (sq_nonneg _) (by nlinarith)
  have hcos2:1-T^2/2≤cos (T/l):=by linarith
  have hAW:W*(c+γ)≤W*missingAverage (g:ℝ) α s':=mul_le_mul_of_nonneg_left hA' hW
  have hcc:0≤(1-W)*c:=mul_nonneg (sub_nonneg.mpr hW1) hc.le
  have hcc1:(1-W)*c≤1:=by nlinarith[mul_le_mul_of_nonneg_right (show 1-W≤1 by linarith) hc.le]
  have hBnd:c-T^2/2+W*γ≤M:=by
    have HH:=mul_le_mul_of_nonneg_left hcos2 hcc
    have HHH:=mul_le_mul_of_nonneg_right hcc1 (show 0≤T^2/2 by positivity)
    nlinarith
  have hWsmall:2*W≤a*|T|:=by
    have H:W*γ≤T^2/2:=by linarith
    have HT: T^2≤a*γ*|T|:=by
      rw[←sq_abs]
      nlinarith[mul_le_mul_of_nonneg_right hTsmall (abs_nonneg T)]
    apply (mul_le_mul_iff_of_pos_right hγ).1
    nlinarith
  have hbranch:(1-W)*cos ((π-|T|)/l)-W≤M:=by
    by_cases hT0:0≤T
    · rw[abs_of_nonneg hT0]
      have heq:-π/l+T/l= -((π-T)/l):=by ring
      rw[show -(π/l)+T/l= -((π-T)/l) by ring,Real.cos_neg] at hmU
      have H:=mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (circularDistance (s'+α)/(g:ℝ))) hW
      linarith
    · rw[abs_of_nonpos (le_of_not_ge hT0)]
      rw[show π/l+T/l=(π- -T)/l by ring] at hpU
      have H:=mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (circularDistance (s'-α)/(g:ℝ))) hW
      linarith
  have hBc:cos ((π-|T|)/l)≤1:=Real.cos_le_one _
  have H:cos ((π-|T|)/l)-2*W≤M:=by
    have HH:=mul_le_mul_of_nonneg_right hBc hW
    nlinarith
  linarith

end
end R533.Actual
