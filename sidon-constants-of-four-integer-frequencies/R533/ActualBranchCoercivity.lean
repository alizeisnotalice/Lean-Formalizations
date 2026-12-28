module
public import R533.ActualBranchDeviation

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section

theorem branch_theta_pos {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k):
    0<π/(relationLength k:ℝ)∧π/(relationLength k:ℝ)<π/2∧
    0<cos (π/relationLength k):=by
  have hL:(2:ℝ)<relationLength k:=by exact_mod_cast (show 2<relationLength k by omega)
  have hθ:0<π/(relationLength k:ℝ):=div_pos Real.pi_pos (by linarith)
  have hθ':π/(relationLength k:ℝ)<π/2:=div_lt_div_of_pos_left Real.pi_pos (by norm_num) hL
  exact ⟨hθ,hθ',Real.cos_pos_of_mem_Ioo ⟨by linarith[Real.pi_pos],hθ'⟩⟩

theorem branch_local_quadratic {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(e:ℝ)
    (he:e=1∨e= -1)(x:Fin m→ℝ)(hx:phaseCongruent (relationDot k x) π)
    (hSmall:√(branchSq k e x)≤min (cos (π/relationLength k)/2) (π/relationLength k)):
    cosineWeight (relationWeight k) x≤cos (π/relationLength k)-
      (cos (π/relationLength k)/(4*relationLength k))*branchSq k e x:=by
  let c:=cos (π/relationLength k)
  let l:ℝ:=relationLength k
  have hc:0<c:=(branch_theta_pos k hl).2.2
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have hw:=relationWeight_probability k (by omega)
  let d:=branchDeviation k e x
  have hD:relationDot k d=0:=relationDot_branchDeviation_zero k hl e he x hx (hSmall.trans (min_le_right _ _))
  have hlin:=branch_linear_cancellation k hl e he x
  change (∑i,relationWeight k i*sin (branchCenter k e i)*d i)=_ at hlin
  rw[hD,mul_zero] at hlin
  have hpt(i:Fin m):relationWeight k i*cos (x i)≤relationWeight k i*c-
      relationWeight k i*sin (branchCenter k e i)*d i-(c/(4*l))*(d i)^2:=by
    by_cases hi:k i=0
    · simp[relationWeight,hi,d,branchDeviation]
    · have hs:|d i|≤c/2:=(branchDeviation_abs_bound k e x i).trans
        (hSmall.trans (min_le_left _ _))
      have hcos:cos (branchCenter k e i)=c:=(branchCenter_cos_sin k e he i hi).1
      have H:=cos_local_strong_curvature (branchCenter k e i) (d i) c hc hcos hs
      have hEq:branchCenter k e i+d i=x i:=by simp[d,branchDeviation,hi]
      rw[hEq] at H
      have hwe:1/l≤relationWeight k i:=by
        unfold relationWeight l
        apply div_le_div_of_nonneg_right _ hlp.le
        exact_mod_cast (show 1≤(k i).natAbs by omega)
      have H':relationWeight k i*(c*(d i)^2/4)≥(c/(4*l))*(d i)^2:=by
        have HH:=mul_le_mul_of_nonneg_right hwe (show 0≤c*(d i)^2/4 by positivity)
        have heq:1/l*(c*(d i)^2/4)=c/(4*l)*(d i)^2:=by ring
        rw[heq] at HH
        exact HH
      nlinarith[mul_le_mul_of_nonneg_left H (hw.1 i)]
  have hS:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>hpt i
  simp only[Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,hw.2,one_mul] at hS
  rw[hlin,sub_zero] at hS
  exact hS

theorem phaseCongruent_cube_unique {u v:ℝ}(hu:|u|≤π)(hv:|v|<π)(h:phaseCongruent u v):u=v:=by
  obtain ⟨q,hq⟩:=h
  have hD:|u-v|<2*π:=by
    have H:=abs_sub u v
    linarith
  have hEq:u-v=(q:ℝ)*(2*π):=by linarith
  rw[hEq,abs_mul,abs_of_pos Real.two_pi_pos] at hD
  have hq0:q=0:=by
    by_contra! hBad
    have hh:1≤|q|:=Int.one_le_abs hBad
    have hh':(1:ℝ)≤|(q:ℝ)|:=by exact_mod_cast hh
    nlinarith[mul_le_mul_of_nonneg_right hh' Real.two_pi_pos.le]
  rw[hq0,Int.cast_zero,zero_mul,add_zero] at hq
  exact hq

theorem branchSq_zero_at_max {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)
    (x:Fin m→ℝ)(hx:x∈phaseCube m)(hr:phaseCongruent (relationDot k x) π)
    (he:cosineWeight (relationWeight k) x=cos (π/relationLength k)):
    branchSq k 1 x=0∨branchSq k (-1) x=0:=by
  have H:=(relation_repeated_upper k hl x hr).2 he
  have hθ:=branch_theta_pos k hl
  have hXi(i:Fin m):|x i|≤π:=abs_le.mpr (hx i (mem_univ i))
  have hCenter(e:ℝ)(he:e=1∨e= -1)(i:Fin m):|branchCenter k e i|<π:=by
    unfold branchCenter
    rw[abs_mul,abs_mul,abs_of_pos hθ.1]
    rcases he with rfl|rfl <;> simp only[abs_one,abs_neg,one_mul]
    all_goals
      calc
        _≤π/relationLength k:=mul_le_of_le_one_left hθ.1.le (angleSign_abs_le _)
        _<π:=by linarith[Real.pi_pos,hθ.2.1]
  have hZ(e:ℝ)(he:e=1∨e= -1)(h:∀i,k i≠0→phaseCongruent (x i) (branchCenter k e i)):
      branchSq k e x=0:=by
    unfold branchSq
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi:k i=0
    · simp[branchDeviation,hi]
    · have hx0:=phaseCongruent_cube_unique (hXi i) (hCenter e he i) (h i hi)
      simp[branchDeviation,hi,hx0]
  rcases H with H|H
  · left;exact hZ 1 (Or.inl rfl) (by simpa only[branchCenter,one_mul] using H)
  · right;exact hZ (-1) (Or.inr rfl) (by simpa only[branchCenter,neg_one_mul] using H)

end
end R533.Actual
