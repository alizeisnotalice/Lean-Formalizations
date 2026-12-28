module
public import R533.ActualGlobalBranchCoercivity
public import R533.ActualApproachBounds

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section

theorem branch_transverse_bound {m:ℕ}(k b:Fin m→ℤ)(hk:∃i,k i≠0)
    (e:ℝ)(x:Fin m→ℝ)(hD:relationDot k (branchDeviation k e x)=0):
    |relationDot b (branchDeviation k e x)|≤transverseDistance k b*√(branchSq k e x):=by
  obtain ⟨lam,hmin⟩:=rowDistance_minimum k b hk
  let d:=branchDeviation k e x
  have he:∑i,((b i:ℝ)-lam*(k i:ℝ))*d i=relationDot b d:=by
    simp only[sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum]
    change relationDot b d-lam*relationDot k d=relationDot b d
    rw[hD,mul_zero,sub_zero]
  calc
    _=|∑i,((b i:ℝ)-lam*(k i:ℝ))*d i|:=by rw[he]
    _≤∑i,|((b i:ℝ)-lam*(k i:ℝ))*d i|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i,|(b i:ℝ)-lam*(k i:ℝ)| *√(branchSq k e x):=by
      apply Finset.sum_le_sum
      intro i _
      rw[abs_mul]
      exact mul_le_mul_of_nonneg_left (branchDeviation_abs_bound k e x i) (abs_nonneg _)
    _=transverseDistance k b*√(branchSq k e x):=by
      rw[←Finset.sum_mul,←show rowDistance k b lam=transverseDistance k b from hmin.csInf_eq.symm]
      rfl

theorem antipodal_phase_separation (α:ℝ):
    ∃s:ℝ,∀e:ℝ,e=1∨e= -1→π/2≤circularDistance (s-e*α):=by
  let s:=if 0≤cos α then π else 0
  refine ⟨s,fun e he=>?_⟩
  have H:cos (s-e*α)≤0:=by
    rcases he with rfl|rfl <;> by_cases h:0≤cos α <;>
      simp[s,h,Real.cos_pi_sub,Real.cos_add,Real.cos_pi,Real.sin_pi,Real.cos_neg] <;> linarith
  by_contra! h
  have hh:0<cos (circularDistance (s-e*α)):=Real.cos_pos_of_mem_Ioo
    ⟨by linarith[(circularDistance_bounds (s-e*α)).1,Real.pi_pos],h⟩
  unfold circularDistance at hh
  rw[Real.cos_abs,cos_wrappedAngle] at hh
  linarith

theorem fullSupport_branch_separation {m:ℕ}{n k b:Fin m→ℤ}(hk:shortestAffineRelation n k)
    (hb:affineBasis n k b)(hl:4≤relationLength k)(hsupp:∀i,k i≠0)
    (e:ℝ)(he:e=1∨e= -1)(x:Fin m→ℝ)(s:ℝ)
    (h1:phaseCongruent (relationDot k x) π)(h2:phaseCongruent (relationDot b x) s)
    (hsep:π/2≤circularDistance (s-e*relationDot b (branchCenter k 1))):
    π/(2*transverseDistance k b)≤√(branchSq k e x):=by
  let l:ℝ:=relationLength k
  let D:=transverseDistance k b
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have hD:0<D:=transverseDistance_pos k b hk.2.1 (affineBasis_not_proportional hb)
  have hDhalf:l/2≤D:=shortest_relation_D_ge_half hk hb
  by_cases H:√(branchSq k e x)≤π/l
  · have h0:=relationDot_branchDeviation_zero k hl e he x h1 H
    have hB:=branch_transverse_bound k b hk.2.1 e x h0
    have heq:relationDot b (branchDeviation k e x)=relationDot b x-e*relationDot b (branchCenter k 1):=by
      unfold relationDot branchDeviation branchCenter
      rw[Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp[hsupp i];ring
    have hcong:phaseCongruent (relationDot b (branchDeviation k e x)) (s-e*relationDot b (branchCenter k 1)):=by
      obtain ⟨q,hq⟩:=h2
      refine ⟨q,?_⟩
      rw[heq,hq];ring
    have hdist:circularDistance (s-e*relationDot b (branchCenter k 1))≤
        |relationDot b (branchDeviation k e x)|:=by
      rw[←circularDistance_congruent hcong]
      exact (circularDistance_isLeast _).2 ⟨0,by simp⟩
    have HH:π/2≤D*√(branchSq k e x):=hsep.trans (hdist.trans hB)
    exact (div_le_iff₀ (by positivity : 0<2*D)).2 (by linarith)
  · have hcmp:π/(2*D)≤π/l:=div_le_div_of_nonneg_left Real.pi_pos.le hlp (by linarith)
    exact hcmp.trans (le_of_not_ge H)

theorem actual_full_support_deficit_order {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)
    (hsupp:∀i,k i≠0):
    ∃C:ℝ,0<C∧∀n b:Fin m→ℤ,shortestAffineRelation n k→affineBasis n k b→
      ∃s:ℝ,∀x∈phaseCube m,phaseCongruent (relationDot k x) π→phaseCongruent (relationDot b x) s→
      cosineWeight (relationWeight k) x≤cos (π/relationLength k)-C/transverseDistance k b^2:=by
  obtain ⟨C,hC,hCoerc⟩:=actual_two_branch_quadratic k hl
  refine ⟨C*π^2/4,by positivity,fun n b hk hb=>?_⟩
  obtain ⟨s,hs⟩:=antipodal_phase_separation (relationDot b (branchCenter k 1))
  refine ⟨s,fun x hx h1 h2=>?_⟩
  obtain ⟨e,he,hE⟩:=twoBranchSq_attained k x
  have H:=fullSupport_branch_separation hk hb hl hsupp e he x s h1 h2 (hs e he)
  rw[hE] at H
  have hD:0<transverseDistance k b:=transverseDistance_pos k b hk.2.1 (affineBasis_not_proportional hb)
  have hSq: (π/(2*transverseDistance k b))^2≤twoBranchSq k x:=by
    have hh:=pow_le_pow_left₀ (by positivity : 0≤π/(2*transverseDistance k b)) H 2
    rwa[Real.sq_sqrt (twoBranchSq_nonneg k x)] at hh
  have hQ:=hCoerc x hx h1
  have HH:=mul_le_mul_of_nonneg_left hSq hC.le
  have heq:C*(π/(2*transverseDistance k b))^2=C*π^2/4/transverseDistance k b^2:=by ring
  rw[heq] at HH
  linarith

end
end R533.Actual
