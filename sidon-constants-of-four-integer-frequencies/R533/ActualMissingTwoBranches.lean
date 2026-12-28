module
public import R533.ActualMissingOptimalRoot
public import R533.ActualMissingUniformGap
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section
namespace R533.Actual
open Real Set Finset
open scoped BigOperators
noncomputable section

theorem missing_two_branch_values {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(j:Fin m)
    (hj:k j=0)(hsupp:∀i,i≠j→k i≠0){g:ℤ}(hg:0<g)(hb:b j=g)
    (w:Fin m→ℝ)(hw:probabilityWeights w)(T s:ℝ)(e:ℝ)(he:e=1∨e= -1):
    ∃x:Fin m→ℝ,phaseCongruent (relationDot k x) (π+T)∧phaseCongruent (relationDot b x) s∧
      cosineWeight w x=(1-w j)*cos (e*(π/relationLength k)+T/relationLength k)+
        w j*cos (circularDistance (s-(T/relationLength k)*relationDot b (fun i=>angleSign (k i))-
          e*relationDot b (branchCenter k 1))/(g:ℝ)):=by
  let l:ℝ:=relationLength k
  have hL:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  let x₀:Fin m→ℝ:=fun i=>angleSign (k i)*(e*(π/l)+T/l)
  have hx0:x₀ j=0:=by simp[x₀,hj,angleSign]
  obtain ⟨x,hX,hkx,hbx,hcos⟩:=missing_coordinate_root_exact k b j hj hg hb x₀ hx0 s
  refine ⟨x,?_,hbx,?_⟩
  · rw[hkx]
    have hK:relationDot k x₀=e*π+T:=by
      unfold relationDot x₀
      simp_rw[←mul_assoc,angleSign_mul,←Finset.sum_mul,←Nat.cast_sum]
      change l*(e*(π/l)+T/l)=e*π+T
      field_simp <;> ring
    rw[hK]
    rcases he with rfl|rfl
    · exact ⟨0,by push_cast;ring⟩
    · exact ⟨-1,by push_cast;ring⟩
  have hB:relationDot b x₀=e*relationDot b (branchCenter k 1)+(T/l)*relationDot b (fun i=>angleSign (k i)):=by
    unfold relationDot x₀ branchCenter
    rw[Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _=>by ring
  unfold cosineWeight
  rw[←Finset.sum_erase_add _ _ (Finset.mem_univ j),hcos,hB]
  have hS:∑i∈Finset.univ.erase j,w i*cos (x i)=(1-w j)*cos (e*(π/l)+T/l):=by
    calc
      _=∑i∈Finset.univ.erase j,w i*cos (e*(π/l)+T/l):=by
        apply Finset.sum_congr rfl
        intro i hi
        have hij: i≠j:=(Finset.mem_erase.mp hi).1
        rw[hX i hij]
        exact congrArg (w i*·) (angleSign_cos _ _ (hsupp i hij))
      _=_:=by
        rw[←Finset.sum_mul,show (∑i∈Finset.univ.erase j,w i)=1-w j by have H:=Finset.sum_erase_add (s:=Finset.univ) w (Finset.mem_univ j);rw[hw.2] at H;linarith]
  rw[hS]
  change (1-w j)*cos (e*(π/l)+T/l)+w j*cos (circularDistance (s-(e*relationDot b (branchCenter k 1)+T/l*relationDot b (fun i=>angleSign (k i))))/(g:ℝ))=_
  have hArg:s-(e*relationDot b (branchCenter k 1)+T/l*relationDot b (fun i=>angleSign (k i)))=
      s-T/l*relationDot b (fun i=>angleSign (k i))-e*relationDot b (branchCenter k 1):=by ring
  rw[hArg]

theorem first_phase_linear_gain {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(T:ℝ)(hT:|T|≤π):
    cos (π/relationLength k)+(1-cos (π/relationLength k))/π*|T|≤
      cos ((π-|T|)/relationLength k):=by
  let θ:=π/(relationLength k:ℝ)
  let r:=|T|/π
  have hθ:=branch_theta_pos k hl
  have hr:0≤r:=by unfold r;positivity
  have hr1:r≤1:=(div_le_one Real.pi_pos).2 hT
  have H:=(StrictConcaveOn.concaveOn strictConcaveOn_cos_Icc).2
    (show θ∈Icc (-(π/2)) (π/2) from ⟨by linarith[hθ.1,Real.pi_pos],hθ.2.1.le⟩)
    (show (0:ℝ)∈Icc (-(π/2)) (π/2) from ⟨by linarith[Real.pi_pos],by linarith[Real.pi_pos]⟩)
    (show 0≤1-r by linarith) hr (by ring : 1-r+r=1)
  simp only[smul_eq_mul,Real.cos_zero,mul_zero,add_zero,mul_one] at H
  have hEq:(1-r)*θ=(π-|T|)/relationLength k:=by
    unfold θ r
    field_simp <;> ring
  rw[hEq] at H
  change cos θ+(1-cos θ)/π*|T|≤_
  have he:cos θ+(1-cos θ)/π*|T|=(1-r)*cos θ+r:=by unfold r;ring
  rw[he]
  exact H

theorem first_phase_gain_pos {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k):
    0<(1-cos (π/relationLength k))/π:=by
  have hθ:=branch_theta_pos k hl
  have hcos:=Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0 by rfl)
    (by linarith[Real.pi_pos] : π/(relationLength k:ℝ)≤π) hθ.1
  rw[Real.cos_zero] at hcos
  exact div_pos (sub_pos.mpr hcos) Real.pi_pos

end
end R533.Actual
