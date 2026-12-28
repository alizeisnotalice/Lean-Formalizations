module
public import R533.ActualFullSupportLocalization

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem fullLeading_bounds {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)
    (hD:0<transverseDistance k b)(hM:0<fullM k b)(hm:transverseDistance k b^2≤fullM k b):
    cos (π/(relationLength k:ℝ))-π^2/2*(transverseDistance k b)⁻¹^2≤fullLeading k b∧
      fullLeading k b≤cos (π/(relationLength k:ℝ)):=by
  let c:=cos (π/(relationLength k:ℝ))
  let M:=fullM k b
  let D:=transverseDistance k b
  have hc:0<c:=(branch_theta_pos k hl).2.2
  have hc1:c≤1:=Real.cos_le_one _
  have ha:=fullHalfDistance_bounds (fullAlpha k b)
  change 0≤fullA k b∧fullA k b≤π/2 at ha
  have hP:0≤π^2-fullA k b^2:=by nlinarith [pow_le_pow_left₀ ha.1 ha.2 2,Real.pi_pos]
  have hD2:D^2≤M:=hm
  have hEq:π^2/(2*D^2)=π^2/2*D⁻¹^2:=by field_simp <;> ring
  change c-π^2/2*D⁻¹^2≤c-c/(2*M)*(π^2-fullA k b^2)∧c-c/(2*M)*(π^2-fullA k b^2)≤c
  rw[←hEq]
  have HH:c/(2*M)*(π^2-fullA k b^2)≤π^2/(2*D^2):=by
    calc
      _≤1/(2*M)*π^2:=mul_le_mul (div_le_div_of_nonneg_right hc1 (by positivity)) (by nlinarith [sq_nonneg (fullA k b)]) hP (by positivity)
      _=π^2/(2*M):=by ring
      _≤_:=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  exact ⟨by linarith,by linarith[show 0≤c/(2*M)*(π^2-fullA k b^2) from mul_nonneg (by positivity) hP]⟩

/-- The explicit weights give the matching upper bound on the *true* maximum,
uniform over all two-row feasible real phase points. -/
theorem full_actual_branch_upper {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hNon:∃i,k i≠0):
    ∃C D0:ℝ,0<C∧1≤D0∧∀b:Fin m→ℤ,D0≤transverseDistance k b→
      ∃w:Fin m→ℝ,probabilityWeights w∧∃s:ℝ,∀x:Fin m→ℝ,
        phaseCongruent (relationDot k x) π→phaseCongruent (relationDot b x) s→
        cosineWeight w x≤fullLeading k b+C*(transverseDistance k b)⁻¹^3:=by
  let l:ℝ:=relationLength k
  let g:=tan (π/l)
  let B:=π/(2*g)
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have hg:0<g:=fullTan_pos k hl
  have hB:0<B:=by unfold B;positivity
  obtain ⟨C0,hC0,hLoc⟩:=full_localization_quantitative k hl hk B (π^2/2) hB.le (by positivity)
  let C:=fullTaylorConstant m l 0 B C0+1
  have hC:0<C:=by unfold C fullTaylorConstant;rw[zero_div,zero_mul,zero_pow (by decide:2≠0),zero_div];positivity
  let D0:=1+B*l+C0*l/π
  have hD0:1≤D0:=by unfold D0;linarith[show 0≤B*l by positivity,show 0≤C0*l/π by positivity]
  refine ⟨C,D0,hC,hD0,fun b hd=>?_⟩
  let D:=transverseDistance k b
  let ρ:=D⁻¹
  have hD1:1≤D:=hD0.trans hd
  have hD:0<D:=by linarith
  have hρ:0<ρ:=inv_pos.mpr hD
  have hρ1:ρ≤1:=inv_le_one_of_one_le₀ hD1
  have hDM: D^2≤fullM k b:=(fullM_D_bounds k b hl hk hNon).1
  have hM:0<fullM k b:=(sq_pos_of_pos hD).trans_le hDM
  obtain ⟨s,Δ,hSum,hΔ,hBranch⟩:=fullWitness_branches k b hl hk hM hD hDM
  let w:=fun i=>relationWeight k i+Δ i
  have hSmall:B*ρ≤l⁻¹:=by
    have H:B*l≤D:=by unfold D0 at hd;linarith [show 0≤C0*l/π by positivity]
    unfold ρ
    rw[←div_eq_mul_inv,←one_div,div_le_div_iff₀ hD hlp]
    nlinarith
  have hw:probabilityWeights w:=full_witness_positive_weights k hl hk Δ hSum B ρ hΔ hSmall
  refine ⟨w,hw,s,fun x hx hb=>?_⟩
  let y:=fun i=>wrappedAngle (x i)
  have hy:y∈phaseCube m:=fun i _=>wrappedAngle_mem _
  have hY:=phaseCongruent_trans (relationDot_wrapped k x) hx
  have hB':=phaseCongruent_trans (relationDot_wrapped b x) hb
  have hCos:cosineWeight w y=cosineWeight w x:=cosineWeight_wrapped w x
  rw[←hCos]
  by_cases H:cos (π/l)-π^2/2*ρ^2≤cosineWeight w y
  · have hDelt(i:Fin m):|w i-relationWeight k i|≤B*ρ:=by
      unfold w;rw[add_sub_cancel_left];exact hΔ i
    obtain ⟨e,he,heB⟩:=hLoc ρ hρ w hw hDelt y hy hY H
    let z:=branchDeviation k e y
    have hz(i:Fin m):|z i|≤C0*ρ:=(branchDeviation_abs_bound k e y i).trans heB
    have hS:C0*ρ≤π/l:=by
      have H':C0*l/π≤D:=by unfold D0 at hd;linarith [show 0≤B*l by positivity]
      unfold ρ
      rw[←div_eq_mul_inv,div_le_div_iff₀ hD hlp]
      have HH:=(div_le_iff₀ Real.pi_pos).1 H'
      nlinarith only [HH]
    have hzK:=relationDot_branchDeviation_zero k hl e he y hY (heB.trans hS)
    have hRep:fullBranchPoint k 0 e z=y:=by
      funext i
      simp[fullBranchPoint,z,branchDeviation,hk i]
    have hzB:phaseCongruent (relationDot b z) (s-e*fullAlpha k b):=by
      have heq:relationDot b y=e*fullAlpha k b+relationDot b z:=by
        rw[←hRep,fullBranchPoint_relation]
        ring
      obtain ⟨j,hj⟩:=hB'
      refine ⟨j,?_⟩
      linarith
    have hQ:=fullBranch_quadratic_upper k b hl hk hM Δ z hSum 0 s e he hzK hzB
    rw[hBranch e he] at hQ
    have hT:=fullBranch_taylor k hl hk w Δ z hw (fun _=>rfl) hzK e 0 he 0 B C0 ρ (by norm_num) hB.le hC0.le hρ.le hρ1
      (by simp) hΔ hz
    rw[hRep] at hT
    have hL:= (abs_le.mp hT).2
    have hc:fullTaylorConstant m l 0 B C0*ρ^3≤C*ρ^3:=mul_le_mul_of_nonneg_right
      (by unfold C;linarith) (by positivity)
    change cosineWeight w y≤fullLeading k b+C*ρ^3
    linarith
  · have hL:cos (π/l)-π^2/2*ρ^2≤fullLeading k b:=(fullLeading_bounds k b hl hD hM hDM).1
    exact (le_of_not_ge H).trans (hL.trans (by change fullLeading k b≤fullLeading k b+C*ρ^3;linarith[show 0≤C*ρ^3 by positivity]))
end
end R533.Actual
