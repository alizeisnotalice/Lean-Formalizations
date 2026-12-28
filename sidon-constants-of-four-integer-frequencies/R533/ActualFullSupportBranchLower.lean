module
public import R533.ActualFullSupportCloseness

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def fullShiftedPhase {m:ℕ}(k b:Fin m→ℤ)(T s:ℝ):ℝ:=s-(T/(relationLength k:ℝ))*relationDot b (fullSign k)

def fullLeading {m:ℕ}(k b:Fin m→ℤ):ℝ:=
  cos (π/(relationLength k:ℝ))-cos (π/(relationLength k:ℝ))/(2*fullM k b)*(π^2-fullA k b^2)

theorem fullBranchPoint_relation {m:ℕ}(k a:Fin m→ℤ)(T e:ℝ)(z:Fin m→ℝ):
    relationDot a (fullBranchPoint k T e z)=e*fullAlpha k a+relationDot a z+
      (T/(relationLength k:ℝ))*relationDot a (fullSign k):=by
  unfold relationDot fullBranchPoint fullAlpha branchCenter fullSign
  simp_rw[mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · unfold relationDot
    simp_rw[Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem fullBranchPoint_feasible {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)
    (s T e:ℝ)(he:e=1∨e= -1)(z:Fin m→ℝ)(hz:relationDot k z=0)
    (hb:phaseCongruent (relationDot b z) (fullShiftedPhase k b T s-e*fullAlpha k b)):
    phaseCongruent (relationDot k (fullBranchPoint k T e z)) (π+T)∧
    phaseCongruent (relationDot b (fullBranchPoint k T e z)) s:=by
  rw[fullBranchPoint_relation,fullBranchPoint_relation,hz]
  have hlp:(relationLength k:ℝ)≠0:=by exact_mod_cast (show relationLength k≠0 by omega)
  have hA:fullAlpha k k=π:=by unfold fullAlpha;rw[fullSign_relation];field_simp
  rw[hA,fullSign_relation,div_mul_cancel₀ _ hlp,add_zero]
  constructor
  · rcases he with rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨-1,by push_cast;ring⟩
  · obtain ⟨j,hj⟩:=hb
    refine ⟨j,?_⟩
    rw[hj]
    unfold fullShiftedPhase
    ring

theorem fullBranch_mean_lower {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hM:0<fullM k b)(Δ:Fin m→ℝ)(T s:ℝ):
    fullLeading k b≤(fullBranchValue k b Δ T s 1+fullBranchValue k b Δ T s (-1))/2:=by
  let c:=cos (π/(relationLength k:ℝ))
  let β:=fullBeta k b Δ
  let α:=fullAlpha k b
  let M:=fullM k b
  let E:=fullDeltaEnergy k Δ
  let g:=(tan (π/(relationLength k:ℝ)))^2
  have hc:0<c:=(branch_theta_pos k hl).2.2
  have hβ:β^2≤M*g*E:=fullBeta_cauchy k b hl hk Δ
  have hPen:=fullDistance_beta_penalty α β
  have hDist:=fullDistanceMean_bound (α-β) s
  have hA':0≤halfCircularDistance (α-β):=(fullHalfDistance_bounds _).1
  have hD:fullDistanceMean (α-β) s-fullA k b^2≤π^2-2*(fullA k b)^2+β^2:=by
    unfold fullA
    nlinarith [mul_nonneg (show 0≤π/2 by positivity) hA']
  have H:fullDistanceMean (α-β) s≤π^2-fullA k b^2+M*g*E:=by linarith
  have HH:=mul_le_mul_of_nonneg_left H (show 0≤c/(2*M) by positivity)
  have hEq:(fullBranchValue k b Δ T s 1+fullBranchValue k b Δ T s (-1))/2=
      c+c/2*g*E-c/(2*M)*fullDistanceMean (α-β) s:=by
    unfold fullBranchValue fullDistanceMean
    change (c-1*sin _*T/_+c/2*g*E-c/(2*M)*(circularDistance (s-1*(α-β)))^2+
      (c-(-1)*sin _*T/_+c/2*g*E-c/(2*M)*(circularDistance (s-(-1)*(α-β)))^2))/2=_
    rw[one_mul,show s-(-1)*(α-β)=s+(α-β) by ring]
    ring
  rw[hEq]
  change c-c/(2*M)*(π^2-fullA k b^2)≤_
  have he:c/(2*M)*(M*g*E)=c/2*g*E:=by field_simp [show M≠0 from ne_of_gt hM] <;> ring
  rw[mul_add,he] at HH
  linarith

/-- The two feasible nearest corrections give the actual matching lower estimate,
not just the formal quadratic minimax. -/
theorem full_actual_branch_lower {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hD:1≤transverseDistance k b)(hM:0<fullM k b)(hm:transverseDistance k b^2≤fullM k b)
    (w:Fin m→ℝ)(hw:probabilityWeights w)(T s U A B:ℝ)(hA:0≤A)(hB:0≤B)
    (hT:|T|≤A*(transverseDistance k b)⁻¹^2)
    (hΔ:∀i,|w i-relationWeight k i|≤B*(transverseDistance k b)⁻¹)
    (hMax:∀x:Fin m→ℝ,phaseCongruent (relationDot k x) (π+T)→phaseCongruent (relationDot b x) s→cosineWeight w x≤U):
    fullLeading k b-fullTaylorConstant m (relationLength k:ℝ) A B
      ((relationLength k:ℝ)*(tan (π/(relationLength k:ℝ))*B+π))*(transverseDistance k b)⁻¹^3≤U:=by
  let l:ℝ:=relationLength k
  let D:=transverseDistance k b
  let ρ:=D⁻¹
  let Δ:Fin m→ℝ:=fun i=>w i-relationWeight k i
  let C:=l*(tan (π/l)*B+π)
  let E:=fullTaylorConstant m l A B C*ρ^3
  let s':=fullShiftedPhase k b T s
  have hDp:0<D:=by linarith
  have hρ:0≤ρ:=(inv_pos.mpr hDp).le
  have hρ1:ρ≤1:=inv_le_one_of_one_le₀ hD
  have hC:0≤C:=by have H:=fullTan_pos k hl;unfold C l;positivity
  have hSum:∑i,Δ i=0:=by simp[Δ,Finset.sum_sub_distrib,hw.2,(relationWeight_probability k (by omega)).2]
  have hBound (e:ℝ)(he:e=1∨e= -1):fullBranchValue k b Δ T s' e-E≤U:=by
    let z:=fullCorrection k b Δ s' e
    obtain ⟨hz,hb,hVal⟩:=fullCorrection_exact k b hl hk hM Δ hSum T s' e he
    have hzb(i:Fin m):|z i|≤C*ρ:=by
      rw[←div_eq_mul_inv]
      exact fullCorrection_bound k b hl hk hM hDp hm Δ B hB
        (by intro j;rw[div_eq_mul_inv];exact hΔ j) s' e he i
    obtain ⟨hK,hB'⟩:=fullBranchPoint_feasible k b hl s T e he z hz hb
    have hL:=hMax (fullBranchPoint k T e z) hK hB'
    have hTaylor:=fullBranch_taylor k hl hk w Δ z hw (by intro j;unfold Δ;ring) hz e T he A B C ρ hA hB hC hρ hρ1 hT hΔ hzb
    change |cosineWeight w (fullBranchPoint k T e z)-fullBranchQuadratic k Δ T e z|≤E at hTaylor
    rw[hVal] at hTaylor
    linarith[(abs_le.mp hTaylor).1]
  have h1:=hBound 1 (Or.inl rfl)
  have h2:=hBound (-1) (Or.inr rfl)
  have hMean:=fullBranch_mean_lower k b hl hk hM Δ T s'
  change fullLeading k b-E≤U
  linarith
end
end R533.Actual
