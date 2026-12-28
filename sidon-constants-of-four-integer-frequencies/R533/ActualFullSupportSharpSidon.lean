module
public import R533.ActualFullSupportSharpOrder
public import R533.ActualAccumulationFamilies

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section

theorem actual_fixed_fullSupport_sharp_lower (k:Fin 4→ℤ)(hl:4≤relationLength k)
    (hsupp:∀i,k i≠0):
    ∃C:ℝ,0<C∧∀A B H:ℕ,normalizedTuple A B H→shortestAffineRelation (fourTuple A B H) k→
      C/(H:ℝ)^2≤sidonConstant (fourTuple A B H)-(cos (π/relationLength k))⁻¹:=by
  obtain ⟨C,hC,hBound⟩:=actual_full_support_deficit_order k hl hsupp
  refine ⟨C/4,by positivity,fun A B H hn hk=>?_⟩
  let n:=fourTuple A B H
  obtain ⟨K,b,hB⟩:=normalized_four_basis_exists hn
  obtain ⟨B',hb⟩:=shortest_completes_basis hB hk
  let D:=transverseDistance k B'
  have hD:0<D:=transverseDistance_pos _ _ hk.2.1 (affineBasis_not_proportional hb)
  obtain ⟨s,hs⟩:=hBound n B' hk hb
  let x₀:=branchCenter k 1
  obtain ⟨lam,v,hDist,hkv,hv,hbv⟩:=transverseDistance_dual k B' hk.2.1
  let φ:Fin 4→ℝ:=fun i=>x₀ i+((s-relationDot B' x₀)/D)*v i
  have hkφ:relationDot k φ=π:=by
    unfold φ
    rw[relationDot_shift,hkv,mul_zero,add_zero,relationDot_branchCenter k hl,one_mul]
  have hbφ:relationDot B' φ=s:=by
    unfold φ
    rw[relationDot_shift,hbv]
    change relationDot B' x₀+(s-relationDot B' x₀)/D*D=s
    field_simp;ring
  let w:=relationWeight k
  have hw:probabilityWeights w:=relationWeight_probability k (by omega)
  let S:Set ℝ:={z|∃w φ:Fin 4→ℝ,probabilityWeights w∧actualPhaseF (oneDimensionalRows n) w φ=z}
  have hS:BddBelow S:=by
    rw[show S={z|∃a:Fin 4→ℂ,coefficientMass a=1∧circleNorm n a=z} from phaseValue_min_set_eq n]
    exact ⟨0,fun _ ⟨a,_,he⟩=>he ▸ circleNorm_nonneg _ _⟩
  obtain ⟨x,hx,hEq⟩:=(actualPhaseF_isGreatest (oneDimensionalRows n) w φ).1
  obtain ⟨h1,h2⟩:=(normalized_twoRow_phaseOrbit hn.2.2.2.1 hb.1 φ x).1 ((oneDimensionalOrbit_eq n φ x).1 hx)
  rw[hkφ] at h1
  rw[hbφ] at h2
  let y:=fun i=>wrappedAngle (x i)
  have hy:y∈phaseCube 4:=fun _ _=>wrappedAngle_mem _
  have hCoef:cosineWeight w x≤cos (π/relationLength k)-C/D^2:=by
    rw[←cosineWeight_wrapped w x]
    exact hs y hy (phaseCongruent_trans (relationDot_wrapped k x) h1)
      (phaseCongruent_trans (relationDot_wrapped B' x) h2)
  let cL:=actualCL (oneDimensionalRows n)
  let c:=cos (π/relationLength k)
  have hU:cL≤c-C/D^2:=(csInf_le hS ⟨w,φ,hw,rfl⟩).trans (hEq ▸ hCoef)
  have hcl:0<cL:=normalized_cL_positive hn
  have hc:0<c:=(branch_theta_pos k hl).2.2
  have hc1:c≤1:=Real.cos_le_one _
  have hcl1:cL≤1:=by linarith[show 0≤C/D^2 by positivity]
  have hprod:0<c*cL:=by positivity
  have hprod1:c*cL≤1:=by nlinarith[mul_le_mul hc1 hcl1 hcl.le (by norm_num : (0:ℝ)≤1)]
  rw[sidonConstant_inverse_actualCL (by decide : 0<4) n (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)]
  change C/4/(H:ℝ)^2≤cL⁻¹-c⁻¹
  rw[show cL⁻¹-c⁻¹=(c-cL)/(c*cL) by field_simp <;> ring]
  have hD2:D≤2*(H:ℝ):=normalized_D_upper hn hb
  have hH:0<(H:ℝ):=by exact_mod_cast (show 0<H by have:=hn.2.2.1;omega)
  calc
    _=C/(2*(H:ℝ))^2:=by ring
    _≤C/D^2:=div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_left₀ hD.le hD2 2)
    _≤c-cL:=by linarith
    _≤_:=by
      apply (le_div_iff₀ hprod).2
      exact mul_le_of_le_one_right (by linarith[show 0≤C/D^2 by positivity]) hprod1

/-- Every listed secant is attained with the sharp positive order H⁻² on
an explicit normalized family, not merely convergence from above. -/
theorem actual_sharp_order_all_secants (j:ℕ)(hj:2≤j):
    ∃C>0,∃K>0,∀M:ℕ,2*j*j+8*j+1≤M→
      let H:=M+j-1
      C/(H:ℝ)^2≤sidonConstant (fourTuple 1 M H)-(cos (π/(2*j)))⁻¹∧
      sidonConstant (fourTuple 1 M H)-(cos (π/(2*j)))⁻¹≤K/(H:ℝ)^2:=by
  let k:=fullSupportFamilyRow j
  have hl:4≤relationLength k:=by unfold k;rw[fullSupportFamily_row_length hj];omega
  obtain ⟨C,hC,hL⟩:=actual_fixed_fullSupport_sharp_lower k hl (fullSupportFamily_row_support hj)
  refine ⟨C,hC,π^2*(2*(j:ℝ))^2/2,by positivity,fun M hM=>?_⟩
  have hn:=fullSupportFamily_norm hj (show 2≤M by omega)
  have hk:=fullSupportFamily_shortest hj (show 2*j*j<M by omega)
  have hL':=hL 1 M (M+j-1) hn hk
  have hH:4*relationLength k≤M+j-1:=by unfold k;rw[fullSupportFamily_row_length hj];omega
  have hU:=(actual_fixed_relation_upper hn hk hH).2
  unfold k at hL' hU
  rw[fullSupportFamily_row_length hj] at hL' hU
  push_cast at hL' hU
  exact ⟨hL',by rw[div_div];exact hU⟩

end
end R533.Actual
