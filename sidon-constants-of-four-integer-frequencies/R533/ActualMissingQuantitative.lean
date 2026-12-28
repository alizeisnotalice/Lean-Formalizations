module
public import R533.ActualMissingPerturbQuant

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- The full uniform two-sided D⁻² deficit of original Lemma 3.1. -/
theorem actual_missing_quantitative_deficit (k:Fin 4→ℤ)(hl:4≤relationLength k)(hEven:Even (relationLength k))
    (j:Fin 4)(hj:k j=0)(hsupp:∀i,i≠j→k i≠0):
    ∃C>0,∀A B H:ℕ,∀b:Fin 4→ℤ,normalizedTuple A B H→
      shortestAffineRelation (fourTuple A B H) k→affineBasis (fourTuple A B H) k b→
      ∀g:ℤ,0<g→b j=g→g<(relationLength k:ℤ)→
      missingAStar (g:ℝ) (relationDot b (branchCenter k 1))<cos (π/relationLength k)→
      C/transverseDistance k b^2≤cos (π/relationLength k)-actualCL (oneDimensionalRows (fourTuple A B H))∧
      cos (π/relationLength k)-actualCL (oneDimensionalRows (fourTuple A B H))≤π^2/(2*transverseDistance k b^2):=by
  obtain ⟨C,hC,hPert⟩:=actual_missing_perturb_uniform k hl hEven j hj hsupp
  refine ⟨C,hC,fun A B H b hn hk hB g hg hb hgl hA=>?_⟩
  let n:=fourTuple A B H
  let D:=transverseDistance k b
  let c:=cos (π/relationLength k)
  have hD:0<D:=transverseDistance_pos k b hk.2.1 (affineBasis_not_proportional hB)
  have hTwo:=actual_two_row_bound hn hB.1 hl hD
  refine ⟨?_,by linarith[hTwo.1]⟩
  obtain ⟨s,d,δ,hδ,hδ1,hBd⟩:=hPert n b hk hB g hg hb hgl hA
  let x₀:=branchCenter k 1
  let α:=relationDot b x₀
  obtain ⟨lam,v,hDist,hkv,hv,hbv⟩:=transverseDistance_dual k b hk.2.1
  let φ:Fin 4→ℝ:=fun i=>x₀ i+((s-α)/D)*v i
  have hkφ:relationDot k φ=π:=by
    unfold φ
    rw[relationDot_shift,hkv,mul_zero,add_zero,relationDot_branchCenter k hl,one_mul]
  have hbφ:relationDot b φ=s:=by
    unfold φ
    rw[relationDot_shift,hbv]
    change α+(s-α)/D*D=s
    field_simp
    ring
  let q:Fin 4→ℝ:=fun i=>angleSign (k i)
  let ψ:Fin 4→ℝ:=fun i=>φ i+δ*d*q i
  let w:=missingPerturbedWeight k j δ
  have hw:probabilityWeights w:=missingPerturbedWeight_prob k (by omega) j hδ.le hδ1
  let S:Set ℝ:={z|∃w φ:Fin 4→ℝ,probabilityWeights w∧actualPhaseF (oneDimensionalRows n) w φ=z}
  have hS:BddBelow S:=by
    rw[show S={z|∃a:Fin 4→ℂ,coefficientMass a=1∧circleNorm n a=z} from phaseValue_min_set_eq n]
    exact ⟨0,fun _ ⟨a,_,he⟩=>he ▸ circleNorm_nonneg _ _⟩
  obtain ⟨x,hx,hEq⟩:=(actualPhaseF_isGreatest (oneDimensionalRows n) w ψ).1
  obtain ⟨hkx,hbx⟩:=(normalized_twoRow_phaseOrbit hn.2.2.2.1 hB.1 ψ x).1 ((oneDimensionalOrbit_eq n ψ x).1 hx)
  let y:Fin 4→ℝ:=fun i=>x i-δ*d*q i
  have hcsub(a:Fin 4→ℤ)(ha:phaseCongruent (relationDot a x) (relationDot a ψ)):
      phaseCongruent (relationDot a y) (relationDot a φ):=by
    obtain ⟨z,hz⟩:=ha
    refine ⟨z,?_⟩
    have hy:relationDot a y=relationDot a x+(-δ*d)*relationDot a q:=by
      rw[←relationDot_shift]
      congr 1
      funext i
      unfold y
      ring
    have hψ:relationDot a ψ=relationDot a φ+δ*d*relationDot a q:=relationDot_shift _ _ _ _
    rw[hy,hz,hψ]
    ring
  let z:Fin 4→ℝ:=fun i=>wrappedAngle (y i)
  have hz:z∈phaseCube 4:=fun i _=>wrappedAngle_mem _
  have hzk:phaseCongruent (relationDot k z) π:=phaseCongruent_trans (relationDot_wrapped k y) (hkφ ▸ hcsub k hkx)
  have hzb:phaseCongruent (relationDot b z) s:=phaseCongruent_trans (relationDot_wrapped b y) (hbφ ▸ hcsub b hbx)
  have hCos:cosineWeight w x=cosineWeight w (fun i=>z i+δ*d*q i):=by
    unfold cosineWeight
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply phaseCongruent_cos
    refine ⟨toIocDiv Real.two_pi_pos (-π) (y i),?_⟩
    change x i=wrappedAngle (y i)+δ*d*q i+(toIocDiv Real.two_pi_pos (-π) (y i):ℝ)*(2*π)
    rw[wrappedAngle_eq]
    unfold y
    ring
  have hFinal:cosineWeight w x≤c-C/D^2:=by
    rw[hCos]
    exact hBd z hz hzk hzb
  have hU:actualCL (oneDimensionalRows n)≤c-C/D^2:=
    (csInf_le hS ⟨w,ψ,hw,rfl⟩).trans (hEq ▸ hFinal)
  linarith

end
end R533.Actual
