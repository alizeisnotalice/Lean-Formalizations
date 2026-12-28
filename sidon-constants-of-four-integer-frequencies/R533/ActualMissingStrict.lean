module
public import R533.ActualMissingStrictCore

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

theorem actual_missing_strict_of_AStar {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(hBasis:affineBasis (fourTuple A B H) k b)
    (hl:4≤relationLength k)(j:Fin 4)(hj:k j=0)(hsupp:∀i,i≠j→k i≠0)
    {g:ℤ}(hg:0<g)(hb:b j=g)
    (hA:missingAStar (g:ℝ) (relationDot b (fun i=>angleSign (k i)*(π/relationLength k)))<
      cos (π/relationLength k)):
    actualCL (oneDimensionalRows (fourTuple A B H))<cos (π/relationLength k):=by
  let θ:ℝ:=π/relationLength k
  let c:=cos θ
  let x₀:Fin 4→ℝ:=fun i=>angleSign (k i)*θ
  let α:=relationDot b x₀
  change missingAStar (g:ℝ) α<c at hA
  have hθ:0<θ:=by unfold θ;positivity
  have hθπ:θ<π:=by
    unfold θ
    apply div_lt_self Real.pi_pos
    exact_mod_cast (show 1<relationLength k by omega)
  have hsin:0<sin θ:=Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  obtain ⟨a,⟨s,rfl⟩,havg⟩:=exists_lt_of_csInf_lt (show (range (missingAverage (g:ℝ) α)).Nonempty from ⟨_,⟨0,rfl⟩⟩) hA
  let Cp:=cos (circularDistance (s-α)/(g:ℝ))
  let Cm:=cos (circularDistance (s+α)/(g:ℝ))
  have hAvg:(Cp+Cm)/2<c:=havg
  let gap:=c-(Cp+Cm)/2
  let d:ℝ:=(Cp-Cm)/(2*sin θ)
  have hd:d*sin θ=(Cp-Cm)/2:=by unfold d;field_simp
  have hgap:0<gap:=sub_pos.mpr hAvg
  have hK:=affineBasis_first_nonzero hBasis
  obtain ⟨lam,v,hD,hkv,hv,hbv⟩:=transverseDistance_dual k b hK
  have hpos:0<transverseDistance k b:=transverseDistance_pos k b hK (affineBasis_not_proportional hBasis)
  let φ:Fin 4→ℝ:=fun i=>x₀ i+((s-α)/transverseDistance k b)*v i
  have hkφ:relationDot k φ=π:=by
    unfold φ
    rw[relationDot_shift,hkv,mul_zero,add_zero]
    exact relationDot_equal_angle_exact k hl
  have hbφ:relationDot b φ=s:=by
    unfold φ
    rw[relationDot_shift,hbv]
    change α+(s-α)/transverseDistance k b*transverseDistance k b=s
    field_simp
    ring
  let K:Set (Fin 4→ℝ):=phaseCube 4∩{x|phaseCongruent (relationDot k x) π}∩
      {x|phaseCongruent (relationDot b x) s}
  have hClose(a:Fin 4→ℤ)(t:ℝ):IsClosed {x|phaseCongruent (relationDot a x) t}:=by
    have hC:Continuous (relationDot a):=by unfold relationDot;fun_prop
    have hcis:Continuous cis:=Circle.exp.continuous.subtype_val
    have hE:{x|phaseCongruent (relationDot a x) t}={x|cis (relationDot a x)=cis t}:=by ext;exact (cis_congruent_iff _ _).symm
    rw[hE]
    exact isClosed_eq (hcis.comp hC) continuous_const
  have hComp:IsCompact K:=((isCompact_univ_pi (fun _=>isCompact_Icc)).inter_right (hClose k π)).inter_right (hClose b s)
  have hN:K.Nonempty:=by
    refine ⟨fun i=>wrappedAngle (φ i),⟨⟨?_,?_⟩,?_⟩⟩
    · exact fun i _=>wrappedAngle_mem _
    · exact phaseCongruent_trans (relationDot_wrapped k φ) (hkφ.symm ▸ phaseCongruent_refl π)
    · exact phaseCongruent_trans (relationDot_wrapped b φ) (hbφ.symm ▸ phaseCongruent_refl s)
  let F:=cosineWeight (relationWeight k)
  let G:(Fin 4→ℝ)→ℝ:=fun x=>-F x-d*missingShiftSine k x+cos (x j)
  have hF:Continuous F:=by unfold F cosineWeight;fun_prop
  have hG:Continuous G:=by unfold G F missingShiftSine cosineWeight;fun_prop
  have hM(x:Fin 4→ℝ)(hx:x∈K):F x≤c:=(relation_repeated_upper k hl x hx.1.2).1
  have hNeg(x:Fin 4→ℝ)(hx:x∈K)(he:F x=c):G x≤-gap:=by
    have hR:=(relation_repeated_upper k hl x hx.1.2).2 he
    have hx0:x₀ j=0:=by simp[x₀,hj,angleSign]
    rcases hR with hP|hM
    · have hS:missingShiftSine k x=sin θ:=missingShiftSine_branch k (by omega) x θ hP
      have hbranch:phaseCongruent ((g:ℝ)*x j) (s-α):=missing_phase_branch b j hb x x₀ s hx0
        (fun i hi=>hP i (hsupp i hi)) hx.2
      have hC:cos (x j)≤Cp:=cosine_root_upper hg hbranch
      change -F x-d*missingShiftSine k x+cos (x j)≤-gap
      rw[he,hS,hd]
      unfold gap
      linarith
    · have hS:missingShiftSine k x= -sin θ:=missingShiftSine_branch_neg k (by omega) x θ hM
      have he':relationDot b (fun i=> -x₀ i)= -α:=by unfold α relationDot;simp_rw[mul_neg,Finset.sum_neg_distrib]
      have hbranch:=missing_phase_branch b j hb x (fun i=> -x₀ i) s (by simp[hx0])
        (fun i hi=>hM i (hsupp i hi)) hx.2
      rw[he',sub_neg_eq_add] at hbranch
      have hC:cos (x j)≤Cm:=cosine_root_upper hg hbranch
      change -F x-d*missingShiftSine k x+cos (x j)≤-gap
      rw[he,hS,mul_neg,hd]
      unfold gap
      linarith
  obtain ⟨δ,hδ,hδ1,hPert⟩:=compact_negative_first_variation hComp hN F G hF hG c gap (|d|+d^2/2) hgap (by positivity) hM hNeg
  let q:Fin 4→ℝ:=fun i=>angleSign (k i)
  let ψ:Fin 4→ℝ:=fun i=>φ i+δ*d*q i
  let w:=missingPerturbedWeight k j δ
  have hw:probabilityWeights w:=missingPerturbedWeight_prob k (by omega) j hδ.le hδ1
  let n:=fourTuple A B H
  have hS:BddBelow {z:ℝ|∃w φ:Fin 4→ℝ,probabilityWeights w∧actualPhaseF (oneDimensionalRows n) w φ=z}:=by
    rw[show {z:ℝ|∃w φ:Fin 4→ℝ,probabilityWeights w∧actualPhaseF (oneDimensionalRows n) w φ=z}=
      {z|∃a:Fin 4→ℂ,coefficientMass a=1∧circleNorm n a=z} from phaseValue_min_set_eq n]
    exact ⟨0,fun _ ⟨a,_,he⟩=>he ▸ circleNorm_nonneg n a⟩
  obtain ⟨x,hx,hEq⟩:=(actualPhaseF_isGreatest (oneDimensionalRows n) w ψ).1
  obtain ⟨hkx,hbx⟩:=(normalized_twoRow_phaseOrbit hn.2.2.2.1 hBasis.1 ψ x).1 ((oneDimensionalOrbit_eq n ψ x).1 hx)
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
  have hz:z∈K:=by
    refine ⟨⟨fun i _=>wrappedAngle_mem _,?_⟩,?_⟩
    · exact phaseCongruent_trans (relationDot_wrapped k y) (hkφ ▸ hcsub k hkx)
    · exact phaseCongruent_trans (relationDot_wrapped b y) (hbφ ▸ hcsub b hbx)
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
  have hBound:=missingPerturbed_bound k (by omega) j hj z d δ hδ.le hδ1
  have hFinal:cosineWeight w x<c:=by
    rw[hCos]
    exact hBound.trans_lt (hPert z hz)
  exact (csInf_le hS ⟨w,ψ,hw,rfl⟩).trans_lt (hEq ▸ hFinal)
end
end R533.Actual
