module
public import R533.ActualFullSupportRigidityFinal

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem full_actual_phase_minimizer {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(hL:rankTwoAffineLattice (fourTuple A B H) k b)(hl:4≤relationLength k)
    (hD:0<transverseDistance k b)(w φ:Fin 4→ℝ)(hw:probabilityWeights w)
    (hMin:actualPhaseF (oneDimensionalRows (fourTuple A B H)) w φ=actualCL (oneDimensionalRows (fourTuple A B H))):
    fullTwoRowOptimal k b w (relationDot k φ) (relationDot b φ) (actualCL (oneDimensionalRows (fourTuple A B H))):=by
  let n:=fourTuple A B H
  let U:=actualCL (oneDimensionalRows n)
  have hNon:∃i,k i≠0:=by
    by_contra! h
    have H':relationLength k=0:=by simp[relationLength,h]
    omega
  refine ⟨hw,?_,?_⟩
  · intro x hx hb
    have hφ:phaseOrbit n φ x:=(normalized_twoRow_phaseOrbit hn.2.2.2.1 hL φ x).2 ⟨hx,hb⟩
    rw[←hMin]
    exact (actualPhaseF_isGreatest (oneDimensionalRows n) w φ).2 ⟨x,(oneDimensionalOrbit_eq _ _ _).2 hφ,rfl⟩
  · intro w' hw' t s
    let D:=transverseDistance k b
    let x₀:=fun i=>t/(relationLength k:ℝ)*fullSign k i
    obtain ⟨lam,v,hDist,hkv,hv,hbv⟩:=transverseDistance_dual k b hNon
    let φ':Fin 4→ℝ:=fun i=>x₀ i+((s-relationDot b x₀)/D)*v i
    have hkφ:relationDot k φ'=t:=by
      unfold φ'
      rw[relationDot_shift,hkv,mul_zero,add_zero]
      unfold x₀ relationDot
      simp_rw[show ∀i,(k i:ℝ)*(t/(relationLength k:ℝ)*fullSign k i)=t/(relationLength k:ℝ)*((k i:ℝ)*fullSign k i) by intro;ring,←Finset.mul_sum]
      change t/(relationLength k:ℝ)*relationDot k (fullSign k)=t
      rw[fullSign_relation,div_mul_cancel₀ _ (by exact_mod_cast (show relationLength k≠0 by omega))]
    have hbφ:relationDot b φ'=s:=by
      unfold φ'
      rw[relationDot_shift,hbv]
      change relationDot b x₀+(s-relationDot b x₀)/D*D=s
      field_simp [show D≠0 from hD.ne'] <;> ring
    let S:Set ℝ:={a|∃w φ:Fin 4→ℝ,probabilityWeights w∧actualPhaseF (oneDimensionalRows n) w φ=a}
    have hS:BddBelow S:=by
      rw[show S={z|∃a:Fin 4→ℂ,coefficientMass a=1∧circleNorm n a=z} from phaseValue_min_set_eq n]
      exact ⟨0,fun _ ⟨a,_,he⟩=>he ▸ circleNorm_nonneg _ _⟩
    have hLe:U≤actualPhaseF (oneDimensionalRows n) w' φ':=csInf_le hS ⟨w',φ',hw',rfl⟩
    obtain ⟨x,hx,hV⟩:=(actualPhaseF_isGreatest (oneDimensionalRows n) w' φ').1
    obtain ⟨hkx,hbx⟩:=(normalized_twoRow_phaseOrbit hn.2.2.2.1 hL φ' x).1 ((oneDimensionalOrbit_eq n φ' x).1 hx)
    rw[hkφ] at hkx
    rw[hbφ] at hbx
    exact ⟨x,hkx,hbx,by rw[hV];exact hLe⟩

/-- Saturation turns the two half-turn relations into real phases, by doubling
the actual phases and applying the genuine character orbit theorem. -/
theorem full_real_phase_of_half_turns {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(hL:rankTwoAffineLattice (fourTuple A B H) k b)(φ:Fin 4→ℝ)
    (hk:phaseCongruent (relationDot k φ) π)
    (hb:∃j:ℤ,phaseCongruent (relationDot b φ) ((j:ℝ)*π)):
    ∃s t:ℝ,∀i:Fin 4,∃q:ℤ,φ i+s+(fourTuple A B H i:ℝ)*t=(q:ℝ)*π:=by
  let n:=fourTuple A B H
  let x:=fun i=>2*φ i
  have hDot(a:Fin 4→ℤ):relationDot a x=2*relationDot a φ:=by
    unfold x relationDot
    rw[Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  have hK:phaseCongruent (relationDot k x) (relationDot k (fun _=>0)):=by
    obtain ⟨j,hj⟩:=hk
    refine ⟨1+2*j,?_⟩
    rw[hDot,hj]
    simp[relationDot];ring
  have hB:phaseCongruent (relationDot b x) (relationDot b (fun _=>0)):=by
    obtain ⟨j,p,hp⟩:=hb
    refine ⟨j+2*p,?_⟩
    rw[hDot,hp]
    simp[relationDot];ring
  obtain ⟨u,v,hφ⟩:=(normalized_twoRow_phaseOrbit hn.2.2.2.1 hL _ x).2 ⟨hK,hB⟩
  refine ⟨-u/2,-v/2,fun i=>?_⟩
  obtain ⟨q,hq⟩:=hφ i
  refine ⟨q,?_⟩
  change 2*φ i=0+u+(n i:ℝ)*v+(q:ℝ)*(2*π) at hq
  change φ i+-u/2+(n i:ℝ)*(-v/2)=(q:ℝ)*π
  linarith

/-- Literal eventual real-phase assertion of Theorem 1.3 for every extremal
complex coefficient vector (arbitrary positive coefficient mass). -/
theorem actual_fixed_fullSupport_eventual_real (k:Fin 4→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0):
    ∃H0:ℝ,0<H0∧∀A B H:ℕ,normalizedTuple A B H→shortestAffineRelation (fourTuple A B H) k→
      H0≤(H:ℝ)→∀a:Fin 4→ℂ,a≠0→
      coefficientMass a=sidonConstant (fourTuple A B H)*circleNorm (fourTuple A B H) a→
      ∃s t:ℝ,∀i:Fin 4,(cis (s+(fourTuple A B H i:ℝ)*t)*a i).im=0:=by
  obtain ⟨D0,hD0,hReal⟩:=full_twoRow_eventual_real_phase k hl hk ⟨0,hk 0⟩
  let l:ℝ:=relationLength k
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  refine ⟨l*D0/2,by positivity,fun A B H hn hs hH a ha hExt=>?_⟩
  let n:=fourTuple A B H
  obtain ⟨K,b,hB⟩:=normalized_four_basis_exists hn
  obtain ⟨b',hb⟩:=shortest_completes_basis hB hs
  let D:=transverseDistance k b'
  have hD:0<D:=transverseDistance_pos k b' hs.2.1 (affineBasis_not_proportional hb)
  have hHD:(H:ℝ)≤l*D/2:=normalized_four_HD_lower hn hb
  have hD0':D0≤D:=by
    apply le_of_mul_le_mul_left _ hlp
    nlinarith only [hH,hHD]
  let M:=coefficientMass a
  have hM:0<M:=coefficientMass_pos a ha
  let a':Fin 4→ℂ:=fun i=>(M⁻¹:ℝ)*a i
  have ha':coefficientMass a'=1:=by
    have he:‖((M⁻¹:ℝ):ℂ)‖=M⁻¹:=by rw[Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hM)]
    unfold a'
    rw[coefficientMass_mul,he,inv_mul_cancel₀ hM.ne']
  obtain ⟨w,φ,hw,hφ⟩:=normalized_coefficients_phase a' ha'
  have hS:sidonConstant n=(actualCL (oneDimensionalRows n))⁻¹:=sidonConstant_inverse_actualCL
    (by decide : 0<4) n (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)
  have hCL:0<actualCL (oneDimensionalRows n):=normalized_cL_positive hn
  have haL:circleNorm n a'=actualCL (oneDimensionalRows n):=by
    have he:‖((M⁻¹:ℝ):ℂ)‖=M⁻¹:=by rw[Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hM)]
    unfold a'
    rw[circleNorm_mul,he]
    change M=sidonConstant n*circleNorm n a at hExt
    rw[hS] at hExt
    field_simp [hM.ne',hCL.ne'] at hExt ⊢
    nlinarith
  have hMin:actualPhaseF (oneDimensionalRows n) w φ=actualCL (oneDimensionalRows n):=by
    rw[phaseF_eq_circleNorm,hφ,haL]
  have hOpt:=full_actual_phase_minimizer hn hb.1 hl hD w φ hw hMin
  obtain ⟨hK,hB'⟩:=hReal b' hD0' w (relationDot k φ) (relationDot b' φ) _ hOpt
  obtain ⟨s,t,hh⟩:=full_real_phase_of_half_turns hn hb.1 φ hK hB'
  refine ⟨s,t,fun i=>?_⟩
  have he:a i=(M:ℂ)*phaseCoefficients w φ i:=by
    rw[hφ]
    unfold a'
    push_cast
    field_simp [show (M:ℂ)≠0 by exact_mod_cast hM.ne']
  rw[he]
  unfold phaseCoefficients
  have hPart:cis (s+(n i:ℝ)*t)*((M:ℂ)*((w i:ℂ)*cis (φ i)))=(M*w i:ℝ)*cis (φ i+s+(n i:ℝ)*t):=by
    rw[show φ i+s+(n i:ℝ)*t=φ i+(s+(n i:ℝ)*t) by ring,cis_add (φ i) (s+(n i:ℝ)*t)]
    push_cast;ring
  -- Use the same literal phase equality with the paper's character action.
  change (cis (s+(n i:ℝ)*t)*((M:ℂ)*((w i:ℂ)*cis (φ i)))).im=0
  rw[hPart]
  obtain ⟨q,hq⟩:=hh i
  rw[hq]
  have hcis:cis ((q:ℝ)*π)=(-1:ℂ)^q:=by rw[cis_zpow,cis_pi]
  rw[hcis]
  have hreal:(-1:ℂ)^q=((( -1:ℝ)^q:ℝ):ℂ):=by push_cast;rfl
  rw[hreal,Complex.mul_im]
  simp only[Complex.ofReal_im,mul_zero,zero_mul,add_zero]

end
end R533.Actual
