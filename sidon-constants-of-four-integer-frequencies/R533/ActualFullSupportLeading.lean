module
public import R533.ActualFullSupportBranchUpper

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem full_actual_lower {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)(hNon:∃i,k i≠0):
    ∃C D0:ℝ,0<C∧1≤D0∧∀b:Fin m→ℤ,D0≤transverseDistance k b→
      ∀(w:Fin m→ℝ),probabilityWeights w→∀t s U:ℝ,
      (∀x:Fin m→ℝ,phaseCongruent (relationDot k x) t→phaseCongruent (relationDot b x) s→cosineWeight w x≤U)→
      fullLeading k b-C*(transverseDistance k b)⁻¹^3≤U:=by
  obtain ⟨A,B,D0,hA,hB,hD0,hClose⟩:=full_parameters_close k hl hk
  let l:ℝ:=relationLength k
  let c:=cos (π/l)
  let K:=l*(tan (π/l)*B+π)
  let C:=fullTaylorConstant m l A B K+1
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have hTan:0<tan (π/l):=fullTan_pos k hl
  have hK:0<K:=by unfold K;positivity
  have hC:0<C:=by unfold C fullTaylorConstant;positivity
  refine ⟨C,D0,hC,hD0,fun b hd w hw t s U hMax=>?_⟩
  let D:=transverseDistance k b
  let ρ:=D⁻¹
  have hD1:1≤D:=hD0.trans hd
  have hDp:0<D:=by linarith
  have hρ:0<ρ:=inv_pos.mpr hDp
  have hm:D^2≤fullM k b:=(fullM_D_bounds k b hl hk hNon).1
  have hM:0<fullM k b:=(sq_pos_of_pos hDp).trans_le hm
  by_cases H:c≤U
  · have hL:fullLeading k b≤c:=(fullLeading_bounds k b hl hDp hM hm).2
    linarith [show 0≤C*ρ^3 by positivity]
  · let T:=wrappedAngle (t-π)
    have hT:|T|≤π:=abs_le.mpr (wrappedAngle_mem _)
    have ht:phaseCongruent (π+T) t:=by
      refine ⟨-toIocDiv Real.two_pi_pos (-π) (t-π),?_⟩
      unfold T
      rw[wrappedAngle_eq]
      push_cast;ring
    have hMax'(x:Fin m→ℝ)(hx:phaseCongruent (relationDot k x) (π+T))(hb:phaseCongruent (relationDot b x) s):
        cosineWeight w x≤U:=hMax x (phaseCongruent_trans hx ht) hb
    obtain ⟨hTb,hΔ⟩:=hClose b hd w hw T s hT (fun x hx hb=>(hMax' x hx hb).trans (le_of_not_ge H))
    have hL:=full_actual_branch_lower k b hl hk hD1 hM hm w hw T s U A B hA.le hB.le hTb hΔ hMax'
    have hE:fullTaylorConstant m l A B K*ρ^3≤C*ρ^3:=mul_le_mul_of_nonneg_right (by unfold C;linarith) (by positivity)
    change fullLeading k b-C*ρ^3≤U
    linarith

/-- Exact O_k(D⁻³) expansion for the original four-frequency minimax c_L.
All constants are independent of the second primitive lattice row. -/
theorem actual_fullSupport_CL_leading (k:Fin 4→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0):
    ∃C D0:ℝ,0<C∧1≤D0∧∀A B H:ℕ,normalizedTuple A B H→∀b:Fin 4→ℤ,
      rankTwoAffineLattice (fourTuple A B H) k b→D0≤transverseDistance k b→
      |actualCL (oneDimensionalRows (fourTuple A B H))-fullLeading k b|≤C*(transverseDistance k b)⁻¹^3:=by
  have hNon:∃i,k i≠0:=⟨0,hk 0⟩
  obtain ⟨C1,D1,hC1,hD1,hLower⟩:=full_actual_lower k hl hk hNon
  obtain ⟨C2,D2,hC2,hD2,hUpper⟩:=full_actual_branch_upper k hl hk hNon
  let C:=max C1 C2
  let D0:=max D1 D2
  have hC:0<C:=hC1.trans_le (le_max_left _ _)
  have hD0:1≤D0:=hD1.trans (le_max_left _ _)
  refine ⟨C,D0,hC,hD0,fun A B H hn b hL hD=>?_⟩
  let n:=fourTuple A B H
  let D:=transverseDistance k b
  have hDp:0<D:=by have H:=hD0.trans hD;linarith
  let S:Set ℝ:={v|∃w φ:Fin 4→ℝ,probabilityWeights w∧actualPhaseF (oneDimensionalRows n) w φ=v}
  have hS:BddBelow S:=by
    rw[show S={z|∃a:Fin 4→ℂ,coefficientMass a=1∧circleNorm n a=z} from phaseValue_min_set_eq n]
    exact ⟨0,fun _ ⟨a,_,he⟩=>he ▸ circleNorm_nonneg _ _⟩
  have hSnon:S.Nonempty:=⟨_,relationWeight k,(fun _=>0),relationWeight_probability k (by omega),rfl⟩
  have hCL:fullLeading k b-C1*D⁻¹^3≤actualCL (oneDimensionalRows n):=by
    apply le_csInf hSnon
    rintro v ⟨w,φ,hw,rfl⟩
    apply hLower b ((le_max_left _ _).trans hD) w hw (relationDot k φ) (relationDot b φ)
    intro x hkx hbx
    have hφ:phaseOrbit n φ x:=(normalized_twoRow_phaseOrbit hn.2.2.2.1 hL φ x).2 ⟨hkx,hbx⟩
    exact (actualPhaseF_isGreatest (oneDimensionalRows n) w φ).2 ⟨x,(oneDimensionalOrbit_eq _ _ _).2 hφ,rfl⟩
  obtain ⟨w,hw,s,hs⟩:=hUpper b ((le_max_right _ _).trans hD)
  let x₀:=branchCenter k 1
  obtain ⟨lam,v,hDist,hkv,hv,hbv⟩:=transverseDistance_dual k b hNon
  let φ:Fin 4→ℝ:=fun i=>x₀ i+((s-relationDot b x₀)/D)*v i
  have hkφ:relationDot k φ=π:=by
    unfold φ
    rw[relationDot_shift,hkv,mul_zero,add_zero,relationDot_branchCenter k hl,one_mul]
  have hbφ:relationDot b φ=s:=by
    unfold φ
    rw[relationDot_shift,hbv]
    change relationDot b x₀+(s-relationDot b x₀)/D*D=s
    field_simp;ring
  obtain ⟨x,hx,hEq⟩:=(actualPhaseF_isGreatest (oneDimensionalRows n) w φ).1
  obtain ⟨h1,h2⟩:=(normalized_twoRow_phaseOrbit hn.2.2.2.1 hL φ x).1 ((oneDimensionalOrbit_eq n φ x).1 hx)
  rw[hkφ] at h1
  rw[hbφ] at h2
  have hCU:actualCL (oneDimensionalRows n)≤fullLeading k b+C2*D⁻¹^3:=
    (csInf_le hS ⟨w,φ,hw,rfl⟩).trans (hEq ▸ hs x h1 h2)
  change |actualCL (oneDimensionalRows n)-fullLeading k b|≤C*D⁻¹^3
  exact abs_le.mpr ⟨by linarith[mul_le_mul_of_nonneg_right (le_max_left C1 C2) (show 0≤D⁻¹^3 by positivity)],
    by linarith[mul_le_mul_of_nonneg_right (le_max_right C1 C2) (show 0≤D⁻¹^3 by positivity)]⟩
end
end R533.Actual
