module
public import R533.ActualTwoRowOrbit

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def oneDimensionalRows {m:ℕ}(n:Fin m→ℤ):Fin 2→Fin m→ℤ:=
  characterRows (fun i (_:Fin 1)=>n i)

theorem oneDimensionalOrbit_eq {m:ℕ}(n:Fin m→ℤ)(φ x:Fin m→ℝ):
    multiPhaseOrbit (oneDimensionalRows n) φ x↔phaseOrbit n φ x:=by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v 0,v 1,fun i=>?_⟩
    simpa[oneDimensionalRows,characterRows,Fin.sum_univ_two,add_assoc,mul_comm] using hv i
  · rintro ⟨s,t,h⟩
    refine ⟨![s,t],fun i=>?_⟩
    simpa[oneDimensionalRows,characterRows,Fin.sum_univ_two,add_assoc,mul_comm] using h i

def phaseCoefficients {m:ℕ}(w φ:Fin m→ℝ):Fin m→ℂ:=fun i=>(w i:ℂ)*cis (φ i)

theorem phaseCoefficients_mass {m:ℕ}(w φ:Fin m→ℝ)(hw:probabilityWeights w):
    coefficientMass (phaseCoefficients w φ)=1:=by
  unfold coefficientMass phaseCoefficients
  simp_rw[norm_mul,cis_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  simp_rw[abs_of_nonneg (hw.1 _)]
  exact hw.2

theorem phaseCoefficients_real_eval {m:ℕ}(n:Fin m→ℤ)(w φ:Fin m→ℝ)(s t:ℝ):
    (cis s*evalLaurent n (phaseCoefficients w φ) (cis t)).re=
      cosineWeight w (fun i=>φ i+s+(n i:ℝ)*t):=by
  unfold evalLaurent phaseCoefficients cosineWeight
  rw[Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[←cis_zpow,show cis s*((w i:ℂ)*cis (φ i)*cis ((n i:ℝ)*t))=
    (w i:ℂ)*(cis (φ i)*cis s*cis ((n i:ℝ)*t)) by ring,←cis_add,←cis_add,Complex.mul_re]
  simp[cis_re]

theorem phaseF_eq_circleNorm {m:ℕ}(n:Fin m→ℤ)(w φ:Fin m→ℝ):
    actualPhaseF (oneDimensionalRows n) w φ=circleNorm n (phaseCoefficients w φ):=by
  have HG:=actualPhaseF_isGreatest (oneDimensionalRows n) w φ
  apply le_antisymm
  · obtain ⟨x,hx,he⟩:=HG.1
    obtain ⟨s,t,h⟩:=(oneDimensionalOrbit_eq n φ x).1 hx
    have hc(i:Fin m):cos (x i)=cos (φ i+s+(n i:ℝ)*t):=phaseCongruent_cos (h i)
    rw[←he]
    unfold cosineWeight
    simp_rw[hc]
    change cosineWeight w (fun i=>φ i+s+(n i:ℝ)*t)≤_
    rw[←phaseCoefficients_real_eval]
    calc
      _≤‖cis s*evalLaurent n (phaseCoefficients w φ) (cis t)‖:=Complex.re_le_norm _
      _=‖evalLaurent n (phaseCoefficients w φ) (cis t)‖:=by rw[norm_mul,cis_norm,one_mul]
      _≤_:=circleNorm_bound n _ _ (cis_norm t)
  · obtain ⟨z,hz,he⟩:=circleNorm_attain n (phaseCoefficients w φ)
    obtain ⟨t,ht⟩:=cis_represent hz
    obtain ⟨u,hu,hu'⟩:=align_phase (evalLaurent n (phaseCoefficients w φ) z)
    obtain ⟨s,hs⟩:=cis_represent hu
    let x:Fin m→ℝ:=fun i=>φ i+s+(n i:ℝ)*t
    have hx:multiPhaseOrbit (oneDimensionalRows n) φ x:=
      (oneDimensionalOrbit_eq n φ x).2 ⟨s,t,fun i=>phaseCongruent_refl _⟩
    have hval:cosineWeight w x=circleNorm n (phaseCoefficients w φ):=by
      rw[show cosineWeight w x=(cis s*evalLaurent n (phaseCoefficients w φ) (cis t)).re from (phaseCoefficients_real_eval n w φ s t).symm,ht,hs,hu',Complex.ofReal_re,he]
    rw[←hval]
    exact HG.2 ⟨x,hx,rfl⟩

theorem normalized_coefficients_phase {m:ℕ}(a:Fin m→ℂ)(ha:coefficientMass a=1):
    ∃w φ:Fin m→ℝ,probabilityWeights w∧phaseCoefficients w φ=a:=by
  refine ⟨fun i=>‖a i‖,fun i=>(a i).arg,⟨fun i=>norm_nonneg _,ha⟩,?_⟩
  funext i
  exact (coefficient_arg_rep (a i)).symm

theorem phaseValue_min_set_eq {m:ℕ}(n:Fin m→ℤ):
    {v|∃w φ:Fin m→ℝ,probabilityWeights w∧actualPhaseF (oneDimensionalRows n) w φ=v}=
      {v|∃a:Fin m→ℂ,coefficientMass a=1∧circleNorm n a=v}:=by
  ext v
  constructor
  · rintro ⟨w,φ,hw,hv⟩
    exact ⟨phaseCoefficients w φ,phaseCoefficients_mass w φ hw,(phaseF_eq_circleNorm n w φ).symm.trans hv⟩
  · rintro ⟨a,ha,hv⟩
    obtain ⟨w,φ,hw,rfl⟩:=normalized_coefficients_phase a ha
    exact ⟨w,φ,hw,(phaseF_eq_circleNorm n w φ).trans hv⟩

theorem sidonConstant_inverse_actualCL {m:ℕ}(hm:0<m)(n:Fin m→ℤ)(hn:Function.Injective n):
    sidonConstant n=(actualCL (oneDimensionalRows n))⁻¹:=by
  have H:=sidonConstant_maximum_ratio hm n hn
  -- Work directly with the attained ratio on the coefficient mass simplex.
  obtain ⟨a,ha,hpos,hEq⟩:=H
  have hS:= (sidonConstant_isLeast hm n hn).1
  have hSpos:0<sidonConstant n:=lt_of_lt_of_le (by norm_num) (sidonBound_one_le hm n hS)
  have hLeast:IsLeast {v|∃b:Fin m→ℂ,coefficientMass b=1∧circleNorm n b=v}
    (sidonConstant n)⁻¹:=by
    refine ⟨⟨a,ha,?_⟩,?_⟩
    · rw[hEq.1,ha,one_div,inv_inv]
    · rintro v ⟨b,hb,rfl⟩
      have hh:=hS b _ (circleNorm_bound n b)
      rw[hb] at hh
      rw[←one_div]
      exact (div_le_iff₀ hSpos).2 (by rwa[mul_comm] at hh)
  have he:actualCL (oneDimensionalRows n)=(sidonConstant n)⁻¹:=by
    unfold actualCL
    rw[phaseValue_min_set_eq]
    exact hLeast.csInf_eq
  rw[he,inv_inv]
end
end R533.Actual
