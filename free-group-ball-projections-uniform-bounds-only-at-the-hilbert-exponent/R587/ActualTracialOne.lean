module
public import R587.ActualToeplitzRestricted
@[expose] public section
noncomputable section
namespace R587
open Set Filter
open scoped CStarAlgebra ComplexOrder Topology
variable {A B:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
  [CStarAlgebra B][PartialOrder B][StarOrderedRing B]

theorem actual_tracial_one_pair (τ:ComplexTracialState A)(X Y:A):
    ‖τ.complexTrace (X*Y)‖≤freeTracialNorm τ.realTrace X 1*‖Y‖:=by
  have H:∀ε:ℝ,0<ε→‖τ.complexTrace (X*Y)‖≤
      freeMoment τ.realTrace (regularizedSquare X ε) (1/2)*‖Y‖:=by
    intro ε hε
    let U:=regularizedContraction X ε
    let P:=regularizedRightFactor X ε
    have he:U*P=X:=regularized_factorization X hε
    conv_lhs=>rw [←he,mul_assoc,τ.tracial U (P*Y),mul_assoc]
    have hp:0≤P:=strictTracePower_nonneg (regularizedSquare_strict X hε) _
    exact (tracialTrace_pos_mul_bound τ hp _).trans
      (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (by
        simpa using mul_le_mul_of_nonneg_left (regularizedContraction_norm X hε) (norm_nonneg Y))) (τ.realTrace.nonneg hp))
  have hL:=freeMoment_shift_tendsto τ (star X*X) (star_mul_self_nonneg _) (a:=(1/2:ℝ)) (by norm_num)
  have hL':Tendsto (fun ε:ℝ=>freeMoment τ.realTrace (regularizedSquare X ε) (1/2))
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (freeMoment τ.realTrace (star X*X) (1/2))) :=hL
  have h:=ge_of_tendsto (hL'.mul tendsto_const_nhds)
    ((show ∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,0<ε from self_mem_nhdsWithin).mono fun ε hε=>H ε hε)
  simpa [freeTracialNorm,Real.rpow_one] using h

theorem traceNormingElement_one_norm (X:A){ε:ℝ}(hε:0<ε):
    ‖traceNormingElement X 1 ε‖≤1:=by
  have he:traceNormingElement X 1 ε=regularizedContraction X ε:=by
    unfold traceNormingElement regularizedContraction strictTracePower regularizedSquare
    congr 1
    let D:=star X*X
    have hD:0≤D:=star_mul_self_nonneg X
    have hF:cfc (fun t:ℝ=>t+ε) D=D+ε•1:=by
      rw [cfc_add_const ε (fun t:ℝ=>t) D continuous_id.continuousOn hD.isSelfAdjoint,cfc_id' ℝ D hD.isSelfAdjoint,Algebra.algebraMap_eq_smul_one]
    have hc:ContinuousOn (fun t:ℝ=>t^(-1/2:ℝ)) ((fun t:ℝ=>t+ε) '' spectrum ℝ D):=by
      rintro _ ⟨t,ht,rfl⟩
      exact (Real.continuousAt_rpow_const _ _ (Or.inl (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hD ht) hε).ne')).continuousWithinAt
    rw [show (1-2:ℝ)/2=(-1/2:ℝ) by norm_num]
    rw [←hF,←cfc_comp' (fun t:ℝ=>t^(-1/2:ℝ)) (fun t:ℝ=>t+ε) D hc (continuous_id.add continuous_const).continuousOn hD.isSelfAdjoint]

  rw [he]
  exact regularizedContraction_norm X hε

theorem traceNorming_one_pair_tendsto (τ:ComplexTracialState A)(X:A):
    Tendsto (fun ε:ℝ=>(τ.complexTrace (star X*traceNormingElement X 1 ε)).re)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (freeTracialNorm τ.realTrace X 1)) :=by
  have H:=spectral_shift_product_limit τ.realTrace (star_mul_self_nonneg X) (d:=1) (b:=(1-2)/2)
    (by norm_num) (by norm_num)
  rw [show (1+(1-2)/2:ℝ)=1/2 by norm_num] at H
  unfold freeTracialNorm
  simp only [div_self (one_ne_zero: (1:ℝ)≠0),Real.rpow_one]
  apply H.congr'
  exact (show ∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,0<ε from self_mem_nhdsWithin).mono
    (fun ε hε=>by simpa only [Real.rpow_one] using (traceNorming_pair τ X 1 hε).symm)

theorem actual_tracial_map_contraction_one (τ:ComplexTracialState A)(ρ:ComplexTracialState B)
    (Φ:A→L[ℂ]B)(Ψ:B→L[ℂ]A)(hΨ:∀Y:B,‖Ψ Y‖≤‖Y‖)
    (hAdj:∀X Y,ρ.complexTrace (Φ X*Y)=τ.complexTrace (X*Ψ Y))(X:A):
    freeTracialNorm ρ.realTrace (Φ X) 1≤freeTracialNorm τ.realTrace X 1:=by
  apply le_of_tendsto (traceNorming_one_pair_tendsto ρ (Φ X))
  filter_upwards [(show ∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,0<ε from self_mem_nhdsWithin)] with ε hε
  let Y:=traceNormingElement (Φ X) 1 ε
  have hN:‖star Y‖≤1:=by rw [norm_star];exact traceNormingElement_one_norm _ hε
  have H:=actual_tracial_one_pair τ X (Ψ (star Y))
  have hNorm:= (hΨ (star Y)).trans hN
  have h₀:0≤freeTracialNorm τ.realTrace X 1:=Real.rpow_nonneg (freeMoment_nonneg τ.realTrace (star_mul_self_nonneg _) (by norm_num)) _
  have he:star (τ.complexTrace (X*Ψ (star Y)))=ρ.complexTrace (star (Φ X)*Y):=by
    rw [←hAdj,←ρ.star_eq,star_mul,star_star,ρ.tracial]
  change (ρ.complexTrace (star (Φ X)*Y)).re≤_
  rw [←he]
  exact (Complex.re_le_norm _).trans (by rw [norm_star];exact H.trans (by simpa using mul_le_mul_of_nonneg_left hNorm h₀))

end R587
