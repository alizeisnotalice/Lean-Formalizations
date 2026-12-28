module
public import R533.ActualBranchCoercivity

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section

def twoBranchSq {m:ℕ}(k:Fin m→ℤ)(x:Fin m→ℝ):ℝ:=min (branchSq k 1 x) (branchSq k (-1) x)

theorem twoBranchSq_nonneg {m:ℕ}(k:Fin m→ℤ)(x:Fin m→ℝ):0≤twoBranchSq k x:=
  le_min (branchSq_nonneg k 1 x) (branchSq_nonneg k (-1) x)

theorem twoBranchSq_attained {m:ℕ}(k:Fin m→ℤ)(x:Fin m→ℝ):
    ∃e:ℝ,(e=1∨e= -1)∧branchSq k e x=twoBranchSq k x:=by
  by_cases h:branchSq k 1 x≤branchSq k (-1) x
  · exact ⟨1,Or.inl rfl,(min_eq_left h).symm⟩
  · exact ⟨-1,Or.inr rfl,(min_eq_right (le_of_not_ge h)).symm⟩

theorem phaseCube_row_compact {m:ℕ}(k:Fin m→ℤ)(t:ℝ):
    IsCompact (phaseCube m∩{x|phaseCongruent (relationDot k x) t}):=by
  have hC:Continuous (relationDot k):=by unfold relationDot;fun_prop
  have hcis:Continuous cis:=Circle.exp.continuous.subtype_val
  have hE:{x|phaseCongruent (relationDot k x) t}={x|cis (relationDot k x)=cis t}:=by ext;exact (cis_congruent_iff _ _).symm
  rw[hE]
  exact (isCompact_univ_pi (fun _=>isCompact_Icc)).inter_right (isClosed_eq (hcis.comp hC) continuous_const)

/-- Uniform genuine quadratic deficit on the whole torus at the supporting
weights and odd first phase.  Only the fixed first relation enters the constant. -/
theorem actual_two_branch_quadratic {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k):
    ∃C:ℝ,0<C∧∀x∈phaseCube m,phaseCongruent (relationDot k x) π→
      cosineWeight (relationWeight k) x≤cos (π/relationLength k)-C*twoBranchSq k x:=by
  let K:=phaseCube m∩{x|phaseCongruent (relationDot k x) π}
  let F:=cosineWeight (relationWeight k)
  let Z:=twoBranchSq k
  let c:=cos (π/relationLength k)
  let l:ℝ:=relationLength k
  have hL:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have hc:0<c:=(branch_theta_pos k hl).2.2
  let η:=min (c/2) (π/l)
  have hη:0<η:=by unfold η;positivity
  have hK:IsCompact K:=phaseCube_row_compact k π
  have hF:Continuous F:=by unfold F cosineWeight;fun_prop
  have hZ:Continuous Z:=(branchSq_continuous k 1).min (branchSq_continuous k (-1))
  have hK0:K.Nonempty:=by
    obtain ⟨x,hx,_⟩:=rank_one_extremal_attainment k hl
    exact ⟨fun i=>wrappedAngle (x i),⟨fun i _=>wrappedAngle_mem _,phaseCongruent_trans (relationDot_wrapped k x) hx⟩⟩
  obtain ⟨xM,hxM,hM⟩:=hK.exists_isMaxOn hK0 hZ.continuousOn
  let B:=Z xM+1
  have hB:0<B:=by unfold B;linarith[twoBranchSq_nonneg k xM]
  let Kfar:=K∩{x|η^2≤Z x}
  have hKfar:IsCompact Kfar:=hK.inter_right (isClosed_le continuous_const hZ)
  have hGap:∃gap:ℝ,0<gap∧∀x∈Kfar,F x≤c-gap:=by
    by_cases hN:Kfar.Nonempty
    · obtain ⟨x,hx,hMax⟩:=hKfar.exists_isMaxOn hN hF.continuousOn
      have hlt:F x<c:=by
        apply lt_of_le_of_ne (relation_repeated_upper k hl x hx.1.2).1
        intro h
        have H:=branchSq_zero_at_max k hl x hx.1.1 hx.1.2 h
        have h0:Z x=0:=by
          unfold Z twoBranchSq
          rcases H with H|H
          · rw[H,min_eq_left (branchSq_nonneg k (-1) x)]
          · rw[H,min_eq_right (branchSq_nonneg k 1 x)]
        have hX:η^2≤Z x:=hx.2
        rw[h0] at hX
        nlinarith
      exact ⟨c-F x,by linarith,fun y hy=>by have H:=hMax hy;change F y≤F x at H;linarith⟩
    · exact ⟨1,by norm_num,fun x hx=>False.elim (hN ⟨x,hx⟩)⟩
  obtain ⟨gap,hgp,hGap'⟩:=hGap
  let C:=min (c/(4*l)) (gap/B)
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,fun x hx hr=>?_⟩
  have hxK:x∈K:=⟨hx,hr⟩
  have hZx:0≤Z x:=twoBranchSq_nonneg k x
  by_cases hNear:Z x≤η^2
  · obtain ⟨e,he,hE⟩:=twoBranchSq_attained k x
    have hSmall:√(branchSq k e x)≤η:=by
      rw[hE]
      exact (Real.sqrt_le_left hη.le).2 hNear
    have H:=branch_local_quadratic k hl e he x hr hSmall
    rw[hE] at H
    have HC:C≤c/(4*l):=min_le_left _ _
    exact H.trans (by linarith[mul_le_mul_of_nonneg_right HC hZx])
  · have hfar:x∈Kfar:=⟨hxK,(le_of_not_ge hNear)⟩
    have HF:=hGap' x hfar
    have hbnd:Z x≤B:=by
      have H:=hM hxK
      change Z x≤Z xM at H
      unfold B
      linarith
    have hcB:C≤gap/B:=min_le_right _ _
    have H:(gap/B)*Z x≤gap:=by
      calc
        _≤(gap/B)*B:=mul_le_mul_of_nonneg_left hbnd (by positivity)
        _=gap:=div_mul_cancel₀ _ hB.ne'
    have HH:C*Z x≤gap:=(mul_le_mul_of_nonneg_right hcB hZx).trans H
    linarith

end
end R533.Actual
