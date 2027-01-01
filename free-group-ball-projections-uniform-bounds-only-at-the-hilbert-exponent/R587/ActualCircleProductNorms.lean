module
public import R587.ActualCircleProductTime
public import R587.ActualGroupBall
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped BigOperators CStarAlgebra ComplexOrder ContinuousFunctionalCalculus

theorem circlePaperFamily_conditions (M:ℕ)(hM:0<M)(t:ℝ):
    FreeFamilyPrefix (groupVNComplexTrace (Γ:=FreeGroup TargetLetter))
      (fun i=>groupSupportedAlgebra (circleConjugateSubgroup i)) (M^3) ∧
    (∀i<M^3,circlePaperFactor M hM t i∈groupSupportedAlgebra (circleConjugateSubgroup i)) ∧
    (∀i<M^3,groupVNRealTrace (circlePaperFactor M hM t i*star (circlePaperFactor M hM t i))=1) ∧
    (∀i<M^3,circlePaperFactor M hM t i*star (circlePaperFactor M hM t i)≤(25:ℝ)•1):=by
  refine ⟨fun w hn hw=>circleConjugate_free w hn hw.1,?_,?_,?_⟩
  · intro i hi
    exact actualCircleConjugateFactor_mem i _ _ _ _
  · intro i hi
    exact actualCircleConjugateFactor_mean i _ _ _ _
  · intro i hi
    exact actualCircleFactor_bound _ _ _ _ _

theorem circlePaperProduct_two (M:ℕ)(hM:0<M)(t:ℝ):
    freeTracialNorm groupVNRealTrace (circlePaperProduct M hM t) 2=1:=by
  obtain ⟨l,u,hl,hu,H⟩:=actual_free_variance_law_uniform (show 0<(2:ℝ) by norm_num)
    (show (2:ℝ)≤4 by norm_num) (show (1:ℝ)≤25 by norm_num)
  have hc:=circlePaperFamily_conditions M hM t
  exact (H (GroupVNType (FreeGroup TargetLetter)) groupVNComplexTrace
    (fun i=>groupSupportedAlgebra (circleConjugateSubgroup i)) (circlePaperFactor M hM t) (M^3)
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).1

/-- True §4.6 for the original circle product in the actual rank-two
group algebra, not an ambient free-algebra assumption. Exact M^3 factors
and M^2 copies per class; constants independent M. -/
theorem actual_circle_product_time_norms {p κ:ℝ}(hp:2<p)(hp4:p≤4)(hκ:0<κ)(hκ1:κ≤1/64):
    ∃C:ℝ,0<C∧∀M:ℕ,∀hM:0<M,∀t:ℝ,
      freeTracialNorm groupVNRealTrace (circlePaperProduct M hM t) 2=1 ∧
      (t∈paperTimeI circlePaperH→freeTracialNorm groupVNRealTrace (circlePaperProduct M hM t) p≤C) ∧
      (t∈paperTimeJ M circlePaperH κ→
       freeTracialNorm groupVNRealTrace (circlePaperProduct M hM t) (p/(p-1))≤C*(M:ℝ)^(1/p-1/2)):=by
  let q:=p/(p-1)
  have hp₀:0<p:=by linarith
  have hden:0<p-1:=by linarith
  have hq:0<q:=div_pos hp₀ hden
  have hq2:q<2:=(div_lt_iff₀ hden).mpr (by linarith)
  have hExpP:0≤1/2-1/p:=by apply sub_nonneg.mpr;exact (div_le_iff₀ hp₀).mpr (by linarith)
  have hExpQ:1/2-1/q≤0:=by apply sub_nonpos.mpr;exact (le_div_iff₀ hq).mpr (by linarith)
  have hEqQ:1/2-1/q=1/p-1/2:=by dsimp [q];field_simp;ring
  obtain ⟨l₁,u₁,hl₁,hu₁,H₁⟩:=actual_free_variance_law_uniform hp₀ hp4 (show (1:ℝ)≤25 by norm_num)
  obtain ⟨l₂,u₂,hl₂,hu₂,H₂⟩:=actual_free_variance_law_uniform hq (show q≤4 by linarith) (show (1:ℝ)≤25 by norm_num)
  let P:=1+256*circlePaperH
  let c:=κ*circlePaperH/(2*Real.pi)
  have hP:0<P:=by unfold P circlePaperH;norm_num
  have hc:0<c:=div_pos (mul_pos hκ (by unfold circlePaperH;norm_num)) (by positivity)
  let C:=max (u₁*P^(1/2-1/p)) (u₂*c^(1/2-1/q))
  refine ⟨C,(mul_pos hu₁ (Real.rpow_pos_of_pos hP _)).trans_le (le_max_left ..),?_⟩
  intro M hM t
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  have hcFam:=circlePaperFamily_conditions M hM t
  have H:=H₁ (GroupVNType (FreeGroup TargetLetter)) groupVNComplexTrace
    (fun i=>groupSupportedAlgebra (circleConjugateSubgroup i)) (circlePaperFactor M hM t) (M^3)
    hcFam.1 hcFam.2.1 hcFam.2.2.1 hcFam.2.2.2
  have HH:=H₂ (GroupVNType (FreeGroup TargetLetter)) groupVNComplexTrace
    (fun i=>groupSupportedAlgebra (circleConjugateSubgroup i)) (circlePaperFactor M hM t) (M^3)
    hcFam.1 hcFam.2.1 hcFam.2.2.1 hcFam.2.2.2
  have hR:0<1+circlePaperVarianceSum M hM t:=by
    have :=Finset.sum_nonneg (fun i (_:i∈Finset.range (M^3))=>freeVariance_nonneg groupVNRealTrace (circlePaperFactor M hM t) i)
    dsimp [circlePaperVarianceSum];linarith
  refine ⟨circlePaperProduct_two M hM t,?_,?_⟩
  · intro ht
    have hU:1+circlePaperVarianceSum M hM t≤P:=by dsimp [P];linarith [circlePaperVarianceSum_small M hM ht]
    exact H.2.2.2.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hU hExpP) hu₁.le).trans (le_max_left ..))
  · intro ht
    have hLow:c*(M:ℝ)≤1+circlePaperVarianceSum M hM t:=by
      have Hlow:=circlePaperVarianceSum_large M hM hκ hκ1 ht
      dsimp [c];linarith
    have hUpper:=Real.rpow_le_rpow_of_nonpos (mul_pos hc hM') hLow hExpQ
    rw [Real.mul_rpow hc.le hM'.le] at hUpper
    have Hfin:=HH.2.2.2.trans (mul_le_mul_of_nonneg_left hUpper hu₂.le)
    change freeTracialNorm groupVNRealTrace (circlePaperProduct M hM t) q≤u₂*(c^(1/2-1/q)*(M:ℝ)^(1/2-1/q)) at Hfin
    rw [←mul_assoc,hEqQ] at Hfin
    -- Keep the coefficient at the original exponent to use its maximum.
    have Hc:u₂*c^(1/p-1/2)≤C:=by rw [←hEqQ];exact le_max_right ..
    exact Hfin.trans (mul_le_mul_of_nonneg_right Hc (Real.rpow_nonneg hM'.le _))

end R587
