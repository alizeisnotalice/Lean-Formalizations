module
public import R587.ActualPaperCornerWaveFactor
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open Set Complex MeasureTheory
open scoped CStarAlgebra ComplexOrder ContinuousFunctionalCalculus

def cornerPaperProduct {k:ℕ}(M:ℕ)(hM:0<M)(D:SmallRadialProjection k)(t:ℝ):CornerType (paperProjection (M^4) D):=
  freePrefixProduct (cornerPaperFactor M hM D t) (M^4)

def cornerPaperVarianceSum {k:ℕ}(M:ℕ)(hM:0<M)(D:SmallRadialProjection k)(t:ℝ):ℝ:=
  ∑i∈Finset.range (M^4),freeVariance (paperCornerTrace (M^4) D).realTrace (cornerPaperFactor M hM D t) i

theorem cornerPaperVarianceSum_small {M k:ℕ}(hM:1000≤M)(D:SmallRadialProjection k)(hk:M^2≤k)
    {t:ℝ}(ht:t∈paperTimeI (cornerPaperH M)):
    cornerPaperVarianceSum M (by omega) D t≤3000000000:=by
  have hM₀:0<M:=by omega
  have hh:=cornerPaperH_pos hM₀
  have hh1:=cornerPaperH_small hM
  have H:=cornerPaperSigma_bound hM₀ D hk
  have hEach:∀i∈Finset.range (M^4),freeVariance (paperCornerTrace (M^4) D).realTrace (cornerPaperFactor M hM₀ D t) i≤3000000000*(cornerPaperH M)^4:=by
    intro i hi
    rw [cornerPaperFactor_variance hM D hk t (Finset.mem_range.mp hi)]
    have hT:=paperTimeCenter_bounds M hM₀ hh (circlePaperClass M hM₀ i)
    have hT':0≤t∧t≤cornerPaperH M:=ht
    apply actual_cornerWaveVariance_small H.1 H.2 hh hh1
    · unfold cornerPaperCenter
      rw [abs_of_nonpos (by linarith [hT.2,hT.1,hT'.2])]
      linarith [hT.1,hT'.2]
    · unfold cornerPaperCenter
      rw [abs_of_nonpos (by linarith [hT.1,hT'.2])]
      linarith [hT.2,hT'.1]
  unfold cornerPaperVarianceSum
  refine (Finset.sum_le_sum hEach).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold cornerPaperH
  push_cast
  field_simp [show (M:ℝ)≠0 by exact_mod_cast hM₀.ne']
  <;> ring

theorem cornerPaperVarianceSum_large {M k:ℕ}(hM:1000≤M)(D:SmallRadialProjection k)(hk:M^2≤k)
    {κ t:ℝ}(hκ:0<κ)(hκ1:κ≤1/64)(ht:t∈paperTimeJ M (cornerPaperH M) κ):
    (κ/32)*(M:ℝ)≤cornerPaperVarianceSum M (by omega) D t:=by
  have hM₀:0<M:=by omega
  have hh:=cornerPaperH_pos hM₀
  have hh1:=cornerPaperH_small hM
  have H:=cornerPaperSigma_bound hM₀ D hk
  obtain ⟨j,hj⟩:=mem_iUnion.mp ht
  let S:Finset ℕ:=(Finset.range (M^3)).image (fun a=>j.val+M*a)
  have hS:S⊆Finset.range (M^4):=by
    intro i hi
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hi
    apply Finset.mem_range.mpr
    calc
      j.val+M*a<M+M*a:=Nat.add_lt_add_right j.isLt _
      _=M*(a+1):=by ring
      _≤M*M^3:=Nat.mul_le_mul_left _ (Nat.succ_le_iff.mpr (Finset.mem_range.mp ha))
      _=M^4:=by ring
  have hCard:S.card=M^3:=by
    unfold S
    rw [Finset.card_image_of_injective _ (circlePaperCopies_injective M hM₀ j),Finset.card_range]
  have hDelta:paperTimeDelta M (cornerPaperH M)=(cornerPaperH M)^2:=by unfold paperTimeDelta cornerPaperH;ring
  have hEach:∀i∈S,κ*(cornerPaperH M)^2/32≤freeVariance (paperCornerTrace (M^4) D).realTrace (cornerPaperFactor M hM₀ D t) i:=by
    intro i hi
    have hIdx:=Finset.mem_range.mp (hS hi)
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hi
    rw [cornerPaperFactor_variance hM D hk t hIdx]
    unfold cornerPaperCenter
    rw [circlePaperCopies_class M hM₀ j a]
    apply actual_cornerWaveVariance_large H.1 H.2 hh hh1 hκ hκ1
    change paperTimeCenter M (cornerPaperH M) j-κ*paperTimeDelta M (cornerPaperH M)≤t ∧
      t≤paperTimeCenter M (cornerPaperH M) j+κ*paperTimeDelta M (cornerPaperH M) at hj
    rw [hDelta] at hj
    exact abs_le.mpr ⟨by linarith [hj.1],by linarith [hj.2]⟩
  have H:=Finset.sum_le_sum hEach
  rw [Finset.sum_const,hCard,nsmul_eq_mul] at H
  have he:((M^3:ℕ):ℝ)*(κ*(cornerPaperH M)^2/32)=(κ/32)*(M:ℝ):=by
    unfold cornerPaperH
    push_cast
    field_simp [show (M:ℝ)≠0 by exact_mod_cast hM₀.ne']
    <;> ring
  rw [he] at H
  unfold cornerPaperVarianceSum
  exact H.trans (Finset.sum_le_sum_of_subset_of_nonneg hS (fun i hi hn=>freeVariance_nonneg _ _ _))

theorem cornerPaperProduct_two {M k:ℕ}(hM:1000≤M)(D:SmallRadialProjection k)(hk:M^2≤k)(t:ℝ):
    freeTracialNorm (paperCornerTrace (M^4) D).realTrace (cornerPaperProduct M (by omega) D t) 2=1:=by
  have hM₀:0<M:=by omega
  have H:=free_variance_actual_moments (paperCornerTrace (M^4) D)
    (actualCornerRadialAlgebra (paperProjection (M^4) D) (paperFiniteU (M^4) k) ((k:ℝ)⁻¹))
    (cornerPaperFactor M hM₀ D t) (M^4) (actual_paper_corner_freePrefix D)
    (fun i hi=>cornerPaperFactor_member hM D hk t hi)
    (fun i hi=>cornerPaperFactor_mean hM D hk t hi)
  unfold freeTracialNorm cornerPaperProduct
  change (freeMoment (paperCornerTrace (M^4) D).realTrace (freePrefixSquare (cornerPaperFactor M hM₀ D t) (M^4)) (2/2))^(1/2:ℝ)=1
  norm_num [freeMoment_one _ (freePrefixSquare_nonneg _ _),H.1]

theorem actual_corner_product_time_norms {p κ:ℝ}(hp:2<p)(hp4:p≤4)(hκ:0<κ)(hκ1:κ≤1/64):
    ∃C:ℝ,0<C∧∀M k:ℕ,∀hM:1000≤M,∀D:SmallRadialProjection k,M^2≤k→∀t:ℝ,
      freeTracialNorm (paperCornerTrace (M^4) D).realTrace (cornerPaperProduct M (by omega) D t) 2=1 ∧
      (t∈paperTimeI (cornerPaperH M)→freeTracialNorm (paperCornerTrace (M^4) D).realTrace (cornerPaperProduct M (by omega) D t) p≤C) ∧
      (t∈paperTimeJ M (cornerPaperH M) κ→freeTracialNorm (paperCornerTrace (M^4) D).realTrace (cornerPaperProduct M (by omega) D t) (p/(p-1))≤C*(M:ℝ)^(1/p-1/2)):=by
  let q:=p/(p-1)
  have hp₀:0<p:=by linarith
  have hden:0<p-1:=by linarith
  have hq:0<q:=div_pos hp₀ hden
  have hq2:q<2:=(div_lt_iff₀ hden).mpr (by linarith)
  have hExpP:0≤1/2-1/p:=by apply sub_nonneg.mpr;exact (div_le_iff₀ hp₀).mpr (by linarith)
  have hExpQ:1/2-1/q≤0:=by apply sub_nonpos.mpr;exact (le_div_iff₀ hq).mpr (by linarith)
  have hEqQ:1/2-1/q=1/p-1/2:=by dsimp [q];field_simp;ring
  obtain ⟨l₁,u₁,hl₁,hu₁,H₁⟩:=actual_free_variance_law_uniform hp₀ hp4 (show (1:ℝ)≤36 by norm_num)
  obtain ⟨l₂,u₂,hl₂,hu₂,H₂⟩:=actual_free_variance_law_uniform hq (show q≤4 by linarith) (show (1:ℝ)≤36 by norm_num)
  let P:ℝ:=3000000001
  let c:=κ/32
  have hP:0<P:=by unfold P;norm_num
  have hc:0<c:=by unfold c;positivity
  let C:=max (u₁*P^(1/2-1/p)) (u₂*c^(1/2-1/q))
  refine ⟨C,(mul_pos hu₁ (Real.rpow_pos_of_pos hP _)).trans_le (le_max_left ..),?_⟩
  intro M k hM D hk t
  have hM₀:0<M:=by omega
  have hM':0<(M:ℝ):=by exact_mod_cast hM₀
  have hh:=cornerPaperH_pos hM₀
  let τ:=paperCornerTrace (M^4) D
  let F:=actualCornerRadialAlgebra (paperProjection (M^4) D) (paperFiniteU (M^4) k) ((k:ℝ)⁻¹)
  let V:=cornerPaperFactor M hM₀ D t
  have hOrder: t∈Icc 0 (5*cornerPaperH M)→∀i<M^4,V i*star (V i)≤(36:ℝ)•1:=
    fun ht i hi=>cornerPaperFactor_order hM D hk ht hi
  have hR:0<1+cornerPaperVarianceSum M hM₀ D t:=by
    have :=Finset.sum_nonneg (fun i (_:i∈Finset.range (M^4))=>freeVariance_nonneg τ.realTrace V i)
    dsimp [cornerPaperVarianceSum,τ,V] at *
    linarith
  refine ⟨cornerPaperProduct_two hM D hk t,?_,?_⟩
  · intro ht
    have ht':t∈Icc 0 (5*cornerPaperH M):=⟨ht.1,ht.2.trans (by linarith)⟩
    have H:=H₁ (CornerType (paperProjection (M^4) D)) τ F V (M^4)
      (actual_paper_corner_freePrefix D) (fun i hi=>cornerPaperFactor_member hM D hk t hi)
      (fun i hi=>cornerPaperFactor_mean hM D hk t hi) (hOrder ht')
    have hU:1+cornerPaperVarianceSum M hM₀ D t≤P:=by dsimp [P];linarith [cornerPaperVarianceSum_small hM D hk ht]
    exact H.2.2.2.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hU hExpP) hu₁.le).trans (le_max_left ..))
  · intro ht
    have htR:=paperTimeJ_subset hM₀ hh (by linarith:κ≤1/2) ht
    have ht':t∈Icc 0 (5*cornerPaperH M):=⟨by linarith [htR.1],by linarith [htR.2]⟩
    have H:=H₂ (CornerType (paperProjection (M^4) D)) τ F V (M^4)
      (actual_paper_corner_freePrefix D) (fun i hi=>cornerPaperFactor_member hM D hk t hi)
      (fun i hi=>cornerPaperFactor_mean hM D hk t hi) (hOrder ht')
    have hLow:c*(M:ℝ)≤1+cornerPaperVarianceSum M hM₀ D t:=by
      have Hlow:=cornerPaperVarianceSum_large hM D hk hκ hκ1 ht
      dsimp [c];linarith
    have hUpper:=Real.rpow_le_rpow_of_nonpos (mul_pos hc hM') hLow hExpQ
    rw [Real.mul_rpow hc.le hM'.le] at hUpper
    have Hfin:=H.2.2.2.trans (mul_le_mul_of_nonneg_left hUpper hu₂.le)
    change freeTracialNorm τ.realTrace (cornerPaperProduct M hM₀ D t) q≤u₂*(c^(1/2-1/q)*(M:ℝ)^(1/2-1/q)) at Hfin
    rw [←mul_assoc,hEqQ] at Hfin
    have Hc:u₂*c^(1/p-1/2)≤C:=by rw [←hEqQ];exact le_max_right ..
    exact Hfin.trans (mul_le_mul_of_nonneg_right Hc (Real.rpow_nonneg hM'.le _))

end PaperGenerator
end R587
