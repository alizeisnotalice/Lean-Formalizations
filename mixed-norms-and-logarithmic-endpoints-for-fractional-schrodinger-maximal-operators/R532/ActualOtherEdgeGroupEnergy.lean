module
public import R532.ActualOtherEdgeAmplitude
@[expose] public section
namespace R532
open Set Filter Finset MeasureTheory
open scoped Classical BigOperators Topology ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2000000

theorem otherEdge_weighted_square (K:Finset ℤ)(c z:ℤ→ℝ)(hc:∀k∈K,0≤c k):
    (∑k∈K,c k*z k)^2≤(∑k∈K,c k)*(∑k∈K,c k*(z k)^2):=by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ hc (fun k hk=>mul_nonneg (hc k hk) (sq_nonneg _))
  intro k hk
  ring_nf
  exact le_rfl

theorem otherEdge_group_energy (K:Finset ℤ)(c:ℤ→ℝ)(z:ℤ→ℝ→ℝ)(hc:∀k∈K,0≤c k)
    (hm:∀k∈K,Measurable (z k))(hz:∀k∈K,Integrable (fun x=>(z k x)^2))
    {B:ℝ}(hB:0≤B)(hE:∀k∈K,(∫x,(z k x)^2)≤B^2):
    Integrable (fun x=>(∑k∈K,c k*z k x)^2)∧
      (∫x,(∑k∈K,c k*z k x)^2)≤B^2*(∑k∈K,c k)^2:=by
  let D:=∑k∈K,c k
  let H:=fun x:ℝ=>∑k∈K,c k*(z k x)^2
  have hD:0≤D:=Finset.sum_nonneg hc
  have hH:Integrable H:=integrable_finsetSum _ fun k hk=>(hz k hk).const_mul _
  have hI:Integrable (fun x:ℝ=>(∑k∈K,c k*z k x)^2):=by
    apply (hH.const_mul D).mono
    · exact (Finset.measurable_sum _ fun k hk=>(hm k hk).const_mul _).pow_const 2 |>.aestronglyMeasurable
    · apply ae_of_all
      intro x
      rw[Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (mul_nonneg hD (Finset.sum_nonneg fun k hk=>mul_nonneg (hc k hk) (sq_nonneg _)))]
      exact otherEdge_weighted_square K c (fun k=>z k x) hc
  refine ⟨hI,?_⟩
  calc
    _≤∫x,D*H x:=integral_mono_ae hI (hH.const_mul D) (ae_of_all _ fun x=>otherEdge_weighted_square K c (fun k=>z k x) hc)
    _=D*(∑k∈K,c k*(∫x,(z k x)^2)):=by
      rw[integral_const_mul]
      congr 1
      unfold H
      rw[integral_finsetSum _ (fun k hk=>(hz k hk).const_mul _)]
      simp_rw[integral_const_mul]
    _≤D*(∑k∈K,c k*B^2):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk=>mul_le_mul_of_nonneg_left (hE k hk) (hc k hk)) hD
    _=_:=by rw[←Finset.sum_mul];unfold D;ring
end
end R532
