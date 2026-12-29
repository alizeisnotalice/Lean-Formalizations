module
public import R532.ActualABCCollision

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem abcProjection_scaled_entropy {d s ρ lam:ℝ}(hd:0 < d) (hs:0 ≤ s)
    (hρ:0<ρ)(hρ1:ρ≤1)(hlam:ρ≤|lam|)
    (Q:Finset GridPoint) (a:ℝ):
    (Q.card:ℝ)^2≤R532.spN d (Q.image (fun p=>lam*project d a p))*(d/ρ)^s*abcProjectionEnergy d s Q a:=by
  let f:=R532.spFloor d ∘ (fun p=>lam*project d a p)
  let J:=Q.image f
  let m:ℤ→ℝ:=fun j=>(Q.filter (fun p=>f p=j)).card
  have hJ:R532.spN d (Q.image (fun p=>lam*project d a p))=J.card:=by
    unfold R532.spN R532.spGrid J f
    rw [Finset.image_image]
  have hCount:(Q.card:ℝ)=∑j∈J,m j:=by
    rw [Finset.card_eq_sum_card_image f Q,Nat.cast_sum]
  have hCS:(Q.card:ℝ)^2≤(J.card:ℝ)*(∑j∈J,(m j)^2):=by
    rw [hCount]
    exact sq_sum_le_card_mul_sum_sq
  have hRow:∀p∈Q,m (f p)≤(d/ρ)^s*∑q∈Q,positiveWeight d s (projectedDist d a p q):=by
    intro p hp
    let F:=Q.filter (fun q=>f q=f p)
    have hrad : d ≤ d/ρ := by rw [le_div_iff₀ hρ]; exact mul_le_of_le_one_right hd.le hρ1
    have hrp : 0 < d/ρ := div_pos hd hρ
    have hSame:∀q∈F,(d/ρ)^(-s)≤positiveWeight d s (projectedDist d a p q):=by
      intro q hq
      have hh:=R532.abc_same_floor_close hd (Finset.mem_filter.mp hq).2.symm
      change |lam*project d a p-lam*project d a q|<d at hh
      rw [←mul_sub,abs_mul] at hh
      have hD:projectedDist d a p q≤d/ρ:=by
        apply (le_div_iff₀ hρ).2
        change |project d a p-project d a q| * ρ≤d
        have hu:=mul_le_mul_of_nonneg_right hlam (abs_nonneg (project d a p-project d a q))
        nlinarith only [hu,hh.le]
      unfold positiveWeight
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hd (le_max_left _ _)) (max_le hrad hD) (by linarith)
    have hS:(F.card:ℝ)*(d/ρ)^(-s)≤∑q∈F,positiveWeight d s (projectedDist d a p q):=by
      simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hSame
    have hSub:=Finset.sum_le_sum_of_subset_of_nonneg (show F ⊆ Q from Finset.filter_subset _ Q)
      (fun q hq _=>positiveWeight_nonneg hd s (projectedDist d a p q))
    have H:=mul_le_mul_of_nonneg_left (hS.trans hSub) (Real.rpow_nonneg hrp.le s)
    change (F.card:ℝ)≤_
    refine le_trans ?_ H
    rw [show (d/ρ)^s*((F.card:ℝ)*(d/ρ)^(-s))=(F.card:ℝ)*((d/ρ)^s*(d/ρ)^(-s)) by ring,←Real.rpow_add hrp,add_neg_cancel,Real.rpow_zero,mul_one]
  have hSum:(∑j∈J,m j^2)=∑p∈Q,m (f p):=by
    rw [←Finset.sum_fiberwise_of_maps_to (fun p hp=>Finset.mem_image_of_mem f hp)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show (∑p∈Q.filter (fun p=>f p=j),m (f p))=∑p∈Q.filter (fun p=>f p=j),m j by
      apply Finset.sum_congr rfl;intro p hp;rw [(Finset.mem_filter.mp hp).2],Finset.sum_const,nsmul_eq_mul]
    dsimp[m]
    ring
  have hE:(∑j∈J,m j^2)≤(d/ρ)^s*abcProjectionEnergy d s Q a:=by
    rw [hSum,abcProjectionEnergy,Finset.mul_sum]
    exact Finset.sum_le_sum hRow
  rw [hJ]
  exact hCS.trans ((mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)).trans_eq (by ring))


end
end R532.OS29
