module
public import R532.OS23.ProjectionLocalUnion

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem delta_shift_mass_bound {d:ℕ}{t e:ℝ}(ht:t ≤ 2)(he:0 ≤ e):
    (delta (d+4))^(-t+e) ≤ 256*(delta d)^(-t)*(delta d)^e:=by
  rw [delta_add,Real.mul_rpow (delta_pos _).le (delta_pos _).le,Real.rpow_add (delta_pos _)]
  have hh:(delta 4)^(-t+e) ≤ (delta 4)^(-2:ℝ):=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)
  have hh2:(delta 4)^(-2:ℝ)=256:=by rw [Real.rpow_neg (delta_pos _).le,Real.rpow_two];norm_num [delta]
  rw [hh2] at hh
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (Real.rpow_nonneg (delta_pos _).le _) (Real.rpow_nonneg (delta_pos _).le _))).trans_eq (by ring)

theorem projection_local_pair_bound {n N b k d:ℕ}{s t σ e K W A a:ℝ}
    (hkd:k+d ≤ N)(hb:b ≤ n)(hbl:b ≤ d+4)(hs:0 ≤ s)(hs1:s ≤ 1)(ht:0 ≤ t)(ht2:t ≤ 2)(hσ:σ ≤ 1)
    (he:0 ≤ e)(hK:1 ≤ K)(hW:0 ≤ W)(ha:0<a)(hKbudget:256*K ≤ (delta (d+4))^(-e))
    (hDirBudget:(2:ℝ)^((d+4)-b)*(2*K/a) ≤ (delta (d+4))^(-e))
    (hSnap:delta b ≤ A*delta (d+4))(hInd:ProjectionAt (d+4) s t σ e (W+A))
    {P:Finset GridPoint}(hBox:∀p∈P,inBox N p)(hReg:regularCover N t K P)
    (D:Finset GridPoint)(hDbox:∀x∈D,inBox n x)(hD:horizontalGrid D)
    (hU:branchUniformAt D (n-b))(hNC:lineNC (delta n) s K (physicalDirections n D)):
    ∑x∈D,((localHighLift N (k+d) k (gridX (delta n) x) W (16*(delta d)^(-σ)) P).card:ℝ) ≤ 
      K^2*(delta N)^(-t)*(256*(delta d)^e+a*K)*D.card:=by
  let Q:=P.image (coarseLabel (N-(k+d)))
  have hQbox:∀p∈Q,inBox (k+d) p:=by
    intro p hp;obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact coarseLabel_box_general (k+d) (N-(k+d)) (by rw [show k+d+(N-(k+d))=N by omega];exact hBox q hq)
  have hQreg:regularCover (k+d) t K Q:=by
    apply regular_cover_coarse
    rwa [show k+d+(N-(k+d))=N by omega]
  have hLocal:=projection_local_mean_of_induction hb hbl hs hs1 ht hK hW ha hKbudget hDirBudget hSnap hInd hQbox hQreg D hDbox hD hU hNC
  let f:=fun x:GridPoint=>((localTubeHigh (k+d) (gridX (delta n) x) W (4*delta k) ((delta (d+4))^(-σ)) Q).card:ℝ)
  have hC:0 ≤ K*(delta (N-(k+d)))^(-t):=mul_nonneg (by linarith) (Real.rpow_nonneg (delta_pos _).le _)
  have hMass:=delta_shift_mass_bound (d:=d) ht2 he
  have hΔ:(delta N)^(-t)=(delta (N-(k+d)))^(-t)*(delta k)^(-t)*(delta d)^(-t):=by
    rw [←Real.mul_rpow (delta_pos _).le (delta_pos _).le,←delta_add,←Real.mul_rpow (delta_pos _).le (delta_pos _).le,←delta_add]
    rw [show N-(k+d)+k+d=N by omega]
  calc
    _  ≤  ∑x∈D,K*(delta (N-(k+d)))^(-t)*f x:=Finset.sum_le_sum fun x hx=>by
      have hh:=localHighLift_threshold (θ:=gridX (delta n) x) (W:=W) (k:=k) (j:=k+d) (by omega) hkd hσ hReg
      rwa [show k+d-k=d by omega] at hh
    _ = K*(delta (N-(k+d)))^(-t)*∑x∈D,f x:=by rw [Finset.mul_sum]
    _  ≤  K*(delta (N-(k+d)))^(-t)*((K*(delta k)^(-t))*((delta (d+4))^(-t+e)+a*K*(delta d)^(-t))*D.card):=
      mul_le_mul_of_nonneg_left hLocal hC
    _  ≤  K*(delta (N-(k+d)))^(-t)*((K*(delta k)^(-t))*(256*(delta d)^(-t)*(delta d)^e+a*K*(delta d)^(-t))*D.card):=by
      have hC2:0 ≤ K*(delta k)^(-t):=mul_nonneg (by linarith) (Real.rpow_nonneg (delta_pos _).le _)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left hMass _) hC2) (by positivity)) hC
    _ = _:=by rw [hΔ];ring

end
end R532.OS23
