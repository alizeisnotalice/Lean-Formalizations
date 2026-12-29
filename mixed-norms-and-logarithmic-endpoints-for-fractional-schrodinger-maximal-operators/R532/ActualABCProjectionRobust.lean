module
public import R532.ActualABCProjectionEnergy

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

def abcProjectionEnergy (d s:ℝ) (P:Finset GridPoint) (a:ℝ):ℝ:=
  ∑p∈P,∑q∈P,positiveWeight d s (projectedDist d a p q)

theorem abcProjectionEnergy_nonneg {d:ℝ}(hd:0 < d) (s:ℝ) (P:Finset GridPoint) (a:ℝ):
    0 ≤ abcProjectionEnergy d s P a:=
  Finset.sum_nonneg (fun p hp=>Finset.sum_nonneg (fun q hq=>positiveWeight_nonneg hd _ _))

theorem abcProjectionEnergy_mono {d:ℝ}(hd:0 < d) (s:ℝ){P Q:Finset GridPoint}(h:Q⊆P) (a:ℝ):
    abcProjectionEnergy d s Q a ≤ abcProjectionEnergy d s P a:=by
  unfold abcProjectionEnergy
  exact (Finset.sum_le_sum (fun p hp=>Finset.sum_le_sum_of_subset_of_nonneg h
    (fun q hq _=>positiveWeight_nonneg hd _ _))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h (fun p hP _=>Finset.sum_nonneg fun q hq=>positiveWeight_nonneg hd _ _))

theorem abc_projection_average (n:ℕ){s t A B:ℝ}(hs:0 ≤ s) (hst:s ≤ t) (hA:1 ≤ A) (hB:0 ≤ B)
    (P:Finset GridPoint) (hP:pointNC (delta n) t B P) (hD:∀p∈P,∀q∈P,gridDist (delta n) p q≤1)
    {ι:Type*}(S:Finset ι) (a:ι→ℝ) (hS:abcSlopeNC (delta n) s A S a) (ha:∀i∈S,|a i|≤1):
    ∑i∈S,abcProjectionEnergy (delta n) s P (a i) ≤
      (((n+1:ℝ)^2)*A*B*32^s)*(P.card:ℝ)^2*S.card:=by
  unfold abcProjectionEnergy
  rw [Finset.sum_comm]
  have hEq:(∑p∈P,∑i∈S,∑q∈P,positiveWeight (delta n) s (projectedDist (delta n) (a i) p q))=
      ∑p∈P,∑q∈P,∑i∈S,positiveWeight (delta n) s (projectedDist (delta n) (a i) p q):=by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_comm]
  rw [hEq]
  let F:=((n+1:ℝ)*A*16^s)*S.card
  have hF:0 ≤ F:=by dsimp[F];positivity
  calc
    _ ≤ ∑p∈P,∑q∈P,F*positiveWeight (delta n) s (gridDist (delta n) p q):=
      Finset.sum_le_sum (fun p hp=>Finset.sum_le_sum (fun q hq=>abc_projection_pair_energy n hs hA p q (hD p hp q hq) S a hS ha))
    _ = ∑p∈P,F*(∑q∈P,positiveWeight (delta n) s (gridDist (delta n) p q)):=by simp [Finset.mul_sum]
    _ ≤ ∑p∈P,F*((n+1:ℝ)*B*2^s*P.card):=Finset.sum_le_sum (fun p hp=>
      mul_le_mul_of_nonneg_left (actual_dyadic_energy_row P (gridDist (delta n) p) n hs hst hB (hD p hp) (hP p)) hF)
    _ = _:=by
      simp only [Finset.sum_const,nsmul_eq_mul,F]
      rw [show (32:ℝ)^s=16^s*2^s by rw [←Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) (by norm_num : (0:ℝ) ≤ 2)];norm_num]
      ring

theorem abcProjection_same_bin {d:ℝ}(hd:0 < d) (a:ℝ) (p q:GridPoint)
    (h:R532.spFloor d (project d a p)=R532.spFloor d (project d a q)):
    projectedDist d a p q≤d:=by
  have hp:=R532.spFloor_error hd (project d a p)
  have hq:=R532.spFloor_error hd (project d a q)
  rw [h] at hp
  exact abs_le.mpr ⟨by linarith [hp.1,hq.2],by linarith [hp.2,hq.1]⟩

/-- Actual energy controls the true number of occupied projection cells.
No uniform fiber bound is assumed, and no projection injectivity is needed. -/
theorem abcProjection_energy_entropy {d s:ℝ}(hd:0 < d) (hs:0 ≤ s)
    (Q:Finset GridPoint) (a:ℝ):
    (Q.card:ℝ)^2≤R532.spN d (Q.image (project d a))*d^s*abcProjectionEnergy d s Q a:=by
  let f:=R532.spFloor d ∘ project d a
  let J:=Q.image f
  let m:ℤ→ℝ:=fun j=>(Q.filter (fun p=>f p=j)).card
  have hJ:R532.spN d (Q.image (project d a))=J.card:=by
    unfold R532.spN R532.spGrid J f
    rw [Finset.image_image]
  have hCount:(Q.card:ℝ)=∑j∈J,m j:=by
    rw [Finset.card_eq_sum_card_image f Q,Nat.cast_sum]
  have hCS:(Q.card:ℝ)^2≤(J.card:ℝ)*(∑j∈J,(m j)^2):=by
    rw [hCount]
    exact sq_sum_le_card_mul_sum_sq
  have hRow:∀p∈Q,m (f p)≤d^s*∑q∈Q,positiveWeight d s (projectedDist d a p q):=by
    intro p hp
    let F:=Q.filter (fun q=>f q=f p)
    have hSame:∀q∈F,positiveWeight d s (projectedDist d a p q)=d^(-s):=by
      intro q hq
      have h:projectedDist d a p q≤d:=abcProjection_same_bin hd a p q (Finset.mem_filter.mp hq).2.symm
      unfold positiveWeight
      rw [max_eq_left h]
    have hS:∑q∈F,positiveWeight d s (projectedDist d a p q)=(F.card:ℝ)*d^(-s):=by
      rw [Finset.sum_congr rfl hSame,Finset.sum_const,nsmul_eq_mul]
    have hSub:=Finset.sum_le_sum_of_subset_of_nonneg (show F ⊆ Q from Finset.filter_subset _ Q)
      (fun q hq _=>positiveWeight_nonneg hd s (projectedDist d a p q))
    rw [hS] at hSub
    have H:=mul_le_mul_of_nonneg_left hSub (Real.rpow_nonneg hd.le s)
    change (F.card:ℝ)≤_
    refine le_trans ?_ H
    rw [show d^s*((F.card:ℝ)*d^(-s))=(F.card:ℝ)*(d^s*d^(-s)) by ring,←Real.rpow_add hd,add_neg_cancel,Real.rpow_zero,mul_one]
  have hSum:(∑j∈J,m j^2)=∑p∈Q,m (f p):=by
    rw [←Finset.sum_fiberwise_of_maps_to (fun p hp=>Finset.mem_image_of_mem f hp)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show (∑p∈Q.filter (fun p=>f p=j),m (f p))=∑p∈Q.filter (fun p=>f p=j),m j by
      apply Finset.sum_congr rfl;intro p hp;rw [(Finset.mem_filter.mp hp).2],Finset.sum_const,nsmul_eq_mul]
    dsimp[m]
    ring
  have hE:(∑j∈J,m j^2)≤d^s*abcProjectionEnergy d s Q a:=by
    rw [hSum,abcProjectionEnergy,Finset.mul_sum]
    exact Finset.sum_le_sum hRow
  rw [hJ]
  exact hCS.trans ((mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)).trans_eq (by ring))

/-- Arbitrarily small exceptional fraction of actual directions, uniformly
over every large subset of the same physical point set. -/
theorem abc_projection_robust (n:ℕ){s t A B κ:ℝ}(hs:0 ≤ s) (hst:s ≤ t) (hA:1 ≤ A) (hB:0 ≤ B)
    (hκ:0 < κ) (P:Finset GridPoint) (hP:pointNC (delta n) t B P) (hD:∀p∈P,∀q∈P,gridDist (delta n) p q≤1)
    {ι:Type*}(S:Finset ι) (a:ι→ℝ) (hS:abcSlopeNC (delta n) s A S a) (ha:∀i∈S,|a i|≤1):
    ∃G⊆S,((S\G).card:ℝ)≤κ*S.card∧
      ∀i∈G,∀Q⊆P,(Q.card:ℝ)^2≤
        R532.spN (delta n) (Q.image (project (delta n) (a i)))*(delta n)^s*
          ((((n+1:ℝ)^2)*A*B*32^s)*(P.card:ℝ)^2/κ):=by
  let E:=(((n+1:ℝ)^2)*A*B*32^s)*(P.card:ℝ)^2
  let G:=S.filter (fun i=>abcProjectionEnergy (delta n) s P (a i)≤E/κ)
  let F:=S\G
  have hE:0 ≤ E:=by dsimp[E];positivity
  have hAv:=abc_projection_average n hs hst hA hB P hP hD S a hS ha
  have hF:(F.card:ℝ)≤κ*S.card:=by
    by_cases h0:E=0
    · have H:∀i∈S,abcProjectionEnergy (delta n) s P (a i)=0:=by
        intro i hi
        have H':abcProjectionEnergy (delta n) s P (a i)≤∑i∈S,abcProjectionEnergy (delta n) s P (a i):=
          Finset.single_le_sum (fun j hj=>abcProjectionEnergy_nonneg (delta_pos n) s P (a j)) hi
        change _ ≤ E*S.card at hAv
        exact le_antisymm (H'.trans (by simpa [h0] using hAv)) (abcProjectionEnergy_nonneg (delta_pos n) s P (a i))
      have hG:G=S:=by
        ext i; simp only [G,Finset.mem_filter];exact ⟨And.left,fun hi=>⟨hi,by rw [H i hi,h0,zero_div]⟩⟩
      simp [F,hG]
      positivity
    · have hE':0 < E:=lt_of_le_of_ne hE (Ne.symm h0)
      by_cases hFn:F.Nonempty
      · have hSum:∑i∈F,E/κ<∑i∈F,abcProjectionEnergy (delta n) s P (a i):=
          Finset.sum_lt_sum_of_nonempty hFn (fun i hi=>lt_of_not_ge (fun h=> (Finset.mem_sdiff.mp hi).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩)))
        have hBnd:∑i∈F,abcProjectionEnergy (delta n) s P (a i)≤E*S.card:=
          (Finset.sum_le_sum_of_subset_of_nonneg (show F ⊆ S from Finset.sdiff_subset) (fun i hi _=>abcProjectionEnergy_nonneg (delta_pos n) s P (a i))).trans hAv
        simp only [Finset.sum_const,nsmul_eq_mul] at hSum
        apply (mul_le_mul_iff_of_pos_right (div_pos hE' hκ)).mp
        exact (hSum.trans_le hBnd).le.trans_eq (by field_simp [hκ.ne'])
      · simp [Finset.not_nonempty_iff_eq_empty.mp hFn]
        positivity
  refine ⟨G,Finset.filter_subset _ _,hF,?_⟩
  intro i hi Q hQ
  have hLo:=abcProjection_energy_entropy (delta_pos n) hs Q (a i)
  have hUp:= (abcProjectionEnergy_mono (delta_pos n) s hQ (a i)).trans (Finset.mem_filter.mp hi).2
  exact hLo.trans (mul_le_mul_of_nonneg_left hUp (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (delta_pos n).le _)))

end
end R532.OS29
