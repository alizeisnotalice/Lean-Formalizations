module
public import R532.OS23.DirectionContact

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

def horizontalGrid (P:Finset GridPoint):Prop:=∀p∈P,p.2=0

def physicalDirections (n:ℕ)(P:Finset GridPoint):Finset ℝ:=P.image (gridX (delta n))

theorem horizontal_grid_inj {n:ℕ}{P:Finset GridPoint}(h:horizontalGrid P):
    Set.InjOn (gridX (delta n)) (↑P:Set GridPoint):=by
  intro p hp q hq he
  apply Prod.ext
  · have hxy:(p.1:ℝ)=(q.1:ℝ):=mul_left_cancel₀ (delta_pos n).ne' he;exact_mod_cast hxy
  · exact (h p hp).trans (h q hq).symm

theorem physicalDirections_card {n:ℕ}{P:Finset GridPoint}(h:horizontalGrid P):
    (physicalDirections n P).card=P.card:=Finset.card_image_of_injOn (horizontal_grid_inj h)

theorem horizontal_grid_coarse {P:Finset GridPoint}(h:horizontalGrid P)(d:ℕ):
    horizontalGrid (P.image (coarseLabel d)):=by
  intro p hp
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
  unfold coarseLabel
  simp [h q hq]

theorem horizontal_grid_local {P:Finset GridPoint}(h:horizontalGrid P)(d:ℕ):
    horizontalGrid (P.image (localLabel d)):=by
  intro p hp
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
  unfold localLabel
  simp [h q hq]

theorem horizontal_pointNC_of_line {n:ℕ}{s A:ℝ}{P:Finset GridPoint}(hP:horizontalGrid P)
    (h:lineNC (delta n) s A (physicalDirections n P)):
    pointNC (delta n) s A P:=by
  intro p r hr
  let Q:=P.filter (fun q=>gridDist (delta n) p q ≤ r)
  have hQ:horizontalGrid Q:=fun q hq=>hP q (Finset.mem_filter.mp hq).1
  have hsub:physicalDirections n Q⊆(physicalDirections n P).filter (fun x=>|x-gridX (delta n) p|≤r):=by
    intro x hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hqP,hqDist⟩:=Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hqP,by rw [abs_sub_comm];exact (max_le_iff.mp hqDist).1⟩
  change (Q.card:ℝ) ≤ _
  rw [←physicalDirections_card (n:=n) hQ,←physicalDirections_card (n:=n) hP]
  exact (by exact_mod_cast Finset.card_le_card hsub : ((physicalDirections n Q).card:ℝ)≤
    ((physicalDirections n P).filter (fun x=>|x-gridX (delta n) p|≤r)).card).trans (h _ r hr)

theorem horizontal_lineNC_of_point {n:ℕ}{s A:ℝ}{P:Finset GridPoint}(hP:horizontalGrid P)
    (hs:0 ≤ s)(hs1:s ≤ 1)(hA:0 ≤ A)(h:pointNC (delta n) s A P):
    lineNC (delta n) s (2*A) (physicalDirections n P):=by
  intro z r hr
  let B:=(physicalDirections n P).filter (fun x=>|x-z|≤r)
  have hr0:0 < r:=(delta_pos n).trans_le hr
  by_cases hB:B.Nonempty
  · obtain ⟨x,hx⟩:=hB
    obtain ⟨hxP,hxz⟩:=Finset.mem_filter.mp hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hxP
    let Q:=P.filter (fun q=>gridDist (delta n) p q ≤ 2*r)
    have hsub:B⊆physicalDirections n Q:=by
      intro y hy
      obtain ⟨hyP,hyz⟩:=Finset.mem_filter.mp hy
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hyP
      refine Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,?_⟩,rfl⟩
      unfold gridDist gridY
      rw [hP p hp,hP q hq]
      simp only [Int.cast_zero,mul_zero,sub_zero,abs_zero,max_le_iff]
      refine ⟨?_,by positivity⟩
      have hh:=abs_sub_le (gridX (delta n) p) z (gridX (delta n) q)
      rw [abs_sub_comm z (gridX (delta n) q)] at hh
      linarith
    have hR:delta n ≤ 2*r:=by linarith
    have hQ:=h p (2*r) hR
    have hpow:(2*r)^s ≤ 2*r^s:=by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hr0.le]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1).trans_eq (by simp)) (Real.rpow_nonneg hr0.le _)
    change (B.card:ℝ) ≤ _
    rw [physicalDirections_card hP]
    calc
      _ ≤ ((physicalDirections n Q).card:ℝ):=by exact_mod_cast Finset.card_le_card hsub
      _ ≤ (Q.card:ℝ):=by exact_mod_cast Finset.card_image_le
      _ ≤ A*(2*r)^s*P.card:=hQ
      _ ≤ _:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA) (by positivity)).trans_eq (by ring)
  · change (B.card:ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hB,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr0.le _)) (by positivity)

theorem direction_uniform_coarseNC {n d:ℕ}{s A:ℝ}{P:Finset GridPoint}(hd:d ≤ n)(hP:horizontalGrid P)
    (hs:0 ≤ s)(hs1:s ≤ 1)(hA:0 ≤ A)(hU:branchUniformAt P (n-d))
    (h:lineNC (delta n) s A (physicalDirections n P)):
    lineNC (delta d) s (2*A) (physicalDirections d (P.image (coarseLabel (n-d)))):=by
  obtain ⟨b,hb,hbU⟩:=hU
  have hbp:0 < (b:ℝ):=by exact_mod_cast hb
  let S:=P.image (coarseLabel (n-d))
  let E:=physicalDirections d S
  intro z r hr
  let Q:=S.filter (fun q=>|gridX (delta d) q-z|≤r)
  let V:=branchLift (n-d) P Q
  have hQS:Q⊆S:=Finset.filter_subset _ _
  have hVimg:V.image (coarseLabel (n-d))=Q:=branch_lift_image hQS
  have hVU:∀q∈V.image (coarseLabel (n-d)),(pointFiber (n-d) V q).card=b:=by
    intro q hq
    rw [branch_lift_fiber le_rfl hq]
    exact hbU q (hQS (by rwa [←hVimg]))
  have hVcard:V.card=Q.card*b:=by rw [branch_uniform_card hVU,hVimg]
  have hPcard:P.card=S.card*b:=branch_uniform_card hbU
  have hSub:physicalDirections n V⊆(physicalDirections n P).filter (fun x=>|x-z|≤2*r):=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hpP,hpq⟩:=Finset.mem_filter.mp hp
    have hh:|gridX (delta d) (coarseLabel (n-d) p)-z|≤r:=(Finset.mem_filter.mp hpq).2
    have hOff:=offsets_general d (n-d) p
    rw [show d+(n-d)=n by omega] at hOff
    have hOff':|gridX (delta n) p-gridX (delta d) (coarseLabel (n-d) p)|≤delta d:=by rw [abs_of_nonneg hOff.1];exact hOff.2.1.le
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,(abs_sub_le _ _ _).trans (by linarith [hOff',hh])⟩
  have hE:(E.filter (fun x=>|x-z|≤r))=physicalDirections d Q:=by
    ext x
    simp only [E,Q,physicalDirections,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hh⟩;exact ⟨p,⟨hp,hh⟩,rfl⟩
    · rintro ⟨p,⟨hp,hh⟩,rfl⟩;exact ⟨⟨p,hp,rfl⟩,hh⟩
  have hqd:horizontalGrid Q:=fun q hq=>horizontal_grid_coarse hP (n-d) q (hQS hq)
  have hVd:horizontalGrid V:=fun p hp=>hP p (Finset.mem_filter.mp hp).1
  have hδND:delta n ≤ delta d:=by rw [←show d+(n-d)=n by omega];exact delta_add_le_left d (n-d)
  have hr0:0 < r:=(delta_pos d).trans_le hr
  have hRR:delta n ≤ 2*r:=by linarith
  have hBound:((V.card:ℝ)) ≤ A*(2*r)^s*P.card:=by
    rw [←physicalDirections_card (n:=n) hVd,←physicalDirections_card (n:=n) hP]
    exact (by exact_mod_cast Finset.card_le_card hSub : ((physicalDirections n V).card:ℝ)≤
      ((physicalDirections n P).filter (fun x=>|x-z|≤2*r)).card).trans (h z (2*r) hRR)
  rw [hVcard,hPcard,Nat.cast_mul,Nat.cast_mul] at hBound
  have hQBound:(Q.card:ℝ) ≤ A*(2*r)^s*S.card:=by
    apply (mul_le_mul_iff_right₀ hbp).mp
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hBound
  have hPow:(2*r)^s ≤ 2*r^s:=by
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hr0.le]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1).trans_eq (by simp)) (Real.rpow_nonneg hr0.le _)
  change ((E.filter (fun x=>|x-z|≤r)).card:ℝ) ≤ _
  rw [hE,physicalDirections_card hqd,physicalDirections_card (horizontal_grid_coarse hP (n-d))]
  exact hQBound.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hA) (by positivity)).trans_eq (by ring))

theorem uniform_coarse_dense {P Q:Finset GridPoint}{d:ℕ}{c:ℝ}(hc:0 ≤ c)(hQ:Q⊆P)(hMass:c*P.card ≤ Q.card)
    (hU:branchUniformAt P d):
    c*(P.image (coarseLabel d)).card ≤ ((Q.image (coarseLabel d)).card:ℝ):=by
  obtain ⟨b,hbp,hbU⟩:=hU
  have hbR:0 < (b:ℝ):=by exact_mod_cast hbp
  have hP:=branch_uniform_card hbU
  have hQcount:(Q.card:ℝ) ≤ ((Q.image (coarseLabel d)).card:ℝ)*b:=by
    rw [←pointFiber_card_sum d Q]
    calc
      _ ≤ ∑q∈Q.image (coarseLabel d),(b:ℝ):=Finset.sum_le_sum fun q hq=>by
        have hb:=hbU q (Finset.image_subset_image hQ hq)
        rw [←hb]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hQ)
      _ = _:=by simp [nsmul_eq_mul]
  rw [hP,Nat.cast_mul] at hMass
  apply (mul_le_mul_iff_right₀ hbR).mp
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hMass.trans hQcount

end
end R532.OS23
