module
public import R532.OS29.BranchProfileBridge

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem branch_coarse_ball {n m:ℕ}{p z:GridPoint}{r:ℝ}(hr:r≤delta n)
    (h:gridDist (delta (n+m)) p z≤r):
    gridDist (delta n) (coarseLabel m p) (coarseLabel m z)≤2*delta n:=by
  have hp:=offsets_general n m p
  have hz:=offsets_general n m z
  obtain ⟨hX,hY⟩:=max_le_iff.mp h
  have hx:=abs_le.mp hX
  have hy:=abs_le.mp hY
  unfold gridDist
  exact max_le (abs_le.mpr ⟨by linarith [hp.1,hp.2.1,hz.1,hz.2.1,hx.1,hx.2],by linarith [hp.1,hp.2.1,hz.1,hz.2.1,hx.1,hx.2]⟩)
    (abs_le.mpr ⟨by linarith [hp.2.2.1,hp.2.2.2,hz.2.2.1,hz.2.2.2,hy.1,hy.2],by linarith [hp.2.2.1,hp.2.2.2,hz.2.2.1,hz.2.2.2,hy.1,hy.2]⟩)

theorem branch_small_ball_ancestors {n m:ℕ}(P:Finset GridPoint)(p:GridPoint){r:ℝ}(hr:r≤delta n):
    (((P.filter (fun z=>gridDist (delta (n+m)) p z≤r)).image (coarseLabel m)).card:ℝ)≤25:=by
  let Q:=(P.filter (fun z=>gridDist (delta (n+m)) p z≤r)).image (coarseLabel m)
  let X:=Q.image Prod.fst
  let Y:=Q.image Prod.snd
  have hX:(X.card:ℝ)≤5:=by
    have h:=integer_interval_count (delta n) (delta_pos n) (gridX (delta n) (coarseLabel m p)) (2*delta n) (by positivity [(delta_pos n)]) X (by
      intro x hx
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hq
      have h:=branch_coarse_ball hr (Finset.mem_filter.mp hz).2
      change |gridX (delta n) (coarseLabel m z)-gridX (delta n) (coarseLabel m p)|≤_; rw [abs_sub_comm]; exact (max_le_iff.mp h).1)
    have he:2*(2*delta n)/delta n+1=5:=by field_simp [(delta_pos n).ne'] <;> norm_num
    exact h.trans_eq he
  have hY:(Y.card:ℝ)≤5:=by
    have h:=integer_interval_count (delta n) (delta_pos n) (gridY (delta n) (coarseLabel m p)) (2*delta n) (by positivity [(delta_pos n)]) Y (by
      intro y hy
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hq
      have h:=branch_coarse_ball hr (Finset.mem_filter.mp hz).2
      change |gridY (delta n) (coarseLabel m z)-gridY (delta n) (coarseLabel m p)|≤_; rw [abs_sub_comm]; exact (max_le_iff.mp h).2)
    have he:2*(2*delta n)/delta n+1=5:=by field_simp [(delta_pos n).ne'] <;> norm_num
    exact h.trans_eq he
  have hsub:Q⊆X.product Y:=fun q hq=>Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq,Finset.mem_image_of_mem _ hq⟩
  calc
    (Q.card:ℝ) ≤ ((X.product Y).card:ℝ):=by exact_mod_cast Finset.card_le_card hsub
    _ = (X.card:ℝ)*Y.card:=by change ((#(X ×ˢ Y)):ℝ)=_; rw [Finset.card_product,Nat.cast_mul]
    _ ≤ _:=by nlinarith [mul_le_mul hX hY (Nat.cast_nonneg Y.card) (by norm_num : 0≤(5:ℝ))]

theorem branch_small_ball_mass {n m:ℕ}(P:Finset GridPoint)(p:GridPoint){r F:ℝ}(hF:0≤F)(hr:r≤delta n)
    (h:∀q∈P.image (coarseLabel m),((pointFiber m P q).card:ℝ)≤F):
    ((P.filter (fun z=>gridDist (delta (n+m)) p z≤r)).card:ℝ)≤25*F:=by
  let Q:=P.filter (fun z=>gridDist (delta (n+m)) p z≤r)
  have hBound:((Q.image (coarseLabel m)).card:ℝ)≤25:=branch_small_ball_ancestors P p hr
  rw [←pointFiber_card_sum m Q]
  calc
    _ ≤ ∑q∈Q.image (coarseLabel m),F:=Finset.sum_le_sum fun q hq=>
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) :
        ((pointFiber m Q q).card:ℝ)≤(pointFiber m P q).card).trans
        (h q (Finset.image_subset_image (Finset.filter_subset _ _) hq))
    _ = ((Q.image (coarseLabel m)).card:ℝ)*F:=by simp [nsmul_eq_mul]
    _ ≤ _:=mul_le_mul_of_nonneg_right hBound hF

theorem branch_discrete_grid_scale {w l:ℕ}{r:ℝ}(hr:delta (w*l)≤r)(hr1:r≤1):
    ∃k≤l,r≤delta (w*k)∧delta (w*k)≤((2:ℝ)^w)*r:=by
  have h:∃k:ℕ,delta (w*k)≤r:=⟨l,hr⟩
  let k:=Nat.find h
  have hk:k≤l:=Nat.find_min' h hr
  have hkR:delta (w*k)≤r:=Nat.find_spec h
  by_cases hk0:k=0
  · have h1:r=1:=by rw [hk0,Nat.mul_zero] at hkR; norm_num [delta] at hkR; linarith
    refine ⟨0,Nat.zero_le _,?_,?_⟩
    · simp [h1,delta]
    · have hpow:1≤(2:ℝ)^w:=one_le_pow₀ (by norm_num)
      simpa [h1,delta] using hpow
  · let j:=k-1
    have hj:j<k:=by omega
    have hR:r<delta (w*j):=lt_of_not_ge (Nat.find_min h hj)
    have he:w*k=w*j+w:=by rw [←Nat.mul_succ]; congr 1; dsimp [j]; omega
    have hEq:delta (w*j)=((2:ℝ)^w)*delta (w*k):=by
      rw [he,delta_add,←delta_inv_base,Real.rpow_neg_one]; field_simp [(delta_pos w).ne']
    exact ⟨j,hj.le.trans hk,hR.le,hEq ▸ mul_le_mul_of_nonneg_left hkR (by positivity)⟩

theorem branch_gridNC_from_dyadic {w l:ℕ}{u A:ℝ}(hu:0≤u)(hu2:u≤2)(hA:1≤A)
    (P:Finset GridPoint)
    (hDyadic:∀k≤l,∀q∈P.image (coarseLabel (w*(l-k))),
      ((pointFiber (w*(l-k)) P q).card:ℝ)≤A*(delta (w*k))^u*P.card):
    pointNC (delta (w*l)) u (25*((2:ℝ)^w)^2*A) P:=by
  intro p r hr
  have hr0:0<r:=(delta_pos _).trans_le hr
  by_cases hr1:r≤1
  · obtain ⟨k,hk,hrD,hDr⟩:=branch_discrete_grid_scale hr hr1
    have he:w*k+w*(l-k)=w*l:=by rw [←Nat.mul_add]; congr 1; omega
    have h:=branch_small_ball_mass (n:=w*k) (m:=w*(l-k)) P p (F:=A*(delta (w*k))^u*P.card)
      (by positivity [Real.rpow_nonneg (delta_pos (w*k)).le u]) hrD (hDyadic k hk)
    rw [he] at h
    have hPower:(delta (w*k))^u≤((2:ℝ)^w)^2*r^u:=by
      calc
        _ ≤ (((2:ℝ)^w)*r)^u:=Real.rpow_le_rpow (delta_pos _).le hDr hu
        _ = (((2:ℝ)^w)^u)*r^u:=Real.mul_rpow (by positivity) hr0.le
        _ ≤ _:=mul_le_mul_of_nonneg_right (by
          have hh:=Real.rpow_le_rpow_of_exponent_le (show 1≤(2:ℝ)^w by exact one_le_pow₀ (by norm_num)) hu2
          simpa using hh) (Real.rpow_nonneg hr0.le _)
    calc
      _ ≤ 25*(A*(delta (w*k))^u*P.card):=h
      _ ≤ 25*(A*(((2:ℝ)^w)^2*r^u)*P.card):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower (by linarith)) (by positivity)) (by norm_num)
      _ = _:=by ring
  · have h1:1≤r^u:=Real.one_le_rpow (le_of_not_ge hr1) hu
    have h2:1≤25*((2:ℝ)^w)^2*A*r^u:=by
      have hW:1≤(2:ℝ)^w:=one_le_pow₀ (by norm_num)
      calc
        (1:ℝ) = 1*1*1*1:=by ring
        _ ≤ _:=by gcongr <;> first | exact hW | exact one_le_pow₀ hW | norm_num
    exact (by exact_mod_cast Finset.card_filter_le _ _ : ((P.filter (fun z=>gridDist (delta (w*l)) p z≤r)).card:ℝ)≤P.card).trans
      (by simpa using mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg P.card))

end
end R532.OS29
