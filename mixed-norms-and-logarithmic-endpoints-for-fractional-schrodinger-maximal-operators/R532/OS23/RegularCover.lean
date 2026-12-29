module
public import R532.OS23.ProjectionGrid

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 3500000

/-- Actual upper descendant count, at every pair of scales, precisely
the scale-invariant regularity in OS23 Definition 4.2(2). -/
def regularCover (n:ℕ)(t K:ℝ)(P:Finset GridPoint):Prop:=
    ∀j≤n,∀k≤n,j ≤ k→∀q:GridPoint,
      ((pointFiber (k-j) (P.image (coarseLabel (n-k))) q).card:ℝ)≤K*(delta (k-j))^(-t)

theorem regular_cover_subset {n:ℕ}{t K:ℝ}{P Q:Finset GridPoint}(hQ:Q⊆P)
    (h:regularCover n t K P):regularCover n t K Q:=by
  intro j hj k hk hjk q
  exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.image_subset_image hQ)) :
    ((pointFiber (k-j) (Q.image (coarseLabel (n-k))) q).card:ℝ)≤
      (pointFiber (k-j) (P.image (coarseLabel (n-k))) q).card).trans (h j hj k hk hjk q)

theorem regular_cover_enlarge {n:ℕ}{t A B:ℝ}{P:Finset GridPoint}(hAB:A ≤ B)(h:regularCover n t A P):
    regularCover n t B P:=fun j hj k hk hjk q=>(h j hj k hk hjk q).trans
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (delta_pos _).le _))

theorem regular_cover_coarse {n d:ℕ}{t K:ℝ}{P:Finset GridPoint}
    (h:regularCover (n+d) t K P):regularCover n t K (P.image (coarseLabel d)):=by
  intro j hj k hk hjk q
  have he:(P.image (coarseLabel d)).image (coarseLabel (n-k))=P.image (coarseLabel (n+d-k)):=by
    rw [Finset.image_image]
    apply congrArg (fun f:GridPoint→GridPoint=>P.image f)
    funext p
    simp only [Function.comp_apply]
    rw [branch_coarse_comp,show d+(n-k)=n+d-k by omega]
  rw [he]
  exact h j (by omega) k (by omega) hjk q

theorem regular_cover_fiber {n j:ℕ}{t K:ℝ}{P:Finset GridPoint}(hj:j ≤ n)(h:regularCover n t K P)
    (q:GridPoint):((pointFiber (n-j) P q).card:ℝ)≤K*(delta (n-j))^(-t):=by
  have hh:=h j hj n le_rfl hj q
  rw [Nat.sub_self] at hh
  have he:coarseLabel 0=id:=by funext p;unfold coarseLabel gridBase;simp
  simpa [he] using hh

theorem regular_cover_ball_absolute {n:ℕ}{t K:ℝ}(ht:0 ≤ t)(ht2:t ≤ 2)(hK:0 ≤ K)
    {P:Finset GridPoint}(h:regularCover n t K P)(p:GridPoint){r:ℝ}(hr:delta n≤r)(hr1:r≤1):
    ((P.filter (fun q=>gridDist (delta n) p q≤r)).card:ℝ)≤100*K*(r/delta n)^t:=by
  obtain ⟨j,hj,hrD,hDr⟩:=branch_discrete_grid_scale (w:=1) (l:=n) (by simpa using hr) hr1
  simp only [one_mul,pow_one] at hrD hDr
  have hh:=branch_small_ball_mass (n:=j) (m:=n-j) P p (F:=K*(delta (n-j))^(-t))
    (by positivity [Real.rpow_nonneg (delta_pos (n-j)).le (-t)]) hrD (fun q _=>regular_cover_fiber hj h q)
  rw [show j+(n-j)=n by omega] at hh
  have he:(delta (n-j))^(-t)=(delta j/delta n)^t:=by
    have hD:delta j/delta n=(delta (n-j))⁻¹:=by
      have hEq:delta n=delta j*delta (n-j):=by rw [←delta_add,show j+(n-j)=n by omega]
      rw [hEq]
      field_simp [(delta_pos j).ne',(delta_pos (n-j)).ne']
    rw [hD,Real.inv_rpow (delta_pos _).le,Real.rpow_neg (delta_pos _).le]
  have hPower:(delta j/delta n)^t≤4*(r/delta n)^t:=by
    have h0:0 ≤ r/delta n:=div_nonneg ((delta_pos n).le.trans hr) (delta_pos n).le
    have hle:delta j/delta n≤2*(r/delta n):=by
      have hh:=div_le_div_of_nonneg_right hDr (delta_pos n).le
      simpa only [mul_div_assoc] using hh
    exact (Real.rpow_le_rpow (div_nonneg (delta_pos j).le (delta_pos n).le) hle ht).trans (by
      rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) h0]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h0 _)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2).trans_eq (by norm_num [Real.rpow_two]))
  rw [he] at hh
  exact hh.trans (by
    calc
      _ ≤ 25*(K*(4*(r/delta n)^t)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPower hK) (by norm_num)
      _ = _:=by ring)

theorem regular_cover_relativeNC {n:ℕ}{t K:ℝ}(ht:0 ≤ t)(ht2:t ≤ 2)(hK:1 ≤ K)
    {P:Finset GridPoint}(hMass:(delta n)^(-t)/K≤P.card)(h:regularCover n t K P):
    pointNC (delta n) t (100*K^2) P:=by
  intro p r hr
  have hr0:0 < r:=(delta_pos _).trans_le hr
  have hKp:0 < K:=by linarith
  by_cases hr1:r≤1
  · have hh:=regular_cover_ball_absolute ht ht2 hKp.le h p hr hr1
    rw [Real.div_rpow hr0.le (delta_pos n).le,div_eq_mul_inv,←Real.rpow_neg (delta_pos n).le] at hh
    have hmp: (delta n)^(-t)≤K*P.card:=by
      have hhmp: (delta n)^(-t)≤P.card*K:=(div_le_iff₀ hKp).mp hMass
      simpa [mul_comm] using hhmp
    calc
      _ ≤ 100*K*(r^t*(delta n)^(-t)):=by simpa [Real.rpow_neg (delta_pos n).le,div_eq_mul_inv] using hh
      _ ≤ 100*K*(r^t*(K*P.card)):=by gcongr
      _ = _:=by ring
  · have hh:1≤100*K^2*r^t:=by
      have h1:1≤r^t:=Real.one_le_rpow (le_of_not_ge hr1) ht
      have h2:1≤K^2*r^t:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) h1
      exact (by norm_num : (1:ℝ)≤100).trans (by simpa [mul_assoc] using le_mul_of_one_le_right (show 0≤(100:ℝ) by norm_num) h2)
    exact (by exact_mod_cast Finset.card_filter_le _ _ : ((P.filter (fun q=>gridDist (delta n) p q≤r)).card:ℝ)≤P.card).trans
      (by simpa using mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg P.card))

end
end R532.OS23
