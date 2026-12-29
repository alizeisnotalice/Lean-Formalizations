module
public import R532.OS29.BranchWeakMultiples

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def padLabel (d:ℕ)(p:GridPoint):GridPoint:=(p.1*gridBase d,p.2*gridBase d)

theorem padLabel_injective (d:ℕ):Function.Injective (padLabel d):=by
  intro p q h
  apply Prod.ext
  · have hh:=congrArg Prod.fst h
    exact (mul_right_cancel₀ (gridBase_pos d).ne' hh)
  · have hh:=congrArg Prod.snd h
    exact (mul_right_cancel₀ (gridBase_pos d).ne' hh)

theorem padLabel_x (n d:ℕ)(p:GridPoint):gridX (delta (n+d)) (padLabel d p)=gridX (delta n) p:=by
  unfold gridX padLabel
  push_cast
  rw [mul_comm (p.1:ℝ),←mul_assoc,delta_mul_subscale_base]

theorem padLabel_y (n d:ℕ)(p:GridPoint):gridY (delta (n+d)) (padLabel d p)=gridY (delta n) p:=by
  unfold gridY padLabel
  push_cast
  rw [mul_comm (p.2:ℝ),←mul_assoc,delta_mul_subscale_base]

theorem padLabel_dist (n d:ℕ)(p q:GridPoint):gridDist (delta (n+d)) (padLabel d p) (padLabel d q)=gridDist (delta n) p q:=by
  simp only [gridDist,padLabel_x,padLabel_y]

theorem padLabel_box {n d:ℕ}{p:GridPoint}(hp:inBox n p):inBox (n+d) (padLabel d p):=by
  obtain ⟨h1,h2,h3,h4⟩:=hp
  unfold padLabel inBox
  simp only [gridBase_add]
  exact ⟨mul_nonneg h1 (gridBase_pos d).le,mul_lt_mul_of_pos_right h2 (gridBase_pos d),
    mul_nonneg h3 (gridBase_pos d).le,mul_lt_mul_of_pos_right h4 (gridBase_pos d)⟩

theorem padLabel_card (d:ℕ)(P:Finset GridPoint): (P.image (padLabel d)).card=P.card:=Finset.card_image_of_injective _ (padLabel_injective d)

theorem pad_radius_bound {n d w:ℕ}(hd:d ≤ w){r:ℝ}(hr:delta (n+d) ≤ r):
    max (delta n) r ≤ (2:ℝ)^w*r:=by
  have h:=mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (2:ℝ)^d)
  have hh:delta n ≤ (2:ℝ)^d*r:=by rw [←gridBase_real,delta_mul_subscale_base,gridBase_real] at h;simpa only [mul_comm] using h
  have hp:(2:ℝ)^d ≤ (2:ℝ)^w:=pow_growth (by norm_num) hd
  have hr0:0 ≤ r:=(delta_pos _).le.trans hr
  exact max_le (hh.trans (mul_le_mul_of_nonneg_right hp hr0)) (le_mul_of_one_le_left hr0 (one_le_pow₀ (by norm_num)))

theorem pad_rpow_bound {r q:ℝ}{w:ℕ}{s:ℝ}(hr:0 ≤ r)(hq:0 ≤ q)(hqle:q ≤ (2:ℝ)^w*r)
    (hs:0 ≤ s)(hs2:s ≤ 2):
    q^s ≤ (2:ℝ)^(2*w)*r^s:=by
  calc
    _ ≤ ((2:ℝ)^w*r)^s:=Real.rpow_le_rpow hq hqle hs
    _ = (((2:ℝ)^w)^s)*r^s:=Real.mul_rpow (by positivity) hr
    _ ≤ _:=mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hs2).trans_eq (by rw [Real.rpow_two,←pow_mul];congr 1;omega)) (Real.rpow_nonneg hr _)

theorem pad_slopeNC {n d w:ℕ}{s A:ℝ}{T:Finset TubeLabel}(hd:d ≤ w)(hs:0 ≤ s)(hs2:s ≤ 2)
    (hA:0 ≤ A)(h:slopeNC (delta n) s A T):
    slopeNC (delta (n+d)) s ((2:ℝ)^(2*w)*A) (T.image (padLabel d)):=by
  intro u r hr
  let q:=max (delta n) r
  have hsub:(T.image (padLabel d)).filter (fun z=>|gridX (delta (n+d)) z-u|≤r)⊆
      (T.filter (fun z=>|gridX (delta n) z-u|≤q)).image (padLabel d):=by
    intro z hz
    obtain ⟨hz',hz⟩:=Finset.mem_filter.mp hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz'
    rw [padLabel_x] at hz
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hz.trans (le_max_right _ _)⟩,rfl⟩
  have hr0:0 ≤ r:=(delta_pos _).le.trans hr
  have hq0:0 ≤ q:=(delta_pos _).le.trans (le_max_left _ _)
  have hpow:=pad_rpow_bound hr0 hq0 (pad_radius_bound hd hr) hs hs2
  calc
    _ ≤ ((T.filter fun z=>|gridX (delta n) z-u|≤q).card:ℝ):=by exact_mod_cast (Finset.card_le_card hsub).trans_eq (padLabel_card d _)
    _ ≤ A*q^s*T.card:=h u q (le_max_left _ _)
    _ ≤ ((2:ℝ)^(2*w)*A)*r^s*(T.image (padLabel d)).card:=by
      rw [padLabel_card]
      calc
        _ ≤ A*((2:ℝ)^(2*w)*r^s)*T.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA) (by positivity)
        _ = _:=by ring

theorem pad_pointNC {n d w:ℕ}{t A:ℝ}{P:Finset GridPoint}(hd:d ≤ w)(ht:0 ≤ t)(ht2:t ≤ 2)
    (hA:0 ≤ A)(h:pointNC (delta n) t A P):
    pointNC (delta (n+d)) t ((2:ℝ)^(2*(w+1))*A) (P.image (padLabel d)):=by
  intro p r hr
  let F:=(P.image (padLabel d)).filter (fun q=>gridDist (delta (n+d)) p q≤r)
  let q:=2*max (delta n) r
  by_cases hF:F.Nonempty
  · obtain ⟨z,hz⟩:=hF
    obtain ⟨hzP,hzDist⟩:=Finset.mem_filter.mp hz
    obtain ⟨z₀,hz₀,hzeq⟩:=Finset.mem_image.mp hzP
    have hsub:F⊆(P.filter (fun v=>gridDist (delta n) z₀ v≤q)).image (padLabel d):=by
      intro a ha
      obtain ⟨haP,haDist⟩:=Finset.mem_filter.mp ha
      obtain ⟨a₀,ha₀,rfl⟩:=Finset.mem_image.mp haP
      refine Finset.mem_image.mpr ⟨a₀,Finset.mem_filter.mpr ⟨ha₀,?_⟩,rfl⟩
      rw [←padLabel_dist n d,hzeq]
      have hh:=gridDist_triangle (delta (n+d)) z p (padLabel d a₀)
      rw [gridDist_symm _ z p] at hh
      exact hh.trans (by dsimp [q]; linarith [le_max_right (delta n) r])
    have hr0:0 ≤ r:=(delta_pos _).le.trans hr
    have hq0:0 ≤ q:=by dsimp [q]; positivity [le_max_left (delta n) r,delta_pos n]
    have hq1:delta n ≤ q:=by dsimp [q];linarith [le_max_left (delta n) r,delta_pos n]
    have hqle:q ≤ (2:ℝ)^(w+1)*r:=by
      rw [pow_succ]
      dsimp [q]
      calc
        _ ≤ 2*((2:ℝ)^w*r):=mul_le_mul_of_nonneg_left (pad_radius_bound hd hr) (by norm_num)
        _ = _:=by ring
    have hpow:=pad_rpow_bound hr0 hq0 hqle ht ht2
    change (F.card:ℝ) ≤ _
    calc
      _ ≤ ((P.filter fun v=>gridDist (delta n) z₀ v≤q).card:ℝ):=by exact_mod_cast (Finset.card_le_card hsub).trans_eq (padLabel_card d _)
      _ ≤ A*q^t*P.card:=h z₀ q hq1
      _ ≤ ((2:ℝ)^(2*(w+1))*A)*r^t*(P.image (padLabel d)).card:=by
        rw [padLabel_card]
        calc
          _ ≤ A*((2:ℝ)^(2*(w+1))*r^t)*P.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA) (by positivity)
          _ = _:=by ring
  · change (F.card:ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA) (Real.rpow_nonneg ((delta_pos _).le.trans hr) _)) (by positivity)

def NiceConfig.padDepth {n d w M:ℕ}{s A C:ℝ}(hd:d ≤ w)(hs:0 ≤ s)(hs2:s ≤ 2)(hA:0 ≤ A)(hC:0 ≤ C)
    (D:NiceConfig n s A C M):NiceConfig (n+d) s ((2:ℝ)^(2*(w+1))*A) (C*(2:ℝ)^w) M where
  P:=D.P.image (padLabel d)
  U:=D.U.image (padLabel d)
  rows:=fun p=>(D.rows (coarseLabel d p)).image (padLabel d)
  P_pos:=D.P_pos.image _
  P_box:=by intro p hp; obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp;exact padLabel_box (D.P_box a ha)
  row_sub:=by
    intro p hp
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    have he:coarseLabel d (padLabel d a)=a:=by
      unfold coarseLabel padLabel
      simp [Int.mul_ediv_cancel _ (gridBase_pos d).ne']
    rw [he]
    exact Finset.image_subset_image (D.row_sub a ha)
  row_card:=by
    intro p hp
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    have he:coarseLabel d (padLabel d a)=a:=by unfold coarseLabel padLabel;simp [Int.mul_ediv_cancel _ (gridBase_pos d).ne']
    rw [he,padLabel_card,D.row_card a ha]
  row_nc:=by
    intro p hp
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    have he:coarseLabel d (padLabel d a)=a:=by unfold coarseLabel padLabel;simp [Int.mul_ediv_cancel _ (gridBase_pos d).ne']
    rw [he]
    exact slopeNC_enlarge (delta_pos _) (mul_le_mul_of_nonneg_right (pow_growth (by norm_num) (show 2*w≤2*(w+1) by omega)) hA) (pad_slopeNC hd hs hs2 hA (D.row_nc a ha))
  row_inc:=by
    intro p hp T hT
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    have he:coarseLabel d (padLabel d a)=a:=by unfold coarseLabel padLabel;simp [Int.mul_ediv_cancel _ (gridBase_pos d).ne']
    rw [he] at hT
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hT
    obtain ⟨h1,h2⟩:=D.row_inc a ha b hb
    unfold incidence at h1 ⊢
    simp only [padLabel_x,padLabel_y]
    refine ⟨h1.trans ?_,h2⟩
    have hh:delta n ≤ (2:ℝ)^w*delta (n+d):=(le_max_left _ _).trans (pad_radius_bound hd le_rfl)
    calc
      _ ≤ C*((2:ℝ)^w*delta (n+d)):=mul_le_mul_of_nonneg_left hh hC
      _ = _:=by ring

end
end R532.OS29
