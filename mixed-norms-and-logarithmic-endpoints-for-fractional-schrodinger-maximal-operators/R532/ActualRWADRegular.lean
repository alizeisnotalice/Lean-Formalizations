module
public import R532.ActualRWCor47Literal

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Literal lower AD regularity on the actual physical point union,
not a lower estimate on every arbitrary grid square. -/
def rwADLower (P:Finset (ℤ×ℤ))(δ t C:ℝ):Prop:=
  ∀z∈rwCellUnion P δ,∀r:ℝ,δ≤ r→ r≤1→
    C⁻¹*r^t*P.card≤((rwMeetingCells P δ r z).card:ℝ)

def rwOSRegular (P:Finset (ℤ×ℤ))(N:ℕ)(t C:ℝ):Prop:=
  ∀r R:ℕ,R≤ r→ r≤ N→∀q:ℤ×ℤ,
    (((P.filter (fun p=> rwParent (2^(N-R)) p= q)).image (rwParent (2^(N-r)))).card:ℝ)≤
      C*(rwScale 2 R/rwScale 2 r)^t

/-- The genuine geometric RW Definition 1.4 → Orponen–Shmerkin
dyadic regularity crosswalk. The lower AD estimates are on balls
centered on actual point cells, not incorrectly on single cubes:
their bounded overlap (81) is proved by physical grid counting. -/
theorem rwAD_to_OS_regular (N:ℕ){t C:ℝ}(ht0:0≤ t)(ht2:t≤2)(hC:1≤ C)
    (P:Finset (ℤ×ℤ))(hP:P.Nonempty)(hUpper:rwBallDensity P (rwScale 2 N) t C)
    (hLower:rwADLower P (rwScale 2 N) t C):rwOSRegular P N t (729*C^2):= by
  intro r R hR hr q
  let δ:= rwScale 2 N
  let w:= rwScale 2 r
  let W:= rwScale 2 R
  let V:=2^(N-r)
  let U:=2^(N-R)
  let P₀:= P.filter (fun p=> rwParent U p= q)
  let Q:= P₀.image (rwParent V)
  have hδ:0<δ:= rwScale_pos (by norm_num) N
  have hw:0< w:= rwScale_pos (by norm_num) r
  have hW:0< W:= rwScale_pos (by norm_num) R
  have hδw:δ≤ w:= rwScale_decreasing hr
  have hwW:w≤ W:= rwScale_decreasing hR
  have hw1:w≤1:= rwScale_le_one (by norm_num) r
  have hEq:(V:ℝ)*δ= w:= rwScale_two_coarse_factor hr
  have hEq':(U:ℝ)*δ= W:= rwScale_two_coarse_factor (hR.trans hr)
  have hV:0< V:= by dsimp[V];positivity
  have hU:0< U:= by dsimp[U];positivity
  have hC0:0< C:= zero_lt_one.trans_le hC
  have hP0:0<(P.card:ℝ):= by exact_mod_cast Finset.card_pos.mpr hP
  have hChoose:∀a∈Q,∃p∈P₀,rwParent V p= a:= fun a ha=> Finset.mem_image.mp ha
  choose p hp hpEq using hChoose
  let z(a:ℤ×ℤ):ℂ:= if ha:a∈Q then rwComplexPoint (rwCellCorner δ (p a ha)) else 0
  let F(a:ℤ×ℤ):Finset (ℤ×ℤ):= rwMeetingCells P δ w (z a)
  let x:= rwComplexPoint (rwCellCorner W q)
  let X:= rwMeetingCells P δ (3*W) x
  have hzQ(a:ℤ×ℤ)(ha:a∈Q):z a∈rwComplexPoint '' rwCell w a:= by
    dsimp[z];rw [dif_pos ha]
    refine Set.mem_image_of_mem _ ?_
    have H:=rwCell_parent hδ hV (p a ha) (rwCell_lower_mem hδ (p a ha))
    rwa [hEq,hpEq a ha] at H
  have hzR(a:ℤ×ℤ)(ha:a∈Q):z a∈rwComplexPoint '' rwCell W q:= by
    dsimp[z];rw [dif_pos ha]
    refine Set.mem_image_of_mem _ ?_
    rw [←(Finset.mem_filter.mp (hp a ha)).2,←hEq']
    exact rwCell_parent hδ hU _ (rwCell_lower_mem hδ _)
  have hzP(a:ℤ×ℤ)(ha:a∈Q):z a∈rwCellUnion P δ:= by
    dsimp[z,rwCellUnion];rw [dif_pos ha]
    exact mem_iUnion.mpr ⟨p a ha,mem_iUnion.mpr ⟨(Finset.mem_filter.mp (hp a ha)).1,Set.mem_image_of_mem _ (rwCell_lower_mem hδ _)⟩⟩
  have hLow:∀a∈Q,C⁻¹*w^t*P.card≤(F a).card:= fun a ha=> hLower (z a) (hzP a ha) w hδw hw1
  have hSub(a:ℤ×ℤ)(ha:a∈Q):F a⊆X:= by
    intro u hu
    obtain ⟨huP,y,hy,hB⟩:= Finset.mem_filter.mp hu
    obtain ⟨v,hv,he⟩:= hzR a ha
    have hzDist:dist (z a) x<2*W:= by rw [←he];exact rwCell_diameter hW hv (rwCell_lower_mem hW q)
    have hDist:dist y x<3*W:= by
      have H:dist y (z a)< w:= hB
      have H':= dist_triangle y (z a) x
      linarith
    exact Finset.mem_filter.mpr ⟨huP,⟨y,hy,hDist⟩⟩
  have hX:((X.card:ℝ))≤9*C*W^t*P.card:= by
    by_cases h3:3*W≤1
    · have HH:= hUpper x (3*W) (by linarith only [hδw,hwW,hW]) h3
      have hPow:(3:ℝ)^t≤9:= by
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2).trans_eq (by norm_num [Real.rpow_two])
      rw [Real.mul_rpow (by norm_num) hW.le] at HH
      exact HH.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hW.le _)) hC0.le) (Nat.cast_nonneg _)).trans_eq (by ring))
    · have hW1:W≤1:= rwScale_le_one (by norm_num) R
      have hPow:1≤9*C*W^t:= by
        have h₂:= Real.rpow_le_rpow_of_exponent_ge hW hW1 ht2
        rw [Real.rpow_two] at h₂
        have hW3:1/3< W:= by linarith
        have H:1≤9*W^2:= by nlinarith [mul_pos (show 0<3*W-1 by linarith) (show 0<3*W+1 by positivity)]
        have HH:= mul_le_mul_of_nonneg_left h₂ (show 0≤9*C by positivity)
        nlinarith only [H,HH,mul_le_mul_of_nonneg_right hC (show 0≤9*W^2 by positivity)]
      exact (by exact_mod_cast Finset.card_filter_le _ _ : (_:ℝ)≤(P.card:ℝ)).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPow (Nat.cast_nonneg P.card))
  have hOverlap(u:ℤ×ℤ)(hu:u∈X):((Q.filter (fun a=> u∈F a)).card:ℝ)≤81:= by
    have hh:Q.filter (fun a=> u∈F a)⊆rwMeetingCells Q w (3*w) (rwComplexPoint (rwCellCorner δ u)):= by
      intro a ha
      obtain ⟨haQ,huF⟩:= Finset.mem_filter.mp ha
      obtain ⟨_,y,⟨v,hv,rfl⟩,hy⟩:= Finset.mem_filter.mp huF
      have hDist:dist (z a) (rwComplexPoint (rwCellCorner δ u))<3*w:= by
        have hB:dist (rwComplexPoint v) (z a)< w:= hy
        have hVdist:dist (rwComplexPoint v) (rwComplexPoint (rwCellCorner δ u))<2*δ:=rwCell_diameter hδ hv (rwCell_lower_mem hδ u)
        -- explicit triangle in the intended order
        have H:= dist_triangle (z a) (rwComplexPoint v) (rwComplexPoint (rwCellCorner δ u))
        rw [dist_comm (z a) (rwComplexPoint v)] at H
        linarith only [H,hB,hVdist,hδw]
      exact Finset.mem_filter.mpr ⟨haQ,⟨z a,hzQ a haQ,hDist⟩⟩
    have H:= rwGridMeeting_card (r:=3*w) hw 3 (by norm_num) Q (rwComplexPoint (rwCellCorner δ u))
    have H':(Q.filter (fun a=> u∈F a)).card≤81:=(Finset.card_le_card hh).trans (by simpa using H)
    exact_mod_cast H'
  have hDouble:(∑a∈Q,(F a).card:ℝ)≤81*X.card:= by
    calc
      _=∑a∈Q,∑u∈X,if u∈F a then (1:ℝ) else 0:= by
        apply Finset.sum_congr rfl
        intro a ha
        have he:X.filter (fun u=> u∈F a)= F a:= by ext u;simp only [Finset.mem_filter];exact ⟨And.right,fun h=>⟨hSub a ha h,h⟩⟩
        rw [←Finset.sum_filter,he]
        simp
      _=∑u∈X,∑a∈Q,if u∈F a then (1:ℝ) else 0:= Finset.sum_comm
      _=∑u∈X,((Q.filter (fun a=> u∈F a)).card:ℝ):= by simp only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      _≤∑u∈X,81:= Finset.sum_le_sum hOverlap
      _= _:= by simp [nsmul_eq_mul,mul_comm]
  have hTotal:(Q.card:ℝ)*(C⁻¹*w^t*P.card)≤729*C*W^t*P.card:= by
    calc
      _=∑a∈Q,C⁻¹*w^t*P.card:= by simp [nsmul_eq_mul]
      _≤∑a∈Q,((F a).card:ℝ):= Finset.sum_le_sum hLow
      _≤81*X.card:= hDouble
      _≤81*(9*C*W^t*P.card):= mul_le_mul_of_nonneg_left hX (by norm_num)
      _= _:= by ring
  change (Q.card:ℝ)≤729*C^2*(W/w)^t
  apply le_of_mul_le_mul_right _ (show 0< C⁻¹*w^t*P.card by positivity)
  exact hTotal.trans_eq (by rw [Real.div_rpow hW.le hw.le];field_simp [hC0.ne',(Real.rpow_pos_of_pos hw t).ne'] <;> ring)

end
end R532
