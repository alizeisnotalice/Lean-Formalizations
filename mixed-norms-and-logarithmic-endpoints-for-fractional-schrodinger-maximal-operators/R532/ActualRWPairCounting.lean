module
public import R532.ActualRWPairGeometry

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwTubeRow_incident {δ:ℝ}{P:Finset (ℤ×ℤ)}{R:Finset ((ℤ×ℤ)×(ℤ×ℤ))}
    (hInc:∀x∈R,x.1∈P∧rwIncident δ x.1 x.2){p t:ℤ×ℤ}(ht:t∈rwTubeRow R p):
    p∈P∧rwIncident δ p t:=by
  obtain ⟨x,hx,hxt⟩:=Finset.mem_image.mp ht
  obtain ⟨hxR,hxp⟩:=Finset.mem_filter.mp hx
  simpa only [hxp,hxt] using hInc x hxR

theorem rwTubeRow_subset (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(p:ℤ×ℤ):rwTubeRow R p⊆R.image Prod.snd:=
  Finset.image_subset_image (Finset.filter_subset _ _)

theorem rwCommonTube_count {δ s K:ℝ}(hδ:0<δ)(hs0:0 ≤ s)(hs1:s ≤ 1)(hK:1≤K)
    {P:Finset (ℤ×ℤ)}{R:Finset ((ℤ×ℤ)×(ℤ×ℤ))}
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hInc:∀x∈R,x.1∈P∧rwIncident δ x.1 x.2)
    (hT:∀t∈R.image Prod.snd,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    (hG:∀p∈P,rwBallDensity (rwTubeRow R p) δ s K)
    {p q:ℤ×ℤ}(hp:p∈P)(hq:q∈P)(hFar:16*δ≤rwCornerDistance δ p q):
    (((rwTubeRow R p)∩(rwTubeRow R q)).card:ℝ)≤
      100*K*(δ/rwCornerDistance δ p q)^s*(rwTubeRow R p).card:=by
  let w:=rwCornerDistance δ p q
  have hw:0<w:=(by positivity : 0<16*δ).trans_le hFar
  have hw1:w≤1:=rwCornerDistance_le_one hδ (hP p hp) (hP q hq)
  let V:=rwTubeRow R p∩rwTubeRow R q
  have hK0:0≤K:=zero_le_one.trans hK
  by_cases hV:V.Nonempty
  · obtain ⟨t,ht⟩:=hV
    obtain ⟨htp,htq⟩:=Finset.mem_inter.mp ht
    let r:=100*δ/w
    have hr:0<r:=by dsimp[r];positivity
    have hδr:δ≤r:=by
      apply (le_div_iff₀ hw).2
      exact (mul_le_mul_of_nonneg_left hw1 hδ.le).trans (by nlinarith)
    have h100:(100:ℝ)^s≤100:=by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(100:ℝ)) hs1
    have hrp:r^s=(100:ℝ)^s*(δ/w)^s:=by
      rw [show r=100*(δ/w) by dsimp[r];ring,Real.mul_rpow (by norm_num) (div_nonneg hδ.le hw.le)]
    by_cases hr1:r≤1
    · have hSub:V⊆rwMeetingCells (rwTubeRow R p) δ r (rwComplexPoint (rwCellCorner δ t)):=by
        intro u hu
        obtain ⟨hup,huq⟩:=Finset.mem_inter.mp hu
        have hD:=rwCommonTube_parameter_distance hδ (hP p hp) (hP q hq)
          (hT u (rwTubeRow_subset R p hup)) (hT t (rwTubeRow_subset R p htp))
          (rwTubeRow_incident hInc hup).2 (rwTubeRow_incident hInc huq).2
          (rwTubeRow_incident hInc htp).2 (rwTubeRow_incident hInc htq).2 hFar
        exact Finset.mem_filter.mpr ⟨hup,⟨rwComplexPoint (rwCellCorner δ u),Set.mem_image_of_mem _ (rwCell_lower_mem hδ u),hD⟩⟩
      have hCount:(V.card:ℝ)≤(rwMeetingCells (rwTubeRow R p) δ r (rwComplexPoint (rwCellCorner δ t))).card:=by
        exact_mod_cast Finset.card_le_card hSub
      have H:=hG p hp (rwComplexPoint (rwCellCorner δ t)) r hδr hr1
      rw [hrp] at H
      refine hCount.trans (H.trans ?_)
      calc
        _≤K*(100*(δ/w)^s)*(rwTubeRow R p).card:=mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h100 (Real.rpow_nonneg (by positivity) _)) hK0) (Nat.cast_nonneg _)
        _=_:=by ring
    · have H:1≤r^s:=Real.one_le_rpow (le_of_lt (not_le.mp hr1)) hs0
      rw [hrp] at H
      have H₂:1≤100*(δ/w)^s:=H.trans (mul_le_mul_of_nonneg_right h100 (Real.rpow_nonneg (by positivity) _))
      have H₃:1≤100*K*(δ/w)^s:=by
        calc
          _≤100*(δ/w)^s:=H₂
          _≤K*(100*(δ/w)^s):=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (by positivity)
          _=_:=by ring
      have hCount:(V.card:ℝ)≤(rwTubeRow R p).card:=by exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      exact hCount.trans ((mul_le_mul_of_nonneg_right H₃ (Nat.cast_nonneg _)).trans_eq' (one_mul _))
  · have h0:V.card=0:=Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hV)
    change (V.card:ℝ)≤_
    rw [h0,Nat.cast_zero]
    positivity

def rwKatzTaoCount (P:Finset (ℤ×ℤ))(δ s K:ℝ):Prop:=
  ∀z:ℂ,∀r:ℝ,δ ≤ r→((rwMeetingCells P δ r z).card:ℝ)≤K*(r/δ)^s

theorem rwCornerBall_bound {δ r:ℝ}{p q:ℤ×ℤ}(hr:0<r)
    (h:rwCornerDistance δ p q≤r):
    dist (rwComplexPoint (rwCellCorner δ q)) (rwComplexPoint (rwCellCorner δ p))<3*r:=by
  let x:ℝ:=(rwCellCorner δ p).1-(rwCellCorner δ q).1
  let y:ℝ:=(rwCellCorner δ p).2-(rwCellCorner δ q).2
  have hx:|x| ≤r:=(le_max_left _ _).trans h
  have hy:|y| ≤r:=(le_max_right _ _).trans h
  have HX:=pow_le_pow_left₀ (abs_nonneg _) hx 2
  have HY:=pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at HX HY
  change dist (Complex.mk (rwCellCorner δ q).1 (rwCellCorner δ q).2)
    (Complex.mk (rwCellCorner δ p).1 (rwCellCorner δ p).2)<3*r
  rw [Complex.dist_mk]
  apply (Real.sqrt_lt (show (0:ℝ)≤((rwCellCorner δ q).1-(rwCellCorner δ p).1)^2+((rwCellCorner δ q).2-(rwCellCorner δ p).2)^2 by positivity) (by positivity)).2
  rw [show (rwCellCorner δ q).1-(rwCellCorner δ p).1= -x by dsimp[x];ring,
    show (rwCellCorner δ q).2-(rwCellCorner δ p).2= -y by dsimp[y];ring]
  nlinarith only [HX,HY,sq_pos_of_pos hr]

theorem rwKatzTao_corner_ball {δ s K:ℝ}(hδ:0<δ){P:Finset (ℤ×ℤ)}(hG:rwKatzTaoCount P δ s K)
    (p:ℤ×ℤ){r:ℝ}(hr:δ≤r):
    ((P.filter (fun q=>rwCornerDistance δ p q≤r)).card:ℝ)≤K*(3*r/δ)^s:=by
  have hr0:0<r:=hδ.trans_le hr
  have hSub:P.filter (fun q=>rwCornerDistance δ p q≤r)⊆rwMeetingCells P δ (3*r)
      (rwComplexPoint (rwCellCorner δ p)):=by
    intro q hq
    obtain ⟨hqP,hqD⟩:=Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqP,⟨rwComplexPoint (rwCellCorner δ q),
      Set.mem_image_of_mem _ (rwCell_lower_mem hδ q),rwCornerBall_bound hr0 hqD⟩⟩
  exact (by exact_mod_cast Finset.card_le_card hSub : (_:ℝ)≤_).trans
    (hG (rwComplexPoint (rwCellCorner δ p)) (3*r) (by linarith))

end
end R532
