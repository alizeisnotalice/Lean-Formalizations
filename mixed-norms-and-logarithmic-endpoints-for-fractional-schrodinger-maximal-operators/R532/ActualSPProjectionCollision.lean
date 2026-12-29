module
public import R532.ActualSPGreedyBlocks
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- Occupied grid cells of the genuine projected integer leaf sum. -/
def spProjectedCells (c:ℝ)(A B:Finset ℕ):Finset ℤ:=
  (A ×ˢ B).image (fun p=>⌊(p.1:ℝ)+c*(p.2:ℝ)⌋)

theorem spProjectedCells_witness {c:ℝ}{A B:Finset ℕ}{z:ℤ}(hz:z∈spProjectedCells c A B):
    ∃x∈A,∃y∈B,⌊(x:ℝ)+c*(y:ℝ)⌋=z:=by
  obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hz
  exact ⟨p.1,(Finset.mem_product.mp hp).1,p.2,(Finset.mem_product.mp hp).2,he⟩

theorem spSameFloor_dist {x y:ℝ}(h:⌊x⌋=⌊y⌋):|x-y|≤ 1:=by
  have h1:=Int.floor_le x
  have h2:=Int.lt_floor_add_one x
  have h3:=Int.floor_le y
  have h4:=Int.lt_floor_add_one y
  rw [h] at h1 h2
  exact abs_le.mpr ⟨by linarith only [h1,h2,h3,h4],by linarith only [h1,h2,h3,h4]⟩

/-- If the two projected leaf sets meet the same actual grid cell,
their real centres satisfy the exact affine near-collision estimate. -/
theorem spProjected_collision_bound {c D a a' b b':ℝ}(hc:0≤ c)(hc1:c≤ 1)(hD:0≤ D)
    {A A' B B':Finset ℕ}
    (hA:∀x∈A,|(x:ℝ)-a|≤ D)(hA':∀x∈A',|(x:ℝ)-a'|≤ D)
    (hB:∀y∈B,|(y:ℝ)-b|≤ D)(hB':∀y∈B',|(y:ℝ)-b'|≤ D)
    (hColl:¬Disjoint (spProjectedCells c A B) (spProjectedCells c A' B')):
    |a-a'+c*(b-b')|≤ 4*D+1:=by
  obtain ⟨z,hz,hz'⟩:=Finset.not_disjoint_iff.mp hColl
  obtain ⟨x,hx,y,hy,hxy⟩:=spProjectedCells_witness hz
  obtain ⟨x',hx',y',hy',hxy'⟩:=spProjectedCells_witness hz'
  have hCell:=spSameFloor_dist (hxy.trans hxy'.symm)
  have hX:=hA x hx
  have hX':=hA' x' hx'
  have hY:=hB y hy
  have hY':=hB' y' hy'
  have hAErr:|(a-(x:ℝ))+((x':ℝ)-a')|≤ 2*D:=by
    have H:=abs_add_le (a-(x:ℝ)) ((x':ℝ)-a')
    rw [abs_sub_comm a] at H
    linarith only [H,hX,hX']
  have hBErr:|(b-(y:ℝ))+((y':ℝ)-b')|≤ 2*D:=by
    have H:=abs_add_le (b-(y:ℝ)) ((y':ℝ)-b')
    rw [abs_sub_comm b] at H
    linarith only [H,hY,hY']
  have hBScaled:|c*((b-(y:ℝ))+((y':ℝ)-b'))|≤ 2*D:=by
    rw [abs_mul,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left hBErr hc).trans (by nlinarith only [mul_le_mul_of_nonneg_right hc1 (show 0≤ 2*D by positivity)])
  have hEq:a-a'+c*(b-b')=((x:ℝ)+c*(y:ℝ)-((x':ℝ)+c*(y':ℝ)))+
      ((a-(x:ℝ))+((x':ℝ)-a'))+c*((b-(y:ℝ))+((y':ℝ)-b')):=by ring
  rw [hEq]
  linarith only [abs_add_le (((x:ℝ)+c*(y:ℝ)-((x':ℝ)+c*(y':ℝ)))+
      ((a-(x:ℝ))+((x':ℝ)-a'))) (c*((b-(y:ℝ))+((y':ℝ)-b'))),
    abs_add_le ((x:ℝ)+c*(y:ℝ)-((x':ℝ)+c*(y':ℝ))) ((a-(x:ℝ))+((x':ℝ)-a')),
    hCell,hAErr,hBScaled]

theorem spProjection_collision_slope {c D G a a' b b':ℝ}(hD:0≤ D)(hG:0<G)
    (hB:G≤ |b-b'|)(h:|a-a'+c*(b-b')|≤ 4*D+1):
    |c-(a'-a)/(b-b')|≤(4*D+1)/G:=by
  have hb:b-b'≠0:=by intro he;rw [he,abs_zero] at hB;linarith
  have he:(c-(a'-a)/(b-b'))*(b-b')=a-a'+c*(b-b'):=by field_simp <;> ring
  rw [←he,abs_mul] at h
  apply (le_div_iff₀ hG).2
  exact (mul_le_mul_of_nonneg_left hB (abs_nonneg _)).trans h

/-- Exactly the same finite slope distribution from the selected
difference law; a competing pair can collide only in one short
slope interval. -/
theorem spProjected_pair_collision_fraction {C:Finset ℝ}{v δ τ D G a a' b b':ℝ}
    (hC:(spPosPairs C v).Nonempty)(hv:0<v)(hD:0≤ D)(hG:4*D+1<G)
    (hSlope:∀a r:ℝ,δ≤ r*v→ r<1→ spSlopeFrac C v a r≤ 14*r^τ)
    {A A' B B':Finset ℕ}
    (hA:∀x∈A,|(x:ℝ)-a|≤ D)(hA':∀x∈A',|(x:ℝ)-a'|≤ D)
    (hB:∀y∈B,|(y:ℝ)-b|≤ D)(hB':∀y∈B',|(y:ℝ)-b'|≤ D)
    (hSep: G≤ |b-b'|∨(b=b'∧G≤ |a-a'|))
    (hScale:δ≤((4*D+1)/G)*v):
    (((spPosPairs C v).filter (fun p=>¬Disjoint (spProjectedCells (spNormSlope v p) A B)
      (spProjectedCells (spNormSlope v p) A' B'))).card:ℝ)≤
      14*((4*D+1)/G)^τ*((spPosPairs C v).card:ℝ):=by
  have hGPos:0<G:=by linarith
  rcases hSep with hSep|⟨hbb,hSep⟩
  · let r:ℝ:=(4*D+1)/G
    let a₀:ℝ:=(a'-a)/(b-b')
    have hr:r<1:=(div_lt_one hGPos).2 hG
    have hSub:(spPosPairs C v).filter (fun p=>¬Disjoint (spProjectedCells (spNormSlope v p) A B)
        (spProjectedCells (spNormSlope v p) A' B'))⊆
        (spPosPairs C v).filter (fun p=>|spNormSlope v p-a₀|≤ r):=by
      intro p hp
      obtain ⟨hpP,hColl⟩:=Finset.mem_filter.mp hp
      have hR:=spNormSlope_range hv hpP
      exact Finset.mem_filter.mpr ⟨hpP,spProjection_collision_slope hD hGPos hSep
        (spProjected_collision_bound hR.1 hR.2 hD hA hA' hB hB' hColl)⟩
    have H:=hSlope a₀ r hScale hr
    unfold spSlopeFrac at H
    have hCard:(0:ℝ)<(spPosPairs C v).card:=by exact_mod_cast hC.card_pos
    exact (show _≤(((spPosPairs C v).filter (fun p=>|spNormSlope v p-a₀|≤ r)).card:ℝ) by exact_mod_cast Finset.card_le_card hSub).trans ((div_le_iff₀ hCard).1 H)
  · have hEmpty:(spPosPairs C v).filter (fun p=>¬Disjoint (spProjectedCells (spNormSlope v p) A B)
      (spProjectedCells (spNormSlope v p) A' B'))=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpP,hColl⟩:=Finset.mem_filter.mp hp
      have H:=spNormSlope_range hv hpP
      have hBound:=spProjected_collision_bound H.1 H.2 hD hA hA' hB hB' hColl
      rw [hbb,sub_self,mul_zero,add_zero] at hBound
      linarith only [hBound,hSep,hG]
    rw [hEmpty,Finset.card_empty,Nat.cast_zero]
    positivity

end
end R532
