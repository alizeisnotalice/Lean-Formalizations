module
public import R532.OS23.ProjectionGainMultiples

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

theorem coarse_image_mass_bound (g:ℕ)(P:Finset GridPoint):
    (P.card:ℝ) ≤ (2:ℝ)^(2*g)*(P.image (coarseLabel g)).card:=by
  rw [←pointFiber_card_sum g P]
  calc
    _  ≤  ∑q∈P.image (coarseLabel g),(2:ℝ)^(2*g):=Finset.sum_le_sum fun q hq=>by exact_mod_cast branch_fiber_card_max g P q
    _ = _:=by simp [nsmul_eq_mul,mul_comm]

theorem coarse_directionNC_no_uniform {n b:ℕ}{s K:ℝ}{D:Finset GridPoint}
    (hb:b ≤ n)(hs:0 ≤ s)(hs1:s ≤ 1)(hK:0 ≤ K)(hD:horizontalGrid D)
    (hNC:lineNC (delta n) s K (physicalDirections n D)):
    lineNC (delta b) s (2*(2:ℝ)^(2*(n-b))*K) (physicalDirections b (D.image (coarseLabel (n-b)))):=by
  let M:=(2:ℝ)^(2*(n-b))
  let Q:=D.image (coarseLabel (n-b))
  let E:=physicalDirections b Q
  have hQ:horizontalGrid Q:=horizontal_grid_coarse hD _
  have hMass:(D.card:ℝ) ≤ M*Q.card:=coarse_image_mass_bound _ _
  intro z r hr
  let V:=D.filter (fun x=>|gridX (delta n) x-z| ≤ 2*r)
  have hSub:E.filter (fun x=>|x-z| ≤ r) ⊆ physicalDirections b (V.image (coarseLabel (n-b))):=by
    intro θ hθ
    obtain ⟨hθE,hθz⟩:=Finset.mem_filter.mp hθ
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hθE
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    refine Finset.mem_image.mpr ⟨coarseLabel (n-b) p,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,?_⟩,rfl⟩,rfl⟩
    have hh:=offsets_general b (n-b) p
    rw [show b+(n-b)=n by omega] at hh
    have hOff:|gridX (delta n) p-gridX (delta b) (coarseLabel (n-b) p)| ≤ delta b:=by rw [abs_of_nonneg hh.1];exact hh.2.1.le
    exact (abs_sub_le _ _ _).trans (by linarith only [hOff,hθz,hr])
  have hV:horizontalGrid V:=fun x hx=>hD x (Finset.mem_filter.mp hx).1
  have hVe:physicalDirections n V=(physicalDirections n D).filter (fun x=>|x-z| ≤ 2*r):=by
    ext θ
    simp only [V,physicalDirections,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨x,⟨hx,hxz⟩,rfl⟩;exact ⟨⟨x,hx,rfl⟩,hxz⟩
    · rintro ⟨⟨x,hx,rfl⟩,hxz⟩;exact ⟨x,⟨hx,hxz⟩,rfl⟩
  have hDδ:delta n ≤ delta b:=by rw [←show b+(n-b)=n by omega];exact delta_add_le_left _ _
  have hr0:0 < r:=(delta_pos b).trans_le hr
  have hVbound:(V.card:ℝ) ≤ K*(2*r)^s*D.card:=by
    rw [←physicalDirections_card (n:=n) hV,hVe,←physicalDirections_card (n:=n) hD]
    exact hNC z (2*r) (by linarith only [hDδ,hr,hr0])
  have hPow:(2*r)^s ≤ 2*r^s:=by
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hr0.le]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1).trans_eq (by simp)) (Real.rpow_nonneg hr0.le _)
  change ((E.filter (fun x=>|x-z| ≤ r)).card:ℝ) ≤ _
  rw [physicalDirections_card hQ]
  calc
    _  ≤  ((physicalDirections b (V.image (coarseLabel (n-b)))).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    _  ≤  ((V.image (coarseLabel (n-b))).card:ℝ):=by exact_mod_cast Finset.card_image_le
    _  ≤  (V.card:ℝ):=by exact_mod_cast Finset.card_image_le
    _  ≤  K*(2*r)^s*D.card:=hVbound
    _  ≤  K*(2*r^s)*(M*Q.card):=mul_le_mul (mul_le_mul_of_nonneg_left hPow hK) hMass (by positivity)
      (mul_nonneg hK (mul_nonneg (by norm_num) (Real.rpow_nonneg hr0.le _)))
    _ = _:=by dsimp [M];ring

theorem coarse_projection_near_capture {n b:ℕ}{θ θ' W:ℝ}{P:Finset GridPoint}{p:GridPoint}
    (hb:b ≤ n)(hθ:|θ| ≤ 1)(hSnap:|θ-θ'| ≤ delta b)(hW:0 ≤ W)(hBox:∀p∈P,inBox n p)(hp:p∈P):
    (projectionNear n θ W P p).image (coarseLabel (n-b)) ⊆ 
      projectionNear b θ' (W+5) (P.image (coarseLabel (n-b))) (coarseLabel (n-b) p):=by
  let Q:=P.image (coarseLabel (n-b))
  let a:=coarseLabel (n-b) p
  have hQBox:∀q∈Q,inBox b q:=by
    intro q hq;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hq
    exact coarseLabel_box_general b (n-b) (by rw [show b+(n-b)=n by omega];exact hBox x hx)
  have ha:a∈Q:=Finset.mem_image_of_mem _ hp
  intro x hx
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨hqP,hqNear⟩:=Finset.mem_filter.mp hq
  let c:=coarseLabel (n-b) q
  have hc:c∈Q:=Finset.mem_image_of_mem _ hqP
  have hC:=projection_coarse_general hb hθ q
  have hA:=projection_coarse_general hb hθ p
  have hTr1:=abs_sub_le (regularProjection b θ c) (regularProjection n θ q) (regularProjection n θ p)
  have hTr2:=abs_sub_le (regularProjection b θ c) (regularProjection n θ p) (regularProjection b θ a)
  rw [abs_sub_comm (regularProjection b θ c) (regularProjection n θ q)] at hTr1
  have hSnap':|θ-θ'| ≤ (1:ℝ)*delta b:=by simpa using hSnap
  have hD:=projection_direction_difference (hQBox a ha) (hQBox c hc) hSnap'
  have hTr3:=abs_sub_le (regularProjection b θ' c-regularProjection b θ' a) (regularProjection b θ c-regularProjection b θ a) 0
  simp only [sub_zero,one_mul] at hTr3 hD
  have hδ:delta n ≤ delta b:=by rw [←show b+(n-b)=n by omega];exact delta_add_le_left _ _
  exact Finset.mem_filter.mpr ⟨hc,by
    have hh:=mul_le_mul_of_nonneg_left hδ hW
    change |regularProjection b θ' c-regularProjection b θ' a| ≤ _
    change |regularProjection n θ q-regularProjection n θ p| ≤ _ at hqNear
    change |regularProjection n θ q-regularProjection b θ c| ≤ _ at hC
    change |regularProjection n θ p-regularProjection b θ a| ≤ _ at hA
    linarith only [hqNear,hC,hA,hTr1,hTr2,hD,hTr3,hh]⟩

theorem coarse_projection_high_capture {n b:ℕ}{θ θ' W M M':ℝ}{P:Finset GridPoint}
    (hb:b ≤ n)(hθ:|θ| ≤ 1)(hSnap:|θ-θ'| ≤ delta b)(hW:0 ≤ W)(hBox:∀p∈P,inBox n p)
    (hM:(2:ℝ)^(2*(n-b))*M' ≤ M):
    (projectionHigh n θ W M P).image (coarseLabel (n-b)) ⊆ projectionHigh b θ' (W+5) M' (P.image (coarseLabel (n-b))):=by
  intro q hq
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨hpP,hpM⟩:=Finset.mem_filter.mp hp
  have hSub:=coarse_projection_near_capture hb hθ hSnap hW hBox hpP
  have h:=coarse_image_mass_bound (n-b) (projectionNear n θ W P p)
  have hM':M' ≤ ((projectionNear b θ' (W+5) (P.image (coarseLabel (n-b))) (coarseLabel (n-b) p)).card:ℝ):=by
    apply (mul_le_mul_iff_right₀ (show 0 < (2:ℝ)^(2*(n-b)) by positivity)).mp
    exact hM.trans (hpM.trans (h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hSub) (by positivity))))
  exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,hM'⟩

end
end R532.OS23
