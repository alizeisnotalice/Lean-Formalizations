module
public import R532.OS23.ProjectionLocalMean

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem grid_delta_ratio {a b:ℕ}(h:a ≤ b):delta a/delta b=(2:ℝ)^(b-a):=by
  have he:delta b=delta a*delta (b-a):=by rw [←delta_add,show a+(b-a)=b by omega]
  rw [he,div_mul_eq_div_div,div_self (delta_pos a).ne',one_div,←Real.rpow_neg_one,delta_inv_base]

theorem lineNC_scale_finer {n b:ℕ}{s A B:ℝ}{E:Finset ℝ}(hb:b ≤ n)(hs:0 ≤ s)(hs1:s ≤ 1)
    (hA:0 ≤ A)(hB:(2:ℝ)^(n-b)*A ≤ B)(h:lineNC (delta b) s A E):
    lineNC (delta n) s B E:=by
  intro z r hr
  let R:=max (delta b) r
  have hR:delta b ≤ R:=le_max_left _ _
  have hr0:0 ≤ r:=(delta_pos _).le.trans hr
  have hR0:0 ≤ R:=(delta_pos _).le.trans hR
  have hRBound:R ≤ (2:ℝ)^(n-b)*r:=by
    apply max_le
    · have he:=grid_delta_ratio hb
      have hh:= (div_eq_iff (delta_pos n).ne').mp he
      rw [hh];exact mul_le_mul_of_nonneg_left hr (by positivity)
    · exact le_mul_of_one_le_left hr0 (one_le_pow₀ (by norm_num))
  have hPow:R^s ≤ (2:ℝ)^(n-b)*r^s:=by
    calc
      _  ≤  ((2:ℝ)^(n-b)*r)^s:=Real.rpow_le_rpow hR0 hRBound hs
      _ = _:=Real.mul_rpow (by positivity) hr0
      _  ≤  _:=mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hs1).trans_eq (by simp)) (Real.rpow_nonneg hr0 _)
  have hsub:E.filter (fun y=>|y-z| ≤ r) ⊆ E.filter (fun y=>|y-z| ≤ R):=by
    intro y hy
    obtain ⟨hyE,hyr⟩:=Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyE,hyr.trans (le_max_right _ _)⟩
  calc
    _  ≤  ((E.filter (fun y=>|y-z| ≤ R)).card:ℝ):=by exact_mod_cast Finset.card_le_card hsub
    _  ≤  A*R^s*E.card:=h z R hR
    _  ≤  A*((2:ℝ)^(n-b)*r^s)*E.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hA) (by positivity)
    _  ≤  _:=by rw [←mul_assoc, mul_comm A];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hr0 _)) (by positivity)

theorem physicalDirections_box {n:ℕ}{D:Finset GridPoint}(hBox:∀x∈D,inBox n x):
    ∀θ∈physicalDirections n D,0 ≤ θ∧θ<1:=by
  intro θ hθ
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hθ
  have h:=box_coordinates (hBox x hx)
  exact ⟨h.1,h.2.1⟩

theorem physicalDirections_onGrid {b n:ℕ}{D:Finset GridPoint}(hb:b ≤ n):
    onGrid (delta n) (physicalDirections b D):=by
  intro θ hθ
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hθ
  refine ⟨gridBase (n-b)*x.1,?_⟩
  unfold gridX
  push_cast
  have hh:=delta_mul_subscale_base b (n-b)
  rw [show b+(n-b)=n by omega] at hh
  rw [←mul_assoc,hh]

theorem direction_coarse_subsetNC {n b l:ℕ}{s K a B:ℝ}{D F:Finset GridPoint}
    (hb:b ≤ n)(hbl:b ≤ l)(hs:0 ≤ s)(hs1:s ≤ 1)(hK:0 ≤ K)(ha:0<a)
    (hD:horizontalGrid D)(hU:branchUniformAt D (n-b))(hF:F ⊆ D)(hMass:a*D.card ≤ F.card)
    (hNC:lineNC (delta n) s K (physicalDirections n D))
    (hB:(2:ℝ)^(l-b)*(2*K/a) ≤ B):
    lineNC (delta l) s B (physicalDirections b (F.image (coarseLabel (n-b)))):=by
  let G:=D.image (coarseLabel (n-b))
  let H:=F.image (coarseLabel (n-b))
  have hFD:horizontalGrid F:=fun x hx=>hD x (hF hx)
  have hGD:horizontalGrid G:=horizontal_grid_coarse hD _
  have hHD:horizontalGrid H:=horizontal_grid_coarse hFD _
  have hh:=uniform_coarse_dense ha.le hF hMass hU
  have hsub:physicalDirections b H ⊆ physicalDirections b G:=Finset.image_subset_image (Finset.image_subset_image hF)
  have hCard:((physicalDirections b G).card:ℝ) ≤ a⁻¹*(physicalDirections b H).card:=by
    rw [physicalDirections_card hGD,physicalDirections_card hHD]
    exact (le_inv_mul_iff₀ ha).mpr (by simpa [mul_comm] using hh)
  have hCoarse:=direction_uniform_coarseNC hb hD hs hs1 hK hU hNC
  have hSubset:=lineNC_subset_real (delta_pos b) (show 0 ≤ 2*K by positivity) hsub hCard hCoarse
  rw [←div_eq_mul_inv] at hSubset
  exact lineNC_scale_finer hbl hs hs1 (div_nonneg (by positivity) ha.le) hB hSubset

/-- Absolute local mean upgraded from the actual inductive projection
property at the precise enlarged patch depth. Direction coarsening is
the literal ancestor map with uniformly counted fibers, no assumed
local sparse-slice premise. -/
theorem projection_local_mean_of_induction {n b k d:ℕ}{s t σ e K W A a:ℝ}
    (hb:b ≤ n)(hbl:b ≤ d+4)(hs:0 ≤ s)(hs1:s ≤ 1)(ht:0 ≤ t)(hK:1 ≤ K)
    (hW:0 ≤ W)(ha:0<a)(hKbudget:256*K ≤ (delta (d+4))^(-e))
    (hDirBudget:(2:ℝ)^((d+4)-b)*(2*K/a) ≤ (delta (d+4))^(-e))
    (hSnap:delta b ≤ A*delta (d+4))
    (hInd:ProjectionAt (d+4) s t σ e (W+A))
    {P:Finset GridPoint}(hBox:∀p∈P,inBox (k+d) p)(hReg:regularCover (k+d) t K P)
    (D:Finset GridPoint)(hDbox:∀x∈D,inBox n x)(hD:horizontalGrid D)
    (hU:branchUniformAt D (n-b))(hNC:lineNC (delta n) s K (physicalDirections n D)):
    ∑x∈D,((localTubeHigh (k+d) (gridX (delta n) x) W (4*delta k) ((delta (d+4))^(-σ)) P).card:ℝ) ≤ 
      (K*(delta k)^(-t))*((delta (d+4))^(-t+e)+a*K*(delta d)^(-t))*D.card:=by
  let θ:=gridX (delta n)
  let θ':=fun x:GridPoint=>gridX (delta b) (coarseLabel (n-b) x)
  have hSnap':∀x∈D,|θ x-θ' x| ≤ A*delta (d+4):=by
    intro x hx
    have hh:=offsets_general b (n-b) x
    rw [show b+(n-b)=n by omega] at hh
    change |gridX (delta n) x-gridX (delta b) (coarseLabel (n-b) x)| ≤ _
    rw [abs_of_nonneg hh.1]
    exact hh.2.1.le.trans hSnap
  have hh:=projection_local_mean hK hW ha (Real.rpow_nonneg (delta_pos _).le (-t+e)) hBox hReg D θ θ' hSnap'
    (M:=(delta (d+4))^(-σ)) (b:=(delta (d+4))^(-t+e)) (fun q hq F hF hF0 hMass=>?_ )
  · exact hh.trans_eq (by ring)
  · let Q:=projectionPatch d P q
    let T:=gridTranslate (patchShift q) d
    let U:=Q.image T
    let E:=physicalDirections b (F.image (coarseLabel (n-b)))
    have hQBox:∀p∈Q,inBox (d+4) (T p):=fun p hp=>(Finset.mem_filter.mp hp).2
    have hUbox:∀p∈U,inBox (d+4) p:=by
      intro p hp;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hp;exact hQBox v hv
    have hQsub:Q ⊆ P:=Finset.filter_subset _ _
    have hUreg:regularCover (d+4) t ((delta (d+4))^(-e)) U:=by
      apply regular_cover_enlarge hKbudget
      have h:=regular_cover_shift_patch (g:=4) ht hK hQsub hReg (patchShift q) hQBox
      norm_num at h
      exact h
    have hE0:E.Nonempty:=(hF0.image (coarseLabel (n-b))).image (gridX (delta b))
    have hFbox:∀x∈F,inBox n x:=fun x hx=>hDbox x (hF hx)
    have hCoarseBox:∀x∈F.image (coarseLabel (n-b)),inBox b x:=by
      intro x hx;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hx
      exact coarseLabel_box_general b (n-b) (by rw [show b+(n-b)=n by omega];exact hFbox v hv)
    have hEbox:=physicalDirections_box hCoarseBox
    have hEgrid:=physicalDirections_onGrid (D:=F.image (coarseLabel (n-b))) hbl
    have hENC:=direction_coarse_subsetNC hb hbl hs hs1 (by linarith : 0 ≤ K) ha hD hU hF hMass hNC hDirBudget
    by_cases hU0:U.Nonempty
    · obtain ⟨y,hy,hY⟩:=hInd U hU0 hUbox hUreg E hE0 hEbox hEgrid hENC
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hv
      exact ⟨x,hx,hY⟩
    · obtain ⟨x,hx⟩:=hF0
      refine ⟨x,hx,?_⟩
      change ((projectionHigh (d+4) (θ' x) (W+A) _ U).card:ℝ)<_
      rw [Finset.not_nonempty_iff_eq_empty.mp hU0]
      simp [projectionHigh,Real.rpow_pos_of_pos (delta_pos (d+4))]

end
end R532.OS23
