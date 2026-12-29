module
public import R532.OS23.ProjectionSafeStructured

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem dense_fiber_exists {P Q:Finset GridPoint}{d:ℕ}{a:ℝ}
    (ha:0<a)(hQ:Q ⊆ P)(hQ0:Q.Nonempty)(hMass:a*P.card ≤ Q.card):
    ∃q∈P.image (coarseLabel d),(pointFiber d Q q).Nonempty ∧ 
       a*(pointFiber d P q).card ≤ (pointFiber d Q q).card:=by
  let S:=P.image (coarseLabel d)
  have hS0:S.Nonempty:=(hQ0.mono hQ).image _
  by_contra! hNot
  have hLess:∀q∈S,((pointFiber d Q q).card:ℝ)<a*(pointFiber d P q).card:=by
    intro q hq
    have hh:=hNot q hq
    by_cases hF:(pointFiber d Q q).Nonempty
    · exact hh hF
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty,Nat.cast_zero]
      have hF0:(pointFiber d P q).Nonempty:=by
        obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hq
        exact ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
      exact mul_pos ha (by exact_mod_cast hF0.card_pos)
  have hSum:=Finset.sum_lt_sum_of_nonempty hS0 hLess
  rw [←Finset.mul_sum,pointFiber_card_sum d P] at hSum
  have hQsum:(Q.card:ℝ)=∑q∈S,((pointFiber d Q q).card:ℝ):=by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f:=coarseLabel d) (s:=Q) (t:=S)
      (fun x hx=>Finset.mem_image_of_mem _ (hQ hx))
  rw [←hQsum] at hSum
  exact (not_lt_of_ge hMass) hSum

theorem lineNC_translate {δ s A:ℝ}{E:Finset ℝ}(h:lineNC δ s A E)(c:ℝ):
    lineNC δ s A (E.image (fun x=>x+c)):=by
  intro z r hr
  have he:(E.image (fun x=>x+c)).filter (fun x=>|x-z| ≤ r)=
      (E.filter (fun x=>|x-(z-c)| ≤ r)).image (fun x=>x+c):=by
    ext x
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hyz⟩
      exact ⟨y,⟨hy,by simpa only [show y-(z-c)=y+c-z by ring] using hyz⟩,rfl⟩
    · rintro ⟨y,⟨hy,hyz⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,by simpa only [show y-(z-c)=y+c-z by ring] using hyz⟩
  rw [he,Finset.card_image_of_injective _ (fun x y h=>add_right_cancel h),
    Finset.card_image_of_injective _ (fun x y h=>add_right_cancel h)]
  exact h (z-c) r hr

theorem normalizedDirections_local {m:ℕ}{Q:Finset GridPoint}{q:GridPoint}
    (hQ:∀p∈Q,coarseLabel m p=q)(c:ℝ):
    normalizedDirections m c (physicalDirections (2*m) Q)=
      (physicalDirections m (Q.image (localLabel m))).image (fun x=>x+(gridX (delta m) q-c)/delta m):=by
  simp only [normalizedDirections,physicalDirections,Finset.image_image]
  apply Finset.image_congr
  intro p hp
  simp only [Function.comp_apply]
  have h:=gridX_general m m p
  rw [show m+m=2*m by omega,hQ p hp] at h
  rw [h]
  field_simp [(delta_pos m).ne'] <;> ring

theorem localLabel_fiber_card {m:ℕ}{Q:Finset GridPoint}{q:GridPoint}
    (hQ:∀p∈Q,coarseLabel m p=q):(Q.image (localLabel m)).card=Q.card:=by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  rw [←gridTranslate_reconstruct (hQ x hx),hxy,gridTranslate_reconstruct (hQ y hy)]

/-- Keep a dense subset of the actual branched direction reference
inside one half-scale parent. Relative angular dimension transfers
to every reference direction in the retained arc. -/
theorem actual_direction_arc {w m k:ℕ}{s ζ B a:ℝ}
    (hkm:2*k ≤ m)(hs:0 ≤ s-ζ)(hs1:s-ζ ≤ 1)(hB:0 ≤ B)(ha:0<a)
    {D Dgood:Finset GridPoint}(hD:horizontalGrid D)(hDbox:∀x∈D,inBox (w*m) x)
    (hGood:Dgood ⊆ D)(hGood0:Dgood.Nonempty)(hGoodMass:a*D.card ≤ Dgood.card)
    (hU:branchUniformAt D (w*(m-2*k)))
    (hContact:∀q∈branchNodes w m D k,pointNC (delta (w*k)) (s-ζ) B (branchLocal w m D k (2*k) q)):
    ∃E:Finset ℝ,E.Nonempty ∧ 
      E ⊆ physicalDirections (2*(w*k)) (Dgood.image (coarseLabel (w*(m-2*k)))) ∧ 
      (∀θ∈E,0 ≤ θ ∧ θ<1) ∧  onGrid (delta (2*(w*k))) E ∧ 
      (∀θ₀∈E,∀θ∈E,|θ-θ₀| ≤ delta (w*k)) ∧ 
      (∀θ₀∈E,lineNC (delta (w*k)) (s-ζ) (2*B/a) (normalizedDirections (w*k) θ₀ E)):=by
  let u:=w*k
  let C:=D.image (coarseLabel (w*(m-2*k)))
  let G:=Dgood.image (coarseLabel (w*(m-2*k)))
  have hGC:G ⊆ C:=Finset.image_subset_image hGood
  have hG0:G.Nonempty:=hGood0.image _
  have hCG:=uniform_coarse_dense ha.le hGood hGoodMass hU
  obtain ⟨q,hq,hQ0,hQmass⟩:=dense_fiber_exists (d:=u) ha hGC hG0 hCG
  let V:=pointFiber u C q
  let Q:=pointFiber u G q
  let E:=physicalDirections (2*u) Q
  have hCbox:∀p∈C,inBox (2*u) p:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    have hEq:2*u+w*(m-2*k)=w*m:=by dsimp [u];rw [←Nat.mul_assoc,Nat.mul_comm 2 w,Nat.mul_assoc,←Nat.mul_add];congr 1;omega
    exact coarseLabel_box_general (2*u) (w*(m-2*k)) (by rw [hEq];exact hDbox x hx)
  have hQsubV:Q ⊆ V:=Finset.filter_subset_filter _ hGC
  have hVsubC:V ⊆ C:=Finset.filter_subset _ _
  have hQsubG:Q ⊆ G:=Finset.filter_subset _ _
  have hQBox:∀p∈Q,inBox (2*u) p:=fun p hp=>hCbox p (hGC (hQsubG hp))
  have hQParent:∀p∈Q,coarseLabel u p=q:=fun p hp=>(Finset.mem_filter.mp hp).2
  have hVParent:∀p∈V,coarseLabel u p=q:=fun p hp=>(Finset.mem_filter.mp hp).2
  have hCH:horizontalGrid C:=horizontal_grid_coarse hD _
  have hVH:horizontalGrid V:=fun p hp=>hCH p (hVsubC hp)
  have hQH:horizontalGrid Q:=fun p hp=>hVH p (hQsubV hp)
  have hqBranch:q∈branchNodes w m D k:=by
    rw [branch_nodes_eq,←show w*(m-2*k)+u=w*(m-k) by dsimp [u];rw [←Nat.mul_add];congr 1;omega,←branch_coarse_image]
    exact hq
  have hVNC:=hContact q hqBranch
  have he:branchLocal w m D k (2*k) q=V.image (localLabel u):=by
    rw [branch_local_eq,branch_nodes_eq,show 2*k-k=k by omega]
  rw [he] at hVNC
  have hVline:=horizontal_lineNC_of_point (horizontal_grid_local hVH u) hs hs1 hB hVNC
  let A:=physicalDirections u (V.image (localLabel u))
  let A':=physicalDirections u (Q.image (localLabel u))
  have hMass:(A.card:ℝ) ≤ a⁻¹*A'.card:=by
    dsimp [A,A']
    rw [physicalDirections_card (horizontal_grid_local hVH u),physicalDirections_card (horizontal_grid_local hQH u),
      localLabel_fiber_card hVParent,localLabel_fiber_card hQParent]
    exact (le_inv_mul_iff₀ ha).mpr (by simpa [mul_comm] using hQmass)
  have hSub:A' ⊆ A:=Finset.image_subset_image (Finset.image_subset_image hQsubV)
  have hLine:=lineNC_subset_real (delta_pos u) (mul_nonneg (by norm_num) hB) hSub hMass hVline
  rw [←div_eq_mul_inv] at hLine
  refine ⟨E,hQ0.image _,Finset.image_subset_image hQsubG,physicalDirections_box hQBox,
    physicalDirections_onGrid le_rfl,?_,?_⟩
  · intro θ₀ hθ₀ θ hθ
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hθ₀
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hθ
    have hh:=same_coarse_grid_dist (n:=2*u) (d:=u) (by omega) (by rw [show 2*u-u=u by omega,hQParent x hx,hQParent y hy])
      (p:=y) (q:=x)
    exact (max_le_iff.mp hh).1
  · intro θ₀ hθ₀
    rw [normalizedDirections_local hQParent θ₀]
    exact lineNC_translate hLine _

end
end R532.OS23
