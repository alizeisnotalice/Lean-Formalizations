module
public import R532.ActualABCProduct

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology Pointwise
noncomputable section
set_option maxHeartbeats 1200000

/-- Physical product robust projection on the full good indexed
directions, simultaneously for each subset of the C coordinate. -/
theorem abc_product_robust (n:ℕ){s t u A B D κ:ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t+u) (hA : 1 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hκ : 0 < κ)
    (X Y:Finset ℤ)
    (hX:∀x∈X,delta n*(x:ℝ)∈Icc (0:ℝ) 1)
    (hY:∀y∈Y,delta n*(y:ℝ)∈Icc (1:ℝ) 2)
    (hXnc:abcSlopeNC (delta n) t B X (fun x=>delta n*(x:ℝ)))
    (hYnc:abcSlopeNC (delta n) u D Y (fun y=>delta n*(y:ℝ)))
    (S:Finset ABCQuad)(hSub:S⊆(Y×ˢY)×ˢ(X×ˢX))
    (hS:abcSlopeNC (delta n) s A S (abcQuadSlope (delta n))):
    ∃G⊆S,((S\G).card:ℝ)≤κ*S.card ∧ ∀q∈G,∀Y'⊆Y,
      ((X.card:ℝ)*Y'.card)^2 ≤
      R532.spN (delta n) (abcDil (delta n*(q.2.2:ℝ)-delta n*(q.2.1:ℝ)) (abcPhysical (delta n) Y')+
        abcDil (delta n*(q.1.1:ℝ)) (abcPhysical (delta n) X)+abcDil (delta n*(q.1.2:ℝ)) (abcPhysical (delta n) X))*
        (delta n)^s*(((n+1:ℝ)^2*A*(B*D)*32^s)*((X.card:ℝ)*Y.card)^2/κ) := by
  let d:=delta n
  let P:=X×ˢY
  have hd:=delta_pos n
  have hPnc:=abc_product_nc hd hB hD X Y hXnc hYnc
  have hDist:∀p∈P,∀q∈P,gridDist d p q≤1:=by
    intro p hp q hq
    obtain ⟨hpx,hpy⟩:=Finset.mem_product.mp hp
    obtain ⟨hqx,hqy⟩:=Finset.mem_product.mp hq
    have hx:=hX _ hpx;have hx':=hX _ hqx
    have hy:=hY _ hpy;have hy':=hY _ hqy
    apply max_le
    · exact abs_le.mpr ⟨by dsimp[gridX,d];linarith [hx.1,hx'.2],by dsimp[gridX,d];linarith [hx.2,hx'.1]⟩
    · exact abs_le.mpr ⟨by dsimp[gridY,d];linarith [hy.1,hy'.2],by dsimp[gridY,d];linarith [hy.2,hy'.1]⟩
  have hSlope:∀q∈S,|abcQuadSlope d q|≤1:=fun q hq=>(abcQuad_bounds X Y hX hY q (hSub hq)).1
  obtain ⟨G,hG,hMiss,hGood⟩:=abc_scaled_projection_robust n hs hst hA (mul_nonneg hB hD) hκ
    (show 0<(1:ℝ) by norm_num) (le_refl (1:ℝ)) P hPnc hDist S (abcQuadSlope d) hS hSlope
  have hMiss' : ((S\G).card:ℝ)≤κ*S.card := by
    rw [@Finset.card_sdiff_of_subset ABCQuad G S (Classical.decEq _) hG] at hMiss
    rw [Finset.card_sdiff_of_subset hG]
    exact hMiss
  refine ⟨G,hG,hMiss',?_⟩
  intro q hq Y' hY'
  let Q:=X×ˢY'
  let lam:=d*(q.1.1:ℝ)+d*(q.1.2:ℝ)
  have hlam:1≤|lam|:=(abcQuad_bounds X Y hX hY q (hSub (hG hq))).2
  have hlam0:lam≠0:=by intro he;rw[he,abs_zero] at hlam;norm_num at hlam
  have hQ:Q⊆P:=Finset.product_subset_product Finset.Subset.rfl hY'
  have HH:=hGood q hq Q hQ lam hlam
  rw [div_one] at HH
  simp only [Q,P,Finset.card_product,Nat.cast_mul] at HH
  have hImg:=abcQuad_image_subset X Y' q hlam0
  have hN:spN d (Q.image (fun p=>lam*project d (abcQuadSlope d q) p))≤
    spN d (abcDil (d*(q.2.2:ℝ)-d*(q.2.1:ℝ)) (abcPhysical d Y')+
        abcDil (d*(q.1.1:ℝ)) (abcPhysical d X)+abcDil (d*(q.1.2:ℝ)) (abcPhysical d X)):=by
    unfold spN
    exact_mod_cast Finset.card_le_card (Finset.image_subset_image hImg)
  have hPos:0≤d^s*(((n+1:ℝ)^2*A*(B*D)*32^s)*((X.card:ℝ)*Y.card)^2/κ):=by positivity
  refine HH.trans ?_
  have H1:=mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hd.le s)
  have H2:=mul_le_mul_of_nonneg_right H1 (show 0≤(((n+1:ℝ)^2*A*(B*D)*32^s)*((X.card:ℝ)*Y.card)^2/κ) by positivity)
  exact H2

/-- Average over the literal c₁,c₂ pair without changing the b-pair
roster. For one chosen pair the exceptional b-pairs have at most
the original global exceptional fraction. -/
theorem abc_quad_select {ι κ:Type*}(S:Finset ι)(T:Finset κ)(hS:S.Nonempty)
    (G:Finset (ι×κ)){e:ℝ}(hMiss:((((S×ˢT)\G).card:ℝ))≤e*S.card*T.card):
    ∃u∈S,(((T.filter fun v=>(u,v)∉G).card:ℝ))≤e*T.card:=by
  let F(u:ι):ℝ:=(T.filter fun v=>(u,v)∉G).card
  have hEq:(∑u∈S,F u)=(((S×ˢT)\G).card:ℝ):=by
    simp only [F,R532.bsgCard_filter_real,←Finset.sum_product]
    rw [show (S×ˢT)\G=(S×ˢT).filter (fun p=>p∉G) by ext p;simp]
    rw [R532.bsgCard_filter_real,Finset.sum_product]
  by_contra hn
  push_neg at hn
  have hLT:∑u∈S,e*(T.card:ℝ)<∑u∈S,F u:=Finset.sum_lt_sum_of_nonempty hS fun u hu=>hn u hu
  rw [hEq,Finset.sum_const,nsmul_eq_mul] at hLT
  nlinarith only [hLT,hMiss]

end
end R532.OS29
