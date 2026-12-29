module
public import R532.ActualABCProductRobust

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology Pointwise
noncomputable section
set_option maxHeartbeats 1500000

theorem abc_quad_select_dec {ι κ:Type*} [DecidableEq ι] [DecidableEq κ]
    (S:Finset ι)(T:Finset κ)(hS:S.Nonempty) (G:Finset (ι×κ)){e:ℝ}
    (hMiss:((((S×ˢT)\G).card:ℝ))≤e*S.card*T.card):
    ∃u∈S,(((T.filter fun v=>(u,v)∉G).card:ℝ))≤e*T.card:=by
  let F(u:ι):ℝ:=(T.filter fun v=>(u,v)∉G).card
  have hEq:(∑u∈S,F u)=(((S×ˢT)\G).card:ℝ):=by
    simp only [F,R532.bsgCard_filter_real]
    rw [show (S×ˢT)\G=(S×ˢT).filter (fun p=>p∉G) by ext p;simp]
    rw [R532.bsgCard_filter_real,Finset.sum_product]
  by_contra hn
  push_neg at hn
  have hLT:∑u∈S,e*(T.card:ℝ)<∑u∈S,F u:=Finset.sum_lt_sum_of_nonempty hS fun u hu=>hn u hu
  rw [hEq,Finset.sum_const,nsmul_eq_mul] at hLT
  nlinarith only [hLT,hMiss]

/-- The explicit finite OS23 3.1 weak ABC receiver. Inputs are the actual
near-full radial slope law on the signed product pairs and explicit
scalar gap; no balanced cardinality or BSG conclusion is postulated. -/
theorem abc_weak_of_radial_slopes (n:ℕ){s t u L B D κ K:ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t+u) (hL : 1 ≤ L) (hB : 0 ≤ B) (hD : 0 ≤ D) (hκ : 0 < κ) (hK : 0 < K)
    (hκK:2*κ≤1/(8*K))
    (A:Finset ℝ)(hA:A.Nonempty)
    (hSep:∀a∈A,∀b∈A,a≠b→delta n≤|a-b|)
    (X Y:Finset ℤ)(hXne:X.Nonempty)(hYne:Y.Nonempty)
    (hX:∀x∈X,delta n*(x:ℝ)∈Icc (0:ℝ) 1)
    (hY:∀y∈Y,delta n*(y:ℝ)∈Icc (1:ℝ) 2)
    (hXnc:abcSlopeNC (delta n) t B X (fun x=>delta n*(x:ℝ)))
    (hYnc:abcSlopeNC (delta n) u D Y (fun y=>delta n*(y:ℝ)))
    (S:Finset ABCQuad)(hSub:S⊆(Y×ˢY)×ˢ(X×ˢX))
    (hMiss:((((Y×ˢY)×ˢ(X×ˢX))\S).card:ℝ)≤κ*(((Y×ˢY)×ˢ(X×ˢX)).card:ℝ))
    (hS:abcSlopeNC (delta n) s L S (abcQuadSlope (delta n)))
    (hGap:1344*K^2*A.card*(delta n)^s*(((n+1:ℝ)^2*L*(B*D)*32^s)*((X.card:ℝ)*Y.card)^2/κ)
        < (((X.card:ℝ)*Y.card)/(8*K))^2):
    ∃c∈abcPhysical (delta n) Y,K*A.card<spN (delta n) (A+abcDil c (abcPhysical (delta n) X)) := by
  let d:=delta n
  have hd:=delta_pos n
  let Z:Finset ABCQuad:=(Y×ˢY)×ˢ(X×ˢX)
  obtain ⟨G,hG,hBad,hGood⟩:=abc_product_robust n hs hst hL hB hD hκ X Y hX hY hXnc hYnc S hSub hS
  have hGZ:G⊆Z:=hG.trans hSub
  have hCard:(Z\G).card=(Z\S).card+(S\G).card:=by
    rw [Finset.card_sdiff_of_subset hGZ,Finset.card_sdiff_of_subset hSub,Finset.card_sdiff_of_subset hG]
    change Z.card-G.card=Z.card-S.card+(S.card-G.card)
    have hSZ:S.card≤Z.card:=Finset.card_le_card (show S⊆Z from hSub)
    have hGS:G.card≤S.card:=Finset.card_le_card hG
    have hGZc:G.card≤Z.card:=Finset.card_le_card hGZ
    omega
  have hTot:((Z\G).card:ℝ)≤2*κ*Z.card:=by
    rw [hCard,Nat.cast_add]
    have hSCard:(S.card:ℝ)≤Z.card:=by exact_mod_cast Finset.card_le_card hSub
    exact (add_le_add hMiss (hBad.trans (mul_le_mul_of_nonneg_left hSCard hκ.le))).trans_eq (by ring)
  have hTot':((((Y×ˢY)×ˢ(X×ˢX))\G).card:ℝ)≤(2*κ)*(Y×ˢY).card*(X×ˢX).card:=by
    change ((Z\G).card:ℝ)≤_
    simpa only [Z,Finset.card_product,Nat.cast_mul,mul_assoc] using hTot
  obtain ⟨v,hv,hvBad⟩:=abc_quad_select_dec (Y×ˢY) (X×ˢX) (hYne.product hYne) G hTot'
  let c₁:=d*(v.1:ℝ)
  let c₂:=d*(v.2:ℝ)
  let F:Finset (ℤ×ℤ):=(X×ˢX).filter (fun w=>(v,w)∉G)
  let E:Finset (ℝ×ℝ):=F.image (fun w=>(d*(w.1:ℝ),d*(w.2:ℝ)))
  have hc₁:c₁∈abcPhysical d Y:=Finset.mem_image_of_mem _ (Finset.mem_product.mp hv).1
  have hc₂:c₂∈abcPhysical d Y:=Finset.mem_image_of_mem _ (Finset.mem_product.mp hv).2
  have hE:(E.card:ℝ)≤((abcPhysical d X).card:ℝ)^2/(8*K):=by
    have hC:(E.card:ℝ)≤F.card:=by exact_mod_cast (Finset.card_image_le (s:=F) (f:=fun w=>(d*(w.1:ℝ),d*(w.2:ℝ))))
    rw [abcPhysical_card hd]
    have hV:(F.card:ℝ)≤(2*κ)*(X.card:ℝ)^2:=by simpa only [F,Finset.card_product,Nat.cast_mul,pow_two] using hvBad
    exact hC.trans (hV.trans ((mul_le_mul_of_nonneg_right hκK (by positivity)).trans_eq (by ring)))
  have hXpos:0<(X.card:ℝ):=by exact_mod_cast hXne.card_pos
  have hYpos:0<(Y.card:ℝ):=by exact_mod_cast hYne.card_pos
  refine abc_weak_from_expansion hd hK A (abcPhysical d X) (abcPhysical d Y) hA
    (hXne.image _) (hYne.image _) hSep c₁ c₂ hc₁ hc₂ E hE ?_
  intro b hb b' hb' hbad C' hC' hC
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨x',hx',rfl⟩:=Finset.mem_image.mp hb'
  have hq:(v,(x,x'))∈G:=by
    by_contra hn
    have hw:(x,x')∈F:=Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hx'⟩,hn⟩
    exact hbad (Finset.mem_image_of_mem _ hw)
  let Y':=Y.filter (fun y:ℤ=>d*(y:ℝ)∈C')
  have hYs:Y'⊆Y:=Finset.filter_subset _ _
  have hPhy:abcPhysical d Y'=C':=by
    ext c;constructor
    · intro hc
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp hy).2
    · intro hc
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp (hC' hc)
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hc⟩,rfl⟩
  have hCardY':Y'.card=C'.card:=by rw[←hPhy,abcPhysical_card hd]
  have hCY:(Y.card:ℝ)/(8*K)≤Y'.card:=by
    rw [hCardY']
    have hYphys:(abcPhysical d Y).card=Y.card:=abcPhysical_card (d:=d) hd Y
    rw [hYphys] at hC
    exact hC
  have HH:=hGood (v,(x,x')) hq Y' hYs
  rw [hPhy] at HH
  have H0:((X.card:ℝ)*Y.card)/(8*K)≤(X.card:ℝ)*Y'.card:=by
    have H:=mul_le_mul_of_nonneg_left hCY hXpos.le
    exact (show ((X.card:ℝ)*Y.card)/(8*K)=(X.card:ℝ)*(Y.card/(8*K)) by ring) ▸ H
  have H1:(((X.card:ℝ)*Y.card)/(8*K))^2≤((X.card:ℝ)*Y'.card)^2:=
    pow_le_pow_left₀ (by positivity) H0 2
  let M:=spN d (abcDil (d*(x':ℝ)-d*(x:ℝ)) C'+abcDil c₁ (abcPhysical d X)+abcDil c₂ (abcPhysical d X))
  have hHH:((X.card:ℝ)*Y'.card)^2≤M*d^s*(((n+1:ℝ)^2*L*(B*D)*32^s)*((X.card:ℝ)*Y.card)^2/κ):=HH
  change 1344*K^2*A.card<M
  by_contra hn
  have hUpper:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_of_not_gt hn) (Real.rpow_nonneg hd.le s))
    (show 0≤(((n+1:ℝ)^2*L*(B*D)*32^s)*((X.card:ℝ)*Y.card)^2/κ) by positivity)
  exact (not_lt_of_ge (H1.trans (hHH.trans hUpper))) hGap

end
end R532.OS29
