module
public import R532.ActualABCStrongReceiver
@[expose] public section
namespace R532.OS29
open Finset Set Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 2000000

def abcQuadPhysical (d:ℝ)(q:ABCQuad):((ℝ×ℝ)×(ℝ×ℝ)):=
  ((d*(q.1.1:ℝ),d*(q.1.2:ℝ)),(d*(q.2.1:ℝ),d*(q.2.2:ℝ)))

theorem abcQuadPhysical_inj {d:ℝ}(hd:0 < d):Function.Injective (abcQuadPhysical d):=by
  intro q r h
  have H:Function.Injective (fun x:ℤ=>d*(x:ℝ)):=by intro a b he;exact_mod_cast (mul_left_cancel₀ hd.ne' he : (a:ℝ)=(b:ℝ))
  exact Prod.ext (Prod.ext (H (congrArg (fun z:((ℝ×ℝ)×(ℝ×ℝ))=>z.1.1) h))
      (H (congrArg (fun z:((ℝ×ℝ)×(ℝ×ℝ))=>z.1.2) h)))
    (Prod.ext (H (congrArg (fun z:((ℝ×ℝ)×(ℝ×ℝ))=>z.2.1) h))
      (H (congrArg (fun z:((ℝ×ℝ)×(ℝ×ℝ))=>z.2.2) h)))

theorem abcQuadPhysical_image (d:ℝ)(X Y:Finset ℤ):
    (((Y×ˢY)×ˢ(X×ˢX)).image (abcQuadPhysical d))=
      (abcPhysical d Y×ˢabcPhysical d Y)×ˢ(abcPhysical d X×ˢabcPhysical d X):=by
  ext z
  constructor
  · intro hz
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨hY,hX⟩:=Finset.mem_product.mp hq
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_product.mp hY).1,Finset.mem_image_of_mem _ (Finset.mem_product.mp hY).2⟩,
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_product.mp hX).1,Finset.mem_image_of_mem _ (Finset.mem_product.mp hX).2⟩⟩
  · rintro hz
    obtain ⟨hY,hX⟩:=Finset.mem_product.mp hz
    obtain ⟨y,hy,he⟩:=Finset.mem_image.mp (Finset.mem_product.mp hY).1
    obtain ⟨y',hy',he'⟩:=Finset.mem_image.mp (Finset.mem_product.mp hY).2
    obtain ⟨x,hx,hf⟩:=Finset.mem_image.mp (Finset.mem_product.mp hX).1
    obtain ⟨x',hx',hf'⟩:=Finset.mem_image.mp (Finset.mem_product.mp hX).2
    exact Finset.mem_image.mpr ⟨((y,y'),(x,x')),Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hy,hy'⟩,Finset.mem_product.mpr ⟨hx,hx'⟩⟩,Prod.ext (Prod.ext he he') (Prod.ext hf hf')⟩

theorem abcQuadPhysical_sdiff_card {d:ℝ}(hd:0 < d)(X Y:Finset ℤ)(G:Finset ABCQuad):
    ((((abcPhysical d Y×ˢabcPhysical d Y)×ˢ(abcPhysical d X×ˢabcPhysical d X))\G.image (abcQuadPhysical d)).card)=
      ((((Y×ˢY)×ˢ(X×ˢX))\G).card):=by
  rw[←abcQuadPhysical_image]
  have he:(((Y×ˢY)×ˢ(X×ˢX)).image (abcQuadPhysical d))\G.image (abcQuadPhysical d)=
        ((((Y×ˢY)×ˢ(X×ˢX))\G).image (abcQuadPhysical d)):=by
    ext z
    constructor
    · intro hz
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp (Finset.mem_sdiff.mp hz).1
      -- use membership in the complement at the same image point
      have hqn:q∉G:=fun h=> (Finset.mem_sdiff.mp hz).2 (Finset.mem_image_of_mem _ h)
      exact Finset.mem_image.mpr ⟨q,Finset.mem_sdiff.mpr ⟨hq,hqn⟩,rfl⟩
    · intro hz
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hz
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hq).1,?_⟩
      intro h
      obtain ⟨r,hr,he⟩:=Finset.mem_image.mp h
      exact (Finset.mem_sdiff.mp hq).2 ((abcQuadPhysical_inj hd he) ▸ hr)
  rw[he,Finset.card_image_of_injective _ (abcQuadPhysical_inj hd)]

/-- Real strong contradiction from actual separated finite radial slope law. -/
theorem abc_strong_of_radial_slopes (n:ℕ){s t u L B D κ p K θ:ℝ}
    (hs:0 ≤ s)(hst:s ≤ t+u)(hL:1 ≤ L)(hB:0 ≤ B)(hD:0 ≤ D)(hκ:0 < κ)(hp:0 < p)(hK:0 < K)
    (hθ:θ=p^8/(512*K))(hκθ:2*κ/θ ≤ p^4/16)
    (A:Finset ℝ)(hA:A.Nonempty)(hSep:∀a∈A,∀b∈A,a≠b→delta n ≤ |a-b|)
    (X Y:Finset ℤ)(hXne:X.Nonempty)(hYne:Y.Nonempty)
    (hX:∀x∈X,delta n*(x:ℝ)∈Icc (0:ℝ) 1)
    (hY:∀y∈Y,delta n*(y:ℝ)∈Icc (1:ℝ) 2)
    (hXnc:abcSlopeNC (delta n) t B X (fun x=>delta n*(x:ℝ)))
    (hYnc:abcSlopeNC (delta n) u D Y (fun y=>delta n*(y:ℝ)))
    (S:Finset ABCQuad)(hSub:S⊆(Y×ˢY)×ˢ(X×ˢX))
    (hMiss:((((Y×ˢY)×ˢ(X×ˢX))\S).card:ℝ) ≤ κ*(((Y×ˢY)×ˢ(X×ˢX)).card:ℝ))
    (hS:abcSlopeNC (delta n) s L S (abcQuadSlope (delta n)))
    (hGap:1344*(16*K/p^4)^2*A.card*(delta n)^s*(((n+1:ℝ)^2*L*(B*D)*32^s)*((X.card:ℝ)*Y.card)^2/κ)
       <  ((p^4/16)*θ*((X.card:ℝ)*Y.card))^2):
    ∃c∈abcPhysical (delta n) Y,¬∃A'⊆A,∃B'⊆abcPhysical (delta n) X,
        p*(A.card:ℝ) ≤ A'.card∧p*((abcPhysical (delta n) X).card:ℝ) ≤ B'.card∧
        spN (delta n) (A'+abcDil c B') ≤ K*A.card:=by
  by_contra hn
  push_neg at hn
  let δ:=delta n
  let Z:Finset ABCQuad:=(Y×ˢY)×ˢ(X×ˢX)
  let Xr:=abcPhysical δ X
  let Yr:=abcPhysical δ Y
  have hd:0 < δ:=delta_pos n
  obtain ⟨G,hG,hBad,hGood⟩:=abc_product_robust_subsets n hs hst hL hB hD hκ X Y hX hY hXnc hYnc S hSub hS
  have hGZ:G⊆Z:=hG.trans hSub
  have hCard:(Z\G).card=(Z\S).card+(S\G).card:=by
    rw[Finset.card_sdiff_of_subset hGZ,Finset.card_sdiff_of_subset hSub,Finset.card_sdiff_of_subset hG]
    change Z.card-G.card=Z.card-S.card+(S.card-G.card)
    have hSZ:S.card≤Z.card:=Finset.card_le_card hSub
    have hGS:G.card≤S.card:=Finset.card_le_card hG
    have hGZc:G.card≤Z.card:=Finset.card_le_card hGZ
    omega
  have hTot:((Z\G).card:ℝ) ≤ 2*κ*Z.card:=by
    rw[hCard,Nat.cast_add]
    have hSCard:(S.card:ℝ) ≤ Z.card:=by exact_mod_cast Finset.card_le_card hSub
    exact (add_le_add hMiss (hBad.trans (mul_le_mul_of_nonneg_left hSCard hκ.le))).trans_eq (by ring)
  let Gr:=G.image (abcQuadPhysical δ)
  have hMr:((((Yr×ˢYr)×ˢ(Xr×ˢXr))\Gr).card:ℝ) ≤ (2*κ)*(Yr.card:ℝ)^2*(Xr.card:ℝ)^2:=by
    rw[abcQuadPhysical_sdiff_card hd X Y G,abcPhysical_card hd,abcPhysical_card hd]
    simpa only[Z,Finset.card_product,Nat.cast_mul,pow_two,mul_assoc] using hTot
  choose Ac hAc Bc hBc hAcard hBcard hSmall using hn
  -- The choices have a proof-indexed domain, extend them outside Yr arbitrarily.
  let A₁(c:ℝ):Finset ℝ:=if h:c∈Yr then Ac c h else ∅
  let B₁(c:ℝ):Finset ℝ:=if h:c∈Yr then Bc c h else ∅
  obtain ⟨c,hc,c',hc',b,hb,b',hb',hgood,T,hT,V,hV,hTl,hVl,hZ⟩:=
    abc_strong_from_rectangles hd hp hK hθ hκθ A Xr Yr hA (hXne.image _) (hYne.image _) hSep A₁ B₁
      (fun c hc=>by simpa[A₁,hc] using hAc c hc)
      (fun c hc=>by simpa[B₁,hc] using hBc c hc)
      (fun c hc=>by simpa[A₁,hc] using hAcard c hc)
      (fun c hc=>by simpa[B₁,hc] using hBcard c hc)
      (fun c hc=>by simpa[A₁,B₁,hc] using hSmall c hc) Gr hMr
  obtain ⟨q,hq,hqeq⟩:=Finset.mem_image.mp hgood
  have hcEq:δ*(q.1.1:ℝ)=c:=congrArg (fun z:((ℝ×ℝ)×(ℝ×ℝ))=>z.1.1) hqeq
  have hc'Eq:δ*(q.1.2:ℝ)=c':=congrArg (fun z:((ℝ×ℝ)×(ℝ×ℝ))=>z.1.2) hqeq
  have hbEq:δ*(q.2.1:ℝ)=b:=congrArg (fun z:((ℝ×ℝ)×(ℝ×ℝ))=>z.2.1) hqeq
  have hb'Eq:δ*(q.2.2:ℝ)=b':=congrArg (fun z:((ℝ×ℝ)×(ℝ×ℝ))=>z.2.2) hqeq
  let X':=X.filter (fun x:ℤ=>δ*(x:ℝ)∈T)
  let Y':=Y.filter (fun y:ℤ=>δ*(y:ℝ)∈V)
  have hX':abcPhysical δ X'=T:=by
    ext z;constructor
    · intro hz;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz;exact (Finset.mem_filter.mp hx).2
    · intro hz;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (hT hz);exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hz⟩,rfl⟩
  have hY':abcPhysical δ Y'=V:=by
    ext z;constructor
    · intro hz;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz;exact (Finset.mem_filter.mp hx).2
    · intro hz;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (hV hz);exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hz⟩,rfl⟩
  have hBound:=hGood q hq X' (Finset.filter_subset _ _) Y' (Finset.filter_subset _ _)
  change _ ≤ spN δ (abcDil (δ*(q.2.2:ℝ)-δ*(q.2.1:ℝ)) (abcPhysical δ Y')+abcDil (δ*(q.1.1:ℝ)) (abcPhysical δ X')+abcDil (δ*(q.1.2:ℝ)) (abcPhysical δ X'))*δ^s* _ at hBound
  rw[hX',hY',hcEq,hc'Eq,hbEq,hb'Eq] at hBound
  rw[←abcPhysical_card hd X',hX',←abcPhysical_card hd Y',hY'] at hBound
  rw[abcPhysical_card hd X] at hTl
  rw[abcPhysical_card hd Y] at hVl
  have hθp:0 < θ:=by rw[hθ];positivity
  have hCardLow:((p^4/16)*θ*((X.card:ℝ)*Y.card))^2 ≤ ((T.card:ℝ)*V.card)^2:=by
    apply pow_le_pow_left₀ (by positivity)
    have HH:=mul_le_mul hTl hVl (by positivity) (by positivity)
    nlinarith only[HH]
  have hU:((T.card:ℝ)*V.card)^2 ≤ 1344*(16*K/p^4)^2*A.card*δ^s*(((n+1:ℝ)^2*L*(B*D)*32^s)*((X.card:ℝ)*Y.card)^2/κ):=
    hBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ (by positivity)) (by positivity))
  exact (not_lt_of_ge (hCardLow.trans hU)) hGap
end
end R532.OS29
