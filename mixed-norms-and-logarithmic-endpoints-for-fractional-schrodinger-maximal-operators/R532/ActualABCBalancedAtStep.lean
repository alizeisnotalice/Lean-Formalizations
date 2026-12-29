module
public import R532.ActualABCUniformStep
public import R532.ActualABCLargePlunnecke
@[expose] public section
namespace R532
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 2000000
variable {G:Type*}[AddCommGroup G]
theorem abc_balanced_step (B:Finset G)(hB:B.Nonempty)(F:Finset (G×G))(hF:F⊆B×ˢB)
    {d L:ℝ}(hd:0<d)(hd1:d≤1)(hL:0<L)
    (hDense:d*(B.card:ℝ)^2≤F.card)(hSize:((abcDiffImage F).card:ℝ)≤L*B.card):
    ∃U⊆B,d^2*(B.card:ℝ)/4≤U.card ∧
      ((U+U-U).card:ℝ)≤(65536*L^3/d^10)^3*(256/d^4)^2*B.card:=by
  let E(a b:G):Prop:=(a,-b)∈F
  let H:=(B×ˢ(-B)).filter (fun p=>E p.1 p.2)
  have hEq:H=F.image (fun p:G×G=>(p.1,-p.2)):=by
    ext p
    simp only [H,Finset.mem_filter,Finset.mem_product,Finset.mem_image,E,Finset.mem_neg]
    constructor
    · rintro ⟨⟨hp,hq⟩,h⟩
      exact ⟨(p.1,-p.2),h,by simp⟩
    · rintro ⟨q,hq,he⟩
      rw[←he]
      have h:=Finset.mem_product.mp (hF hq)
      exact ⟨⟨h.1,by simpa using h.2⟩,by simpa using hq⟩
  have hInj:Function.Injective (fun p:G×G=>(p.1,-p.2)):=by
    intro p q h
    have h₁:p.1=q.1:=by simpa using congrArg Prod.fst h
    have h₂:-p.2 = -q.2:=by simpa using congrArg Prod.snd h
    exact Prod.ext h₁ (neg_injective h₂)
  have hCard:H.card=F.card:=by rw[hEq,Finset.card_image_of_injective _ hInj]
  have hEdge:bsgEdgeCount B (-B) E=F.card:=by
    rw[←hCard]
    simp only [bsgEdgeCount,H,bsgNbrB,bsgCard_filter_real,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h:E a b <;> simp [h]
  have hSum:bsgRestrictedSum B (-B) E=abcDiffImage F:=by
    ext z
    simp only [bsgRestrictedSum,Finset.mem_image,Finset.mem_filter,Finset.mem_product,Finset.mem_neg,E,abcDiffImage]
    constructor
    · rintro ⟨p,⟨_,hp⟩,he⟩
      exact ⟨(p.1,-p.2),hp,by simpa [sub_eq_add_neg] using he⟩
    · rintro ⟨p,hp,he⟩
      have h:=Finset.mem_product.mp (hF hp)
      exact ⟨(p.1,-p.2),⟨⟨h.1, by simpa using h.2⟩,by simpa using hp⟩,by simpa [sub_eq_add_neg] using he⟩
  have hNeg:(-B).Nonempty:=by simpa using hB
  have hNegCard:(-B).card=B.card:=Finset.card_neg B
  have hDense':d*(B.card:ℝ)*((-B).card:ℝ)≤bsgEdgeCount B (-B) E:=by
    rw[hEdge,hNegCard];nlinarith only[hDense]
  obtain ⟨U,V,hU,hV,hUc,hVc,hUV⟩:=bsgRestrictedSum_actual B (-B) E hB hNeg hd hd1 hDense'
  rw[hNegCard] at hVc hUV
  rw[hSum] at hUV
  have hb:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hv:0<(V.card:ℝ):=(by positivity : 0<d^4*(B.card:ℝ)/256).trans_le hVc
  have hVne:V.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hv)
  let C:=65536*L^3/d^10
  have hUVbound:((U+V).card:ℝ)≤C*B.card:=by
    have hS3:=pow_le_pow_left₀ (show 0≤((abcDiffImage F).card:ℝ) by positivity) hSize 3
    apply (le_of_mul_le_mul_right ?_ (show 0<d^10*(B.card:ℝ)*(B.card:ℝ)/65536 by positivity))
    refine hUV.trans (hS3.trans_eq ?_)
    dsimp[C];field_simp
  have hP:=Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hVne U 2 1
  have hP':((U+U-U).card:ℝ)≤(((V+U).card:ℝ)/V.card)^3*V.card:=by
    have H:((U+U-U).card:ℚ≥0)≤(((V+U).card:ℚ≥0)/V.card)^3*V.card:=by simpa [two_nsmul,one_nsmul] using hP
    have HH := NNRat.cast_mono (K:=ℝ) H
    simpa using HH
  have hPmul:((U+U-U).card:ℝ)*(V.card:ℝ)^2≤((U+V).card:ℝ)^3:=by
    have H:=mul_le_mul_of_nonneg_right hP' (show 0≤(V.card:ℝ)^2 by positivity)
    rw[add_comm V U] at H
    convert H using 1
    field_simp
  refine ⟨U,hU,hUc,?_⟩
  apply (le_of_mul_le_mul_right ?_ (show 0<(d^4*(B.card:ℝ)/256)^2 by positivity))
  have hVc2:=pow_le_pow_left₀ (show 0≤d^4*(B.card:ℝ)/256 by positivity) hVc 2
  have hUV3:=pow_le_pow_left₀ (show 0≤((U+V).card:ℝ) by positivity) hUVbound 3
  calc
    _≤((U+U-U).card:ℝ)*(V.card:ℝ)^2:=mul_le_mul_of_nonneg_left hVc2 (by positivity)
    _≤_:=hPmul
    _≤_:=hUV3
    _=_:=by dsimp[C];field_simp
end
end R532
