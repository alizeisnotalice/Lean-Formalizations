module
public import R532.ActualOSProductRobust
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 7000000

theorem spGood_rescaled_translate {n:ℕ}(X:Finset ℝ)(c:ℝ):
    spN (spPowDelta (n+4)) (spDil (1/16) (spTranslate 4 X)+
      spDil c (spDil (1/16) (spTranslate 4 X))) ≤ 
      2*spN (spPowDelta n) (X+ spDil c X):=by
  have he: spDil c (spDil (1/16) (spTranslate 4 X))=
    spDil (1/16) (spDil c (spTranslate 4 X)):=by rw [spDil_comp,spDil_comp,mul_comm c]
  rw [he,←spDil_add,spTranslate_add_dilate]
  rw [show spPowDelta (n+4)=(1/16)*spPowDelta n by rw [spPowDelta_add4];ring]
  rw [spN_scale_exact (by norm_num:(1:ℝ)/16≠0)]
  exact spN_translate _ _ _

def spAllDyadicProperty (σ κ η:ℝ)(n₀:ℕ):Prop:=
  ∀ n≥n₀,∀ A:Finset ℕ,∀ C:Finset ℝ,A.Nonempty→C.Nonempty→
    A⊆Finset.range (2^n)→(∀c∈C,c∈Icc (0:ℝ) 1)→
    (A.card:ℝ) ≤ (2:ℝ)^(σ*(n:ℝ))→
    ((A+A).card:ℝ) ≤ (2:ℝ)^(η*(n:ℝ))*A.card→
    spDiscreteNC (spPowDelta n) η κ A→spSlopeNC (spPowDelta n) η κ C→
    ∃c∈C,(2:ℝ)^(η*(n:ℝ))*(A.card:ℝ) < 
      spN (spPowDelta n) (spPhysicalGrid (spPowDelta n) A+
        spDil c (spPhysicalGrid (spPowDelta n) A))

theorem osProduct_rankone_bridge {n n₀:ℕ}{σ κ η L M:ℝ}(hκ:0 < κ)(hκ1:κ ≤ 1)(hη:0 < η)
    (hL:1000 ≤ L)(hM:0 < M)(hN:n₀ ≤ n+4)(hSP:spAllDyadicProperty σ κ η n₀)
    (hSize:L*M ≤ (2:ℝ)^(σ*((n+4:ℕ):ℝ)))
    (hBudget:2*L^180010 ≤ (2:ℝ)^(η*((n+4:ℕ):ℝ)))
    (X C:Finset ℝ)(hX:X.Nonempty)(hC:C.Nonempty)(hGrid:spIsGrid (spPowDelta n) X)
    (hBox:∀x∈X,x∈Icc (-3:ℝ) 7)(hCBox:∀c∈C,c∈Icc (0:ℝ) 1)
    (hCard:(X.card:ℝ) ≤ L*M)
    (hXNC:spRelNC (spPowDelta n) (L^151) κ X)
    (hCNC:spRelNC (spPowDelta n) (L^1358) κ C)
    (hDub:spN (spPowDelta n) (X+X) ≤ L^180010*spN (spPowDelta n) X)
    (hGood:∀c∈C,spGood (spPowDelta n) (L^180010) X c):False:=by
  let m:=n+4
  let δ:=spPowDelta n
  let δ':=spPowDelta m
  let K:ℝ:=(2:ℝ)^(η*(m:ℝ))
  have hδ:=spPowDelta_pos n
  have hδ' := spPowDelta_pos m
  have hδEq:δ'=δ/16:=spPowDelta_add4 n
  have hL0:0 < L:=by linarith
  have hL1:1 ≤ L:=by linarith
  obtain ⟨A,hABox,hAcard,hAeq⟩:=spSignedGrid_rescale X hGrid hBox
  have hA:A.Nonempty:=Finset.card_pos.mp (by rw [hAcard];exact hX.card_pos)
  have hXcard:spN δ X=X.card:=spIsGrid_card hδ hGrid
  have hAupper:(A.card:ℝ) ≤ (2:ℝ)^(σ*(m:ℝ)):=by rw [hAcard];exact hCard.trans hSize
  have hLoss:(16:ℝ)*L^1358 ≤ K:=by
    calc
      _ ≤ L*L^1358:=mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
      _=L^1359:=by rw [←pow_succ']
      _ ≤ L^180010:=pow_le_pow_right₀ hL1 (by norm_num)
      _ ≤ 2*L^180010:=by linarith only [show 0≤L^180010 by positivity]
      _ ≤ K:=hBudget
  have hLossX:(16:ℝ)*L^151 ≤ K:=(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (show 151 ≤ 1358 by norm_num)) (by norm_num)).trans hLoss
  have hKEquiv:δ'^(-η)=K:=by dsimp[K,δ'];rw [spPowDelta_rpow];congr 1;ring
  have hArel:spRelNC δ' (16*L^151) κ (spPhysicalGrid δ' A):=by
    rw [hAeq,hδEq]
    exact spRelNC_dil16 hδ (by positivity) hκ.le hκ1 _
      (spRelNC_translate 4 X hXNC)
  have hAnc:spDiscreteNC δ' η κ A:=by
    have hF:16*L^151≤δ'^(-η):=by rw [hKEquiv];exact hLossX
    have H:=spRelNC_to_discrete hδ' A (spRelNC_mono_factor hδ' hF hArel)
    exact H
  have hCrel:spRelNC δ' (16*L^1358) κ C:=by
    rw [hδEq]
    exact spRelNC_finer16 hδ (by positivity) hκ.le hκ1 C hCNC
  have hF:16*L^1358≤δ'^(-η):=by rw [hKEquiv];exact hLoss
  have hCrel':spRelNC δ' (δ'^(-η)) κ C:=spRelNC_mono_factor hδ' hF hCrel
  have hCnc:spSlopeNC δ' η κ C:=hCrel'
  have hUpper(c:ℝ)(hc:c∈C):
      spN δ' (spPhysicalGrid δ' A+ spDil c (spPhysicalGrid δ' A)) ≤ K*(A.card:ℝ):=by
    rw [hAeq]
    calc
      _ ≤ 2*spN δ (X+ spDil c X):=spGood_rescaled_translate X c
      _ ≤ 2*(L^180010*spN δ X):=mul_le_mul_of_nonneg_left (hGood c hc) (by norm_num)
      _=(2*L^180010)*(A.card:ℝ):=by rw [hXcard,hAcard];ring
      _ ≤ _:=mul_le_mul_of_nonneg_right hBudget (by positivity)
  have hD:((A+A).card:ℝ) ≤ K*(A.card:ℝ):=by
    rw [←spPhysicalGrid_count hδ',←spPhysicalGrid_add, hAeq]
    have H:=spGood_rescaled_translate (n:=n) X 1
    rw [spDil_one,spDil_one] at H
    calc
      _ ≤ 2*spN δ (X+X):=H
      _ ≤ 2*(L^180010*spN δ X):=mul_le_mul_of_nonneg_left hDub (by norm_num)
      _=(2*L^180010)*(A.card:ℝ):=by rw [hXcard,hAcard];ring
      _ ≤ _:=mul_le_mul_of_nonneg_right hBudget (by positivity)
  obtain ⟨c,hc,hGrow⟩:=hSP m hN A C hA hC hABox hCBox hAupper hD hAnc hCnc
  exact (not_lt_of_ge (hUpper c hc)) hGrow

end
end R532
