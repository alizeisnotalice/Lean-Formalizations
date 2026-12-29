module
public import R532.ActualOSProductSlopeGeometry
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spRelNC (δ H κ:ℝ)(X:Finset ℝ):Prop:=
  ∀r≥δ,∀x∈X,((X.filter (fun y=>|x-y| ≤ r)).card:ℝ) ≤ H*r^κ*X.card

theorem spRelNC_mono_factor {δ H H' κ:ℝ}{X:Finset ℝ}(hδ:0 < δ)(hH:H ≤ H')
    (hX:spRelNC δ H κ X):spRelNC δ H' κ X:=by
  intro r hr x hx
  exact (hX r hr x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH
    (Real.rpow_nonneg (hδ.trans_le hr).le _)) (by positivity))

theorem spRelNC_weaken_exponent {δ H s κ:ℝ}{X:Finset ℝ}(hδ:0 < δ)(hH:1 ≤ H)(hκ:0 ≤ κ)(hks:κ ≤ s)
    (hX:spRelNC δ H s X):spRelNC δ H κ X:=by
  intro r hr x hx
  have hr0:0 < r:=hδ.trans_le hr
  by_cases hr1:r ≤ 1
  · exact (hX r hr x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hks) (by linarith))
      (by positivity))
  · have H1:1 ≤ r^κ:=Real.one_le_rpow (by linarith) hκ
    have H2:1 ≤ H*r^κ:=by nlinarith only [mul_le_mul hH H1 (by norm_num) (by positivity),H1]
    calc
      _ ≤ (X.card:ℝ):=by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ _:=by simpa using mul_le_mul_of_nonneg_right H2 (show 0 ≤ (X.card:ℝ) by positivity)

theorem spDiscreteNC_weaken_exponent {δ ε s κ:ℝ}{X:Finset ℕ}(hδ:0 < δ)(hδ1:δ ≤ 1)(hε:0 ≤ ε)(hκ:0 ≤ κ)(hks:κ ≤ s)
    (hX:spDiscreteNC δ ε s X):spDiscreteNC δ ε κ X:=by
  intro r hr x hx
  have hr0:0 < r:=hδ.trans_le hr
  by_cases hr1:r ≤ 1
  · exact (hX r hr x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hks) (Real.rpow_nonneg hδ.le _))
      (by positivity))
  · have H1:1 ≤ r^κ:=Real.one_le_rpow (by linarith) hκ
    have H0:1 ≤ δ^(-ε):=by
      rw [←Real.rpow_zero δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    have H2:1 ≤ δ^(-ε)*r^κ:=by simpa using mul_le_mul H0 H1 (by norm_num:0 ≤ (1:ℝ)) (Real.rpow_nonneg hδ.le _)
    calc
      _ ≤ (X.card:ℝ):=by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ _:=by simpa using mul_le_mul_of_nonneg_right H2 (show 0 ≤ (X.card:ℝ) by positivity)

theorem spRelNC_subset {δ H D κ:ℝ}{X Y:Finset ℝ}(hδ:0 < δ)(hH:0 ≤ H)(hYX:Y⊆X)
    (hCount:(X.card:ℝ) ≤ D*Y.card)(hX:spRelNC δ H κ X):
    spRelNC δ (H*D) κ Y:=by
  intro r hr y hy
  have hSub:(Y.filter (fun z=>|y-z| ≤ r))⊆X.filter (fun z=>|y-z| ≤ r):=fun z hz=>
    Finset.mem_filter.mpr ⟨hYX (Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩
  have H1:((Y.filter (fun z=>|y-z| ≤ r)).card:ℝ) ≤ ((X.filter (fun z=>|y-z| ≤ r)).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
  calc
    _ ≤ _:=H1
    _ ≤ H*r^κ*X.card:=hX r hr y (hYX hy)
    _ ≤ H*r^κ*(D*Y.card):=mul_le_mul_of_nonneg_left hCount (mul_nonneg hH (Real.rpow_nonneg (hδ.trans_le hr).le _))
    _=_:=by ring

theorem osProduct_slope_NC {δ ε κ L H:ℝ}(hδ:0 < δ)(hκ:0 ≤ κ)(hκ1:κ ≤ 1)(hL:1 ≤ L)
    (Y V:Finset ℕ)(hV:V⊆Y)(q:ℕ→ℝ)
    (hLip:∀x∈V,∀y∈V,|δ*(x:ℝ)-δ*(y:ℝ)| ≤ L^2*|q x-q y|)
    (hY:spDiscreteNC δ ε κ Y)
    (hCount:(Y.card:ℝ) ≤ H*V.card):
    (V.image q).card=V.card ∧
      spRelNC δ (δ^(-ε)*L^2*H) κ (V.image q):=by
  have qInj:Set.InjOn q V:=by
    intro x hx y hy he
    have Hq:=hLip x hx y hy
    rw [he,sub_self,abs_zero,mul_zero] at Hq
    have heq := abs_nonpos_iff.mp Hq
    rw [←mul_sub,mul_eq_zero] at heq
    have H0 : (x:ℝ)=(y:ℝ):=sub_eq_zero.mp (heq.resolve_left hδ.ne')
    exact_mod_cast H0
  have hCard:(V.image q).card=V.card:=Finset.card_image_of_injOn qInj
  refine ⟨hCard,?_⟩
  intro r hr a ha
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
  let F:Finset ℕ:=V.filter (fun y=>|q x-q y| ≤ r)
  let G:Finset ℕ:=Y.filter (fun y:ℕ=>|δ*(x:ℝ)-δ*(y:ℝ)| ≤ L^2*r)
  have hF:(V.image q).filter (fun b=>|q x-b| ≤ r)=F.image q:=by
    ext z;simp only [Finset.mem_filter,Finset.mem_image,F]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,he⟩
      exact ⟨y,⟨hy,he⟩,rfl⟩
    · rintro ⟨y,⟨hy,he⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,he⟩
  have hSub:F⊆G:=by
    intro y hy
    obtain ⟨hyV,hyD⟩:=Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hV hyV,(hLip x hx y hyV).trans (mul_le_mul_of_nonneg_left hyD (sq_nonneg L))⟩
  rw [hF,hCard]
  have hFC:((F.image q).card:ℝ) ≤ G.card:=by exact_mod_cast Finset.card_image_le.trans (Finset.card_le_card hSub)
  have hr0:0 < r:=hδ.trans_le hr
  have hL2:1 ≤ L^2:=one_le_pow₀ hL
  have hR:δ ≤ L^2*r:=hr.trans (by simpa using mul_le_mul_of_nonneg_right hL2 hr0.le)
  have hPow:(L^2)^κ ≤ L^2:=by
    calc
      _ ≤ (L^2)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hL2 hκ1
      _=_:=Real.rpow_one _
  calc
    _ ≤ _:=hFC
    _ ≤ δ^(-ε)*(L^2*r)^κ*Y.card:=hY _ hR x (hV hx)
    _=δ^(-ε)*(L^2)^κ*r^κ*Y.card:=by rw [Real.mul_rpow (sq_nonneg L) hr0.le];ring
    _ ≤ δ^(-ε)*L^2*r^κ*(H*V.card):=by
      apply mul_le_mul _ hCount (by positivity) (by positivity)
      gcongr
    _=_:=by ring

end
end R532
