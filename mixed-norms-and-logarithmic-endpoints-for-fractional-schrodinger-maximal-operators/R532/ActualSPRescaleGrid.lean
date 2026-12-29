module
public import R532.ActualOSProductUnitSlopes
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spDil_count {a:ℝ}(ha:a≠0)(X:Finset ℝ):(spDil a X).card=X.card:=by
  unfold spDil
  exact Finset.card_image_of_injective _ (fun x y h=>mul_left_cancel₀ ha h)

theorem spN_scale_exact {δ a:ℝ}(ha:a≠0)(X:Finset ℝ):
    spN (a*δ) (spDil a X)=spN δ X:=by
  unfold spN spGrid spDil
  rw [Finset.image_image]
  congr 1
  apply congrArg (Finset.card : Finset ℤ→ℕ)
  apply Finset.image_congr
  intro x hx
  unfold spFloor
  change ⌊a*x/(a*δ)⌋=⌊x/δ⌋
  rw [mul_div_mul_left _ _ ha]

theorem spPhysicalGrid_card {δ:ℝ}(hδ:0 < δ)(A:Finset ℕ):
    (spPhysicalGrid δ A).card=A.card:=by
  unfold spPhysicalGrid
  exact Finset.card_image_of_injective _ (fun x y h=>by exact_mod_cast mul_left_cancel₀ hδ.ne' h)

theorem spRelNC_to_discrete {δ H κ:ℝ}(hδ:0 < δ)(A:Finset ℕ)
    (hX:spRelNC δ H κ (spPhysicalGrid δ A)):
    ∀r≥δ,∀x∈A,((A.filter (fun y:ℕ=>|δ*(x:ℝ)-δ*(y:ℝ)| ≤ r)).card:ℝ) ≤ H*r^κ*A.card:=by
  intro r hr x hx
  have H:=hX r hr (δ*(x:ℝ)) (Finset.mem_image_of_mem (fun z:ℕ=>δ*(z:ℝ)) hx)
  have hEq: (spPhysicalGrid δ A).filter (fun z=>|δ*(x:ℝ)-z| ≤ r)=
    spPhysicalGrid δ (A.filter (fun y:ℕ=>|δ*(x:ℝ)-δ*(y:ℝ)| ≤ r)):=by
    unfold spPhysicalGrid
    ext z
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,he⟩;exact ⟨y,⟨hy,he⟩,rfl⟩
    · rintro ⟨y,⟨hy,he⟩,rfl⟩;exact ⟨⟨y,hy,rfl⟩,he⟩
  rwa [hEq,spPhysicalGrid_card hδ,spPhysicalGrid_card hδ] at H

theorem spRelNC_dil16 {δ H κ:ℝ}(hδ:0 < δ)(hH:0 ≤ H)(hκ:0 ≤ κ)(hκ1:κ ≤ 1)(X:Finset ℝ)
    (hX:spRelNC δ H κ X):
    spRelNC (δ/16) (16*H) κ (spDil (1/16) X):=by
  intro r hr z hz
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
  have hr0:0 < r:=(by positivity:0 < δ/16).trans_le hr
  have hR:δ ≤ 16*r:=by linarith
  have hEq:(spDil (1/16) X).filter (fun y=>|(1/16)*x-y| ≤ r)=
    spDil (1/16) (X.filter (fun y=>|x-y| ≤ 16*r)):=by
    unfold spDil
    ext z
    simp only [Finset.mem_filter,Finset.mem_image]
    have he(y:ℝ):|(1/16)*x-(1/16)*y| ≤ r↔|x-y| ≤ 16*r:=by
      rw [show (1/16)*x-(1/16)*y=(1/16)*(x-y) by ring,abs_mul,abs_of_nonneg (by norm_num:0 ≤ (1:ℝ)/16)]
      constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,h⟩;exact ⟨y,⟨hy,(he y).1 h⟩,rfl⟩
    · rintro ⟨y,⟨hy,h⟩,rfl⟩;exact ⟨⟨y,hy,rfl⟩,(he y).2 h⟩
  rw [hEq,spDil_count (by norm_num:(1:ℝ)/16≠0),spDil_count (by norm_num:(1:ℝ)/16≠0)]
  have H16:(16:ℝ)^κ ≤ 16:=by
    calc
      _ ≤ (16:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ1
      _=_:=Real.rpow_one _
  calc
    _ ≤ H*(16*r)^κ*X.card:=hX _ hR x hx
    _=(16:ℝ)^κ*(H*r^κ*X.card):=by rw [Real.mul_rpow (by norm_num) hr0.le];ring
    _ ≤ 16*(H*r^κ*X.card):=mul_le_mul_of_nonneg_right H16 (by positivity)
    _=_:=by ring

theorem spRelNC_finer16 {δ H κ:ℝ}(hδ:0 < δ)(hH:0 ≤ H)(hκ:0 ≤ κ)(hκ1:κ ≤ 1)(X:Finset ℝ)
    (hX:spRelNC δ H κ X):
    spRelNC (δ/16) (16*H) κ X:=by
  intro r hr x hx
  have hr0:0 < r:=(by positivity:0 < δ/16).trans_le hr
  have hR:δ ≤ 16*r:=by linarith
  have hSub:(X.filter (fun y=>|x-y| ≤ r))⊆(X.filter (fun y=>|x-y| ≤ 16*r)):=fun y hy=>Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2.trans (by linarith)⟩
  have HC:((X.filter (fun y=>|x-y| ≤ r)).card:ℝ) ≤ (X.filter (fun y=>|x-y| ≤ 16*r)).card:=by exact_mod_cast Finset.card_le_card hSub
  have H16:(16:ℝ)^κ ≤ 16:=by
    calc
      _ ≤ (16:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ1
      _=_:=Real.rpow_one _
  calc
    _ ≤ _:=HC
    _ ≤ H*(16*r)^κ*X.card:=hX _ hR x hx
    _=(16:ℝ)^κ*(H*r^κ*X.card):=by rw [Real.mul_rpow (by norm_num) hr0.le];ring
    _ ≤ 16*(H*r^κ*X.card):=mul_le_mul_of_nonneg_right H16 (by positivity)
    _=_:=by ring

theorem spPowDelta_add4 (n:ℕ):spPowDelta (n+4)=spPowDelta n/16:=by
  unfold spPowDelta
  rw [pow_add]
  norm_num
  ring

/-- Exact conversion of a signed physical dyadic grid in [-3,7] to
the nonnegative unit-grid at spacing δ/16. No point discarded. -/
theorem spSignedGrid_rescale {n:ℕ}(X:Finset ℝ)(hX:spIsGrid (spPowDelta n) X)
    (hBox:∀x∈X,x∈Icc (-3:ℝ) 7):
    ∃A:Finset ℕ,A⊆Finset.range (2^(n+4))∧
      A.card=X.card∧spPhysicalGrid (spPowDelta (n+4)) A=
        spDil (1/16) (spTranslate 4 X):=by
  let δ:=spPowDelta n
  let δ':=spPowDelta (n+4)
  let P:ℤ:=4*2^n
  let U:=spGrid δ X
  let A:=U.image (fun z:ℤ=>(z+P).toNat)
  have hδ:=spPowDelta_pos n
  have hδ':δ'=δ/16:=spPowDelta_add4 n
  have h4:δ*(P:ℝ)=4:=by dsimp[δ,P,spPowDelta];push_cast;field_simp
  have hPos(z:ℤ)(hz:z∈U):0 ≤ z+P:=by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨a,rfl⟩:=hX x hx
    rw [spGrid_floor_mul hδ]
    have H:0 ≤ δ*((a:ℝ)+(P:ℝ)):=by
      have HX: -3 ≤ δ*(a:ℝ):=(hBox _ hx).1
      rw [mul_add,h4];linarith
    have H':(0:ℝ) ≤ (a:ℝ)+(P:ℝ):=nonneg_of_mul_nonneg_right H hδ
    exact_mod_cast H'
  have hUpper(z:ℤ)(hz:z∈U):z+P < (2^(n+4):ℤ):=by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨a,rfl⟩:=hX x hx
    rw [spGrid_floor_mul hδ]
    have H:δ*((a:ℝ)+(P:ℝ)) < 16:=by
      have HX:δ*(a:ℝ) ≤ 7:=(hBox _ hx).2
      rw [mul_add,h4];linarith
    have H16:δ*(2:ℝ)^(n+4)=16:=by dsimp[δ,spPowDelta];rw [pow_add];norm_num <;> field_simp
    have H':(a:ℝ)+(P:ℝ) < (2:ℝ)^(n+4):=lt_of_mul_lt_mul_left (H.trans_eq H16.symm) hδ.le
    exact_mod_cast H'
  have hInj:Set.InjOn (fun z:ℤ=>(z+P).toNat) U:=by
    intro z hz t ht he
    have H1:=Int.toNat_of_nonneg (hPos z hz)
    have H2:=Int.toNat_of_nonneg (hPos t ht)
    change (z+P).toNat=(t+P).toNat at he
    rw [he] at H1
    omega
  have hAcard:A.card=U.card:=Finset.card_image_of_injOn hInj
  have hUcard:U.card=X.card:=by
    have H:=spIsGrid_card hδ hX
    unfold spN at H
    exact_mod_cast H
  refine ⟨A,?_,hAcard.trans hUcard,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hz
    apply Finset.mem_range.mpr
    have H:=hUpper a ha
    rw [←Int.toNat_of_nonneg (hPos a ha)] at H
    exact_mod_cast H
  · have hExact:spLift δ U=X:=spIsGrid_exact hδ hX
    rw [←hExact]
    unfold spPhysicalGrid spDil spTranslate spLift
    rw [Finset.image_image,Finset.image_image,Finset.image_image]
    apply Finset.image_congr
    intro z hz
    have H:(↑((z+P).toNat):ℝ)=(z:ℝ)+(P:ℝ):=by exact_mod_cast Int.toNat_of_nonneg (hPos z hz)
    simp only [Function.comp_apply]
    rw [spPowDelta_add4,H,mul_add]
    change δ/16*(z:ℝ)+δ/16*(P:ℝ)=_
    rw [show δ/16*(P:ℝ)=1/4 by linarith only [h4]]
    ring

end
end R532
