module

public import R543.ActualCommonCentralFlattening

@[expose] public section

namespace R543.Actual
open R339.Actual R339.CSWZ Finset Filter MeasureTheory Set
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

theorem commonSpread_mono_constant {d j:ℕ}{P:Finset (Param d)}
    {u:Param d→ℝ}{β κ C C':ℝ} (h:C ≤ C')(H:commonSpread P u j β κ C):
    commonSpread P u j β κ C' := by
  intro Q hQ I hI hs
  exact (H Q hQ I hI hs).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _))

theorem affine_commonSpread {d j k:ℕ}(P:Finset (Param d))(u:Param d→ℝ)(t:Param d)
    (β κ C:ℝ) (hκ:0 ≤ κ)(hC:0 ≤ C)(H:commonSpread P u j β κ C):
    commonSpread (P.image (affineGridMap (dyScale k) t)) (affineWeight (dyScale k) t u)
      (j+k) β κ (C*(2:ℝ)^(κ*(k:ℝ))) := by
  intro Q hQ I hI hSing
  let f := affineGridMap (dyScale k) t
  let Q0 := P.filter fun x=>f x∈Q
  have hEq:Q0.image f=Q := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hQ hy)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  let U := I.filter fun i=>k ≤ i
  let V := I.filter fun i=>¬(k ≤ i)
  let I0 := U.image fun i=>i-k
  have hUV:U.card+V.card=I.card := Finset.card_filter_add_card_filter_not (s := I) (fun i=>k ≤ i)
  have hVc:V.card ≤ k := by
    rw [←Finset.card_range k]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hi).2)
  have hInj:Set.InjOn (fun i:ℕ=>i-k) (U:Set ℕ) := by
    intro i hi l hl he
    have hi':k ≤ i := (Finset.mem_filter.mp hi).2
    have hl':k ≤ l := (Finset.mem_filter.mp hl).2
    change i-k=l-k at he
    omega
  have hI0c : I0.card=U.card := Finset.card_image_of_injOn hInj
  have hI0 : I0⊆Finset.range (j+1) := by
    intro i hi
    obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hi
    have hL := (Finset.mem_filter.mp hl).2
    have hmax := Finset.mem_range.mp (hI (Finset.mem_filter.mp hl).1)
    exact Finset.mem_range.mpr (by omega)
  have hS0 : ∀i∈I0,∀x∈Q0,actualSingular (Q0:Set (Param d)) x (dyScale i) β := by
    intro i hi x hx
    obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hi
    have hL:k ≤ l := (Finset.mem_filter.mp hl).2
    have hS := hSing l (Finset.mem_filter.mp hl).1 (f x) (Finset.mem_filter.mp hx).2
    rw [←hEq] at hS
    have he:dyScale l=dyScale k*dyScale (l-k) := by rw [←dyScale_add_nat,Nat.add_sub_of_le hL]
    rw [he] at hS
    exact affine_singular_pullback Q0 (dyScale_pos _) t x (dyScale (l-k)) β (dyScale_pos _) hS
  have hM := H Q0 (Finset.filter_subset _ _) I0 hI0 hS0
  rw [←hEq,affine_weight_sum (dyScale_pos _) t Q0 u]
  refine hM.trans ?_
  rw [mul_assoc,←Real.rpow_add (by norm_num:0 < (2:ℝ))]
  apply mul_le_mul_of_nonneg_left ?_ hC
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hZ : (I.card:ℝ) ≤ (I0.card:ℝ)+k := by
    exact_mod_cast (show I.card≤I0.card+k by omega)
  nlinarith [mul_le_mul_of_nonneg_left hZ hκ]

theorem actual_all_dyadic_common_flattening {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0 < d)(b:OrthonormalBasis (Fin d) ℝ E)
    (α β κ:ℝ)(hα:0 ≤ α)(hαd:α < d)(hβ:0 < β)(hκ:0 < κ):
    ∃ε:ℝ,0 < ε ∧ ∀R:ℕ, ∃J:ℕ,∀j ≥ J,
      ∀A B:Finset (Param d),A.Nonempty→B.Nonempty→
      GridPoints (dyScale j) A→GridPoints (dyScale j) B→
      (∀x∈A,∀i,|x i| ≤ (R:ℝ))→(∀x∈B,∀i,|x i| ≤ (R:ℝ))→
      (A.card:ℝ) ≤ (dyScale j)^(-α)→
      ∀u v:Param d→ℝ,(∀x∈A,0 ≤ u x)→(∀x∈B,0 ≤ v x)→
      (∑x∈A,u x=1)→(∑x∈B,v x=1)→
      commonSpread B v j β κ ((dyScale j)^(-2*ε))→
      finiteL2 (A+B) (finiteConv A B u v) < (dyScale j)^ε*finiteL2 A u := by
  obtain ⟨L,hLmin,hL12,ε0,hε0,n0,H⟩ := actual_central_common_flattening hd hd0 b α β κ hα hαd hβ hκ 12
  have hL:0 < L := by omega
  let ε := ε0/4
  have hε:0 < ε := by unfold ε;positivity
  refine ⟨ε,hε,?_⟩
  intro R
  have hDecay:Tendsto (fun k:ℕ=>dyScale k*(R:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,zero_mul] using (dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).mul_const (R:ℝ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hDecay.eventually (gt_mem_nhds (by norm_num:0 < (1/6:ℝ))))
  let K := L*(M+1)
  let C:ℝ := (2:ℝ)^(κ*(K:ℝ))
  have hTail:∀ᶠ j:ℕ in atTop,C*(dyScale j)^ε0 < 1 := 
    ((dyScale_pos_power_zero hε0).const_mul C).eventually (gt_mem_nhds (by simp:C*0 < 1))
  obtain ⟨J0,hJ0⟩ := eventually_atTop.mp hTail
  refine ⟨max J0 (L*n0)+1,?_⟩
  intro j hj A B hA hB hAg hBg hAB hBB hAc u v hu hv hmu hmv hSpread
  let n := j/L+M+1
  let k := L*n-j
  have hRound := dyadic_round_up_blocks L M j hL
  change j+k=L*n∧M ≤ k∧k ≤ K at hRound
  obtain ⟨hEq,hMk,hkK⟩ := hRound
  have hj0:0 < j := by omega
  have hn:n0 ≤ n := by
    have hN:n0 ≤ j/L := (Nat.le_div_iff_mul_le hL).mpr (by rw [Nat.mul_comm];omega)
    unfold n
    omega
  let δ := dyScale j
  let δ' := baseScale L n
  let a := dyScale k
  let t:Param d := fun _=>1/2
  let f := affineGridMap a t
  let A' := A.image f
  let B' := B.image f
  let u' := affineWeight a t u
  let v' := affineWeight a t v
  have ha:0 < a := dyScale_pos _
  have hδ:0 < δ := dyScale_pos _
  have hδ':0 < δ' := baseScale_pos _ _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hScale:δ' ≤ δ := (dyScale_le j (L*n) (by omega))
  have hGridEq:dyScale (j+k)=δ' := by unfold δ' baseScale;rw [hEq]
  have hBox:a*R ≤ 1/6 := (hM k hMk).le
  have hA'n:A'.Nonempty := hA.image _
  have hB'n:B'.Nonempty := hB.image _
  have hA'g:GridPoints δ' A' := by
    rw [←hGridEq]
    exact affine_dyadic_grid_centered A hAg (by omega)
  have hB'g:GridPoints δ' B' := by
    rw [←hGridEq]
    exact affine_dyadic_grid_centered B hBg (by omega)
  have hA'Box:∀x∈A',∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3 := centered_affine_box ha hBox A hAB
  have hB'Box:∀x∈B',∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3 := centered_affine_box ha hBox B hBB
  have hA'c:(A'.card:ℝ) ≤ δ'^(-α) := by
    have hEq':A'.card=A.card := Finset.card_image_of_injective _ (affineGridMap_inj ha t)
    rw [hEq']
    exact hAc.trans (Real.rpow_le_rpow_of_nonpos hδ' hScale (by linarith only [hα]))
  have hMu:∑x∈A',u' x=1 := (affine_weight_sum ha t A u).trans hmu
  have hMv:∑x∈B',v' x=1 := (affine_weight_sum ha t B v).trans hmv
  have hSpread':commonSpread B' v' (L*n) β κ (δ'^(-2*ε0)) := by
    have hS := affine_commonSpread (k := k) B v t β κ (δ^(-2*ε)) hκ.le (Real.rpow_nonneg hδ.le _) hSpread
    rw [hEq] at hS
    apply commonSpread_mono_constant _ hS
    have hkR:(k:ℝ) ≤ (K:ℝ) := by exact_mod_cast hkK
    have hC:(2:ℝ)^(κ*(k:ℝ)) ≤ C := Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hkR hκ.le)
    have hC':C ≤ δ^(-ε0) := by
      rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
      exact (hJ0 j (by omega)).le
    calc
      _ ≤ δ^(-2*ε)*C := mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hδ.le _)
      _ ≤ δ^(-2*ε)*δ^(-ε0) := mul_le_mul_of_nonneg_left hC' (Real.rpow_nonneg hδ.le _)
      _=δ^(-2*ε-ε0) := by rw [←Real.rpow_add hδ] <;> congr 1 <;> ring
      _ ≤ δ^(-2*ε0) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ε;linarith only [hε0])
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hδ' hScale (by linarith only [hε0])
  have hResult := H n hn A' B' hA'n hB'n hA'g hB'g hA'Box hB'Box hA'c u' v'
    (affine_weight_nonneg ha t A u hu) (affine_weight_nonneg ha t B v hv) hMu hMv hSpread'
  change finiteL2 (A.image f+B.image f) (finiteConv (A.image f) (B.image f) u' v') < δ'^ε0*finiteL2 (A.image f) u' at hResult
  change finiteL2 ((A.image (affineGridMap a t))+(B.image (affineGridMap a t)))
    (finiteConv (A.image (affineGridMap a t)) (B.image (affineGridMap a t)) (affineWeight a t u) (affineWeight a t v))  <  δ'^ε0*finiteL2 (A.image (affineGridMap a t)) (affineWeight a t u) at hResult
  rw [affine_conv_l2_invariant ha,affine_l2_invariant ha] at hResult
  exact hResult.trans_le (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow hδ'.le hScale hε0.le).trans
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ε;linarith only [hε0]))) (finiteL2_nonneg _ _))
end
end R543.Actual
