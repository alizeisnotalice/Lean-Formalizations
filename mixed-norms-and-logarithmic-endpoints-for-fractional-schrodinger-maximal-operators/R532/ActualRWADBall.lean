module
public import R532.ActualRWBranchADRegular

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory Finset
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

theorem rwADLower_ball (P:Finset (ℤ×ℤ)) (N:ℕ){t A:ℝ}(ht:0 ≤ t) (ht2:t ≤ 2) (hA:0 < A)
    (h:∀j≤N,∀q∈P.image (rwParent (2^(N-j))),
      (rwScale 2 j)^t*(P.card:ℝ)/A≤((P.filter (fun p=>rwParent (2^(N-j)) p=q)).card:ℝ)):
    ∀z∈rwCellUnion P (rwScale 2 N),∀r:ℝ,rwScale 2 N ≤ r → r ≤ 1 → 
      r^t*(P.card:ℝ)/(16*A) ≤ (rwMeetingCells P (rwScale 2 N) r z).card:=by
  intro z hz r hr hr1
  let δ:=rwScale 2 N
  have hδ:0 < δ:=rwScale_pos (by norm_num) N
  have hr0:0 < r:=hδ.trans_le hr
  obtain ⟨p,hp,hzp⟩:=Set.mem_iUnion₂.mp hz
  obtain ⟨x,hx,rfl⟩:=hzp
  have hPow:∀w:ℝ,0 < w → r ≤ 4*w → r^t ≤16*w^t:=by
    intro w hw hrw
    have H:=Real.rpow_le_rpow hr0.le hrw ht
    rw [Real.mul_rpow (by norm_num) hw.le] at H
    exact H.trans (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) ht2).trans_eq
      (by norm_num [Real.rpow_two])) (Real.rpow_nonneg hw.le _))
  by_cases hsmall:r ≤ 4*δ
  · have H:=h N le_rfl (rwParent 1 p) (by
      simpa only [Nat.sub_self,pow_zero] using (Finset.mem_image_of_mem (rwParent 1) hp))
    simp only [Nat.sub_self,pow_zero,rwParent_one] at H
    have hh:P.filter (fun q=>q=p)={p}:=by
      ext q; simp only [Finset.mem_filter,Finset.mem_singleton];exact ⟨And.right,fun he=>⟨he.symm ▸ hp,he⟩⟩
    rw [hh,Finset.card_singleton,Nat.cast_one] at H
    have hM:p∈rwMeetingCells P δ r (rwComplexPoint x):=
      Finset.mem_filter.mpr ⟨hp,⟨rwComplexPoint x,Set.mem_image_of_mem _ hx,Metric.mem_ball_self hr0⟩⟩
    have hC:1 ≤ ((rwMeetingCells P δ r (rwComplexPoint x)).card:ℝ):=by exact_mod_cast Finset.card_pos.mpr ⟨p,hM⟩
    calc
      _ ≤ δ^t*(P.card:ℝ)/A:=by
        have H':=mul_le_mul_of_nonneg_right (hPow δ hδ hsmall) (Nat.cast_nonneg P.card)
        apply (div_le_iff₀ (show 0 < 16*A by positivity)).2
        field_simp [hA.ne']
        nlinarith only [H']
      _ ≤ 1:=H
      _ ≤ _:=hC
  · obtain ⟨j,hj,hR,hW⟩:=rwActual_dyadic_cover N (show δ ≤ r/4 by linarith only [lt_of_not_ge hsmall]) (by linarith)
    let W:=2^(N-j)
    let w:=rwScale 2 j
    have hw:0 < w:=rwScale_pos (by norm_num) j
    have hW0:0 < W:=by dsimp[W];positivity
    have hEq:(W:ℝ)*δ=w:=rwScale_two_coarse_factor hj
    let q:=rwParent W p
    have hq:q∈P.image (rwParent W):=Finset.mem_image_of_mem _ hp
    have hxq:x∈rwCell w q:=by
      rw [←hEq];exact rwCell_parent hδ hW0 p hx
    have hSub:P.filter (fun a=>rwParent W a=q)⊆rwMeetingCells P δ r (rwComplexPoint x):=by
      intro a ha
      obtain ⟨haP,haQ⟩:=Finset.mem_filter.mp ha
      let v:=rwCellCorner δ a
      have hv:v∈rwCell δ a:=rwCell_lower_mem hδ a
      have hvq:v∈rwCell w q:=by rw [←haQ,←hEq];exact rwCell_parent hδ hW0 a hv
      exact Finset.mem_filter.mpr ⟨haP,⟨rwComplexPoint v,Set.mem_image_of_mem _ hv,
        (rwCell_diameter hw hvq hxq).trans_le (by linarith only [hW])⟩⟩
    have hCa:((P.filter (fun a=>rwParent W a=q)).card:ℝ)≤(rwMeetingCells P δ r (rwComplexPoint x)).card:=by exact_mod_cast Finset.card_le_card hSub
    have hLow:w^t*(P.card:ℝ)/A≤((P.filter (fun a=>rwParent W a=q)).card:ℝ):=h j hj q hq
    calc
      _ ≤ w^t*(P.card:ℝ)/A:=by
        have H':=mul_le_mul_of_nonneg_right (hPow w hw (by linarith only [hR])) (Nat.cast_nonneg P.card)
        apply (div_le_iff₀ (show 0 < 16*A by positivity)).2
        field_simp [hA.ne']
        nlinarith only [H']
      _ ≤ _:=hLow
      _ ≤ _:=hCa

theorem rwBranchLocal_unit {T N c d:ℕ}(hT:0 < T) (hcd:c ≤ d){P:Finset (ℤ×ℤ)}{q p:ℤ×ℤ}
    (hp:p∈rwBranchLocalNodes (2^T) N P c d q):
    rwCell (rwScale 2 (T*(d-c))) p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1:=by
  obtain ⟨h1,h2,h3,h4⟩:=rwBranchLocalNodes_box (by positivity : 0 < 2^T) hp
  let δ:=rwScale 2 (T*(d-c))
  have hδ:0 < δ:=rwScale_pos (by norm_num) _
  have hK:δ*(((2^T)^(d-c):ℕ):ℝ)=1:=by
    unfold δ rwScale
    rw [←pow_mul,Nat.cast_pow,inv_mul_cancel₀ (by positivity)]
  have h2':(p.1:ℝ)+1 ≤ ((2^T)^(d-c):ℕ):=by exact_mod_cast (show p.1+1 ≤ ((2^T)^(d-c):ℕ) by omega)
  have h4':(p.2:ℝ)+1 ≤ ((2^T)^(d-c):ℕ):=by exact_mod_cast (show p.2+1 ≤ ((2^T)^(d-c):ℕ) by omega)
  intro x hx
  exact ⟨⟨(mul_nonneg hδ.le (by exact_mod_cast h1)).trans hx.1.1,hx.1.2.trans_le
    ((mul_le_mul_of_nonneg_left h2' hδ.le).trans_eq hK)⟩,
    ⟨(mul_nonneg hδ.le (by exact_mod_cast h3)).trans hx.2.1,hx.2.2.trans_le
    ((mul_le_mul_of_nonneg_left h4' hδ.le).trans_eq hK)⟩⟩

/-- Complete AD branch of the original local density lemma, for actual
occupied dyadic point squares and all Euclidean ball radii. -/
theorem rwBranchLocal_linear_ball {T N c d:ℕ}(hT:0 < T) (hcd:c < d) (hd:d ≤ N)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:∀r ≤ N,rwUniformAt P ((2^T)^(N-r))) {q:ℤ×ℤ}(hq:q∈rwBranchNodes (2^T) N P c)
    {ε:ℝ}(hLin:rwBranchLinear (rwBranchActualProfile (2^T) N P) ε c d)
    (ht:0 ≤ rwBranchSlope (rwBranchActualProfile (2^T) N P) c d)
    (ht2:rwBranchSlope (rwBranchActualProfile (2^T) N P) c d ≤ 2):
    let L:=rwBranchLocalNodes (2^T) N P c d q
    let t:=rwBranchSlope (rwBranchActualProfile (2^T) N P) c d
    let δ:=rwScale 2 (T*(d-c))
    let A:=(1/((2^T:ℕ):ℝ))^(-ε*((d:ℝ)-c))*(2:ℝ)^(2*T)
    rwBallDensity L δ t (100*A)∧
    (∀z∈rwCellUnion L δ,∀r:ℝ,δ ≤ r → r ≤ 1 → 
      r^t*(L.card:ℝ)/(16*A) ≤ (rwMeetingCells L δ r z).card)∧
    rwADRegularParent L (T*(d-c)) t (A^2):=by
  intro L t δ A
  obtain ⟨hU',hL'⟩:=rwBranchLocal_linear_dyadic hT hcd hd hP hU hq hLin ht ht2
  have hA:0 < A:=by unfold A;positivity
  exact ⟨rwADUpper_ball L _ ht ht2 hA.le hU',rwADLower_ball L _ ht ht2 hA hL',
    rwBranchLocal_linear_regular hT hcd hd hP hU hq hLin ht ht2⟩

end
end R532
