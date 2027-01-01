module
public import R604.HelperSignSymbol
public import R604.ActualSamplingGoodMonotone

@[expose] public section
namespace R604
open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actualComplexSign_mul (x y:ℝ):actualComplexSign (x*y)=actualComplexSign x*actualComplexSign y:=by
  rcases lt_trichotomy x 0 with hx|rfl|hx <;> rcases lt_trichotomy y 0 with hy|rfl|hy
  · rw [actualComplexSign_pos (mul_pos_of_neg_of_neg hx hy),actualComplexSign_neg hx,actualComplexSign_neg hy];norm_num
  · simp [actualComplexSign_zero]
  · rw [actualComplexSign_neg (mul_neg_of_neg_of_pos hx hy),actualComplexSign_neg hx,actualComplexSign_pos hy];norm_num
  · simp [actualComplexSign_zero]
  · simp [actualComplexSign_zero]
  · simp [actualComplexSign_zero]
  · rw [actualComplexSign_neg (mul_neg_of_pos_of_neg hx hy),actualComplexSign_pos hx,actualComplexSign_neg hy];norm_num
  · simp [actualComplexSign_zero]
  · rw [actualComplexSign_pos (mul_pos hx hy),actualComplexSign_pos hx,actualComplexSign_pos hy];norm_num

theorem actualChainExtended_nonzero_at {n:ℕ}{a c:ℝ}(D:FiberChainData n a c)(hac:a<c)
    (j:ℕ)(hj:j≤D.b){u:ℝ}(hu:u∈Icc a c):chainExtended D j u≠0:=by
  intro h
  have H:=chainExtended_pivot D hac j hj hu
  rw [h] at H
  have H':D.sign j=0:=H.symm
  have H'':=D.sign_unit j hj
  rw [H',abs_zero] at H''
  norm_num at H''

theorem actualSign_closed_interval {f:ℝ→ℝ}(hf:Continuous f){a c t e:ℝ}(hac:a<c)
    (ht:t∈Icc a c)(he:e∈Icc a c)(hz:∀u∈Ioo a c,f u≠0)(htz:f t≠0)(hez:f e≠0):
    actualComplexSign (f t)=actualComplexSign (f e):=by
  obtain ⟨σ,hσ,hB⟩:=chainSign_on_closed hf hac hz
  have ht' := hB t ht
  have he' := hB e he
  rcases hσ with h|h
  · rw [h,one_mul] at ht' he'
    rw [actualComplexSign_pos (lt_of_le_of_ne ht' (Ne.symm htz)),
      actualComplexSign_pos (lt_of_le_of_ne he' (Ne.symm hez))]
  · rw [h,neg_one_mul] at ht' he'
    have htNeg:f t<0:=lt_of_le_of_ne (by linarith) htz
    have heNeg:f e<0:=lt_of_le_of_ne (by linarith) hez
    rw [actualComplexSign_neg htNeg,actualComplexSign_neg heNeg]

/-- The signs at the original label and at the very same nearest
marker coincide on the true good frequencies, after removing only
the finite set of null endpoint hyperplanes. -/
theorem actual_marker_signs_stable {n s:ℕ}{a c t ρ e:ℝ}
    (D:Fin s→FiberChainData n a c)(hac:a<c)(ht:t∈Ioo a c)
    (hρ:0<ρ)(hBoundary:ρ≤markerDistance a c t)(he:e∈Icc (t-ρ) (t+ρ)):
    ∀ᵐξ:Ambient n∂volume,ξ∉actualFiberMarkBad D t ρ→
      ∀i:Fin s,actualComplexSign ⟪ξ,chainExtended (D i) 0 t⟫_ℝ=
        actualComplexSign ⟪ξ,chainExtended (D i) 0 e⟫_ℝ:=by
  have hI:Icc (t-ρ) (t+ρ)⊆Icc a c:=by
    apply Icc_subset_Icc
    · linarith [hBoundary.trans (min_le_left (t-a) (c-t))]
    · linarith [hBoundary.trans (min_le_right (t-a) (c-t))]
  have hE:∀ᵐξ:Ambient n∂volume,∀i:Fin s,⟪ξ,chainExtended (D i) 0 e⟫_ℝ≠0:=by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    simpa only [not_not] using actual_hyperplane_null _ (actualChainExtended_nonzero_at (D i) hac 0 (Nat.zero_le _) (hI he))
  filter_upwards [hE] with ξ hξ hGood i
  have hF:Continuous (fun u=>⟪ξ,chainExtended (D i) 0 u⟫_ℝ):=
    continuous_const.inner (chainExtended_continuous (D i) hac 0)
  have hz:∀u∈Ioo (t-ρ) (t+ρ),⟪ξ,chainExtended (D i) 0 u⟫_ℝ≠0:=by
    intro u hu huZ
    have hJ:u∈Ioo a c:=⟨by linarith [hBoundary.trans (min_le_left (t-a) (c-t)),hu.1],
      by linarith [hBoundary.trans (min_le_right (t-a) (c-t)),hu.2]⟩
    exact hGood ⟨u,⟨hJ,i,0,Nat.zero_le _,huZ⟩,abs_lt.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  have ht':t∈Ioo (t-ρ) (t+ρ):=⟨by linarith,by linarith⟩
  exact actualSign_closed_interval hF (by linarith) (Ioo_subset_Icc_self ht') he hz (hz t ht') (hξ i)

theorem actual_marker_sign_product_stable {n s:ℕ}{a c t ρ e:ℝ}
    (D:Fin s→FiberChainData n a c)(hac:a<c)(ht:t∈Ioo a c)
    (hρ:0<ρ)(hBoundary:ρ≤markerDistance a c t)(he:e∈Icc (t-ρ) (t+ρ)):
    ∀ᵐξ:Ambient n∂volume,ξ∉actualFiberMarkBad D t ρ→
      (actualDirectionalSignProduct (fun i=>chainExtended (D i) 0 t)).value ξ=
        (actualDirectionalSignProduct (fun i=>chainExtended (D i) 0 e)).value ξ:=
  (actual_marker_signs_stable D hac ht hρ hBoundary he).mono
    (fun ξ h hG=>actualDirectionalSignProduct_stable _ _ ξ (h hG))

end
end R604
