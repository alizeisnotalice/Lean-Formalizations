module
public import R604.ActualMarkerComparisonFamily

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

theorem marker_pad_expansion {n b m:ℕ}(hm:b+1≤m)(U:Fin (b+1)→Ambient n)(A:Fin (b+1)→ℝ)(v:Ambient n)
    (hSum:v=∑j:Fin (b+1),A j • U j):
    ∃U':Fin m→Ambient n,∃A':Fin m→ℝ,v=∑j:Fin m,A' j • U' j∧
      ∀ξ:Ambient n,∀B:ℝ,0≤B→(∀j,|A j*⟪ξ,U j⟫_ℝ|≤B*|⟪ξ,v⟫_ℝ|)→
        ∀j,|A' j*⟪ξ,U' j⟫_ℝ|≤B*|⟪ξ,v⟫_ℝ|:=by
  let U' :=fun j:Fin m=>if h:j.val<b+1 then U ⟨j.val,h⟩ else 0
  let A' :=fun j:Fin m=>if h:j.val<b+1 then A ⟨j.val,h⟩ else 0
  refine ⟨U',A',?_,?_⟩
  · rw [hSum]
    let H:=fun j:ℕ=>if h:j<b+1 then A ⟨j,h⟩ • U ⟨j,h⟩ else (0:Ambient n)
    have hF:∀j:Fin (b+1),A j • U j=H j.val:=fun j=>by unfold H;rw [dif_pos j.isLt]
    have hF':∀j:Fin m,A' j • U' j=H j.val:=by
      intro j;unfold A' U' H;split <;> simp_all
    simp_rw [hF,hF',Fin.sum_univ_eq_sum_range H]
    rw [←Finset.sum_subset (Finset.range_subset_range.mpr hm)]
    intro j hj hj'
    have h:j≥b+1:=by simpa using hj'
    unfold H
    rw [dif_neg (not_lt_of_ge h)]
  · intro ξ B hB hGood j
    by_cases h:j.val<b+1
    · unfold A' U'
      rw [dif_pos h,dif_pos h]
      exact hGood ⟨j.val,h⟩
    · unfold A' U'
      rw [dif_neg h,dif_neg h]
      simp only [zero_mul,abs_zero]
      exact mul_nonneg hB (abs_nonneg _)

/-- A true single normalized chain supplies padded comparison
vectors of a fixed dimension and one common formula choice.
The coefficients are selected before every tested ξ. -/
theorem actual_marker_single_expansion_uniform (m n b:ℕ)(Q:ℕ[X]):
    ∃C:ℝ,0<C∧∃M:ℕ,∀{E:ℕ}
      (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:ℕ→Ambient m→ℝ→Ambient n)
      (A:ℕ→SAExpr ((m+1)+n))
      (hAS:∀j,(A j).size≤E)(hAD:∀j,(A j).degree≤E)
      (hA:∀j,∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
        (A j).holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V∧t∈S y∧v=X j y t),
      ∀y∈V,∀{a c:ℝ}(D:FiberChainData n a c)(hac:a<c)(hb:D.b=b)
        (hDom:Ioo a c⊆S y)(hX:∀j≤D.b,∀t∈Ioo a c,X j y t=D.X j t)
        {K:ℝ}(hK:1≤K)(hQ:K≤((Q.eval E:ℕ):ℝ))(dw:ℕ→ℝ→ℝ)
        (hwDer:∀j<D.b,∀x∈Ioo a c,HasDerivAt (D.w j) (dw j x) x)
        (hRel:∀j<D.b,∀x∈Ioo a c,|dw j x/D.w j x|≤K/markerDistance a c x),
        ∀t∈Ioo a c,∀e∈Icc a c,0< |e-t| → |e-t|≤markerDistance a c t→
          ∃U:Fin n→Ambient n,∃q:Fin n→ℝ,D.X 0 t=∑j:Fin n,q j • U j∧
          ∀ξ:Ambient n,markerMonotone D t e ξ→∀j:Fin n,
            |q j*⟪ξ,U j⟫_ℝ|≤C*((M*(E+1)^M:ℕ):ℝ)*|⟪ξ,D.X 0 t⟫_ℝ|:=by
  obtain ⟨C,hC,H⟩:=actual_lemma_6_1_fixed_dim_full m n b
  obtain ⟨M,hM,hBudget⟩:=marker_full_power_budget m n b Q
  refine ⟨C,hC,M,?_⟩
  intro E V S X A hAS hAD hA y hy a c D hac hb hDom hX K hK hQ dw hwDer hRel t ht e he hρ hDist
  obtain ⟨G,L,hL,hG1,hG2,hLP,hS⟩:=H V S X A hAS hAD hA
  have hPad:b+1≤n:=by have H:=D.length_lt_dim hac;omega
  have hBound:markerFullConstant (m:=m) (n:=n) (b:=b) (E:=E) C K≤C*((M*(E+1)^M:ℕ):ℝ):=by
    rw [mul_comm]
    exact (hBudget E).2 hC.le hK hQ
  rcases hS y hy D hac hb hDom hX hK dw hwDer hRel t ht e he hρ hDist with hNear|hFar
  · obtain ⟨w,hw,hUni,hU,hSum,hGood⟩:=hNear
    obtain ⟨U,q,hU,hB⟩:=marker_pad_expansion hPad (markerReadU w) (markerReadA w) (D.X 0 t) hSum
    refine ⟨U,q,hU,fun ξ hMono=>hB ξ _ (by positivity) ?_⟩
    intro j
    exact (hGood ξ hMono j).trans (mul_le_mul_of_nonneg_right hBound (abs_nonneg _))
  · obtain ⟨B,hB,w,hw,v,hv,hUni,hOld,hU,hSum,hGood⟩:=hFar
    obtain ⟨U,q,hU,hB⟩:=marker_pad_expansion hPad (markerReadU (farCoeffLinear v)) (markerReadA (farCoeffLinear v)) (D.X 0 t) hSum
    refine ⟨U,q,hU,fun ξ hMono=>hB ξ _ (by positivity) ?_⟩
    intro j
    exact (hGood ξ hMono j).trans (mul_le_mul_of_nonneg_right hBound (abs_nonneg _))

end
end R604
