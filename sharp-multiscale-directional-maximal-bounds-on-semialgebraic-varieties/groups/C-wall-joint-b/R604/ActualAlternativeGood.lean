module
public import R604.ActualAlternativeMultiplier
public import R604.ActualSubstitutionIdentity

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section

def actualSmoothGroupSymbol {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ):BoundedFrequencySymbol n:=
  smoothDirectionSymbol v r smoothMainCutoff smoothMainCutoff.continuous.measurable
    (SchwartzMap.seminorm ℝ 0 0 smoothMainCutoff) (SchwartzMap.norm_le_seminorm ℝ smoothMainCutoff)

theorem actualAlternativeOperator_good {n s d K:ℕ} (I:Fin K→Fin s→Finset (Fin d))
    (J:Fin d→Fin K) (B:ℝ) (hB:1≤B) (w:Fin d→Ambient n) (c:Fin d→ℝ)
    (v:Fin s→Ambient n) (r:Fin s→ℝ) (ξ:Ambient n)
    (hPart:∀σ i j,j∈I σ i→J j=σ)
    (hExp:∀σ i,r i • v i=∑j∈I σ i,c j • w j)
    (hGood:∃σ:Fin K,∀j:Fin d,J j=σ→∃i:Fin s,|c j*⟪ξ,w j⟫_ℝ|≤B*|r i*⟪ξ,v i⟫_ℝ|):
    (actualAlternativeOperator I J B hB w c).value ξ=(actualSmoothGroupSymbol v r).value ξ:=by
  rw [actualAlternativeOperator_value I J B hB w c v r ξ hPart hExp]
  change _=∏i:Fin s,smoothMainCutoff (r i*⟪ξ,v i⟫_ℝ)
  by_cases h0:(∏i:Fin s,smoothMainCutoff (r i*⟪ξ,v i⟫_ℝ))=0
  · rw [h0,zero_mul]
  · have hNZ:∀i,|r i*⟪ξ,v i⟫_ℝ|≤1:=by
      intro i
      by_contra! hi
      exact h0 (Finset.prod_eq_zero (Finset.mem_univ i) (smoothMainCutoff_zero _ hi))
    obtain ⟨σ,hσ⟩:=hGood
    have H:alternativeExtraProduct J B w c σ ξ=1:=by
      unfold alternativeExtraProduct
      apply Finset.prod_eq_one
      intro j hj
      obtain ⟨i,hi⟩:=hσ j (Finset.mem_filter.mp hj).2
      apply smoothExtraCutoff_one
      have hp:0<B:=by linarith
      rw [abs_mul,abs_of_pos (inv_pos.mpr hp)]
      calc
        _≤B⁻¹*(B*|r i*⟪ξ,v i⟫_ℝ|):=mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hp.le)
        _=|r i*⟪ξ,v i⟫_ℝ|:=by field_simp
        _≤1:=hNZ i
    rw [Finset.prod_eq_zero (Finset.mem_univ σ) (by rw [H,sub_self]),sub_zero,mul_one]

/-- Literal good-set equality for every fixed radius vector and
arbitrary L² input, with the finite alternative comparison operator
actually constructed above. -/
theorem actualAlternative_good_projection {n s d K:ℕ} (I:Fin K→Fin s→Finset (Fin d))
    (J:Fin d→Fin K) (B:ℝ) (hB:1≤B) (w:Fin d→Ambient n) (c:Fin d→ℝ)
    (v:Fin s→Ambient n) (r:Fin s→ℝ) (S:Set (Ambient n)) (hS:MeasurableSet S)
    (hPart:∀σ i j,j∈I σ i→J j=σ)
    (hExp:∀σ i,r i • v i=∑j∈I σ i,c j • w j)
    (hGood:∀ᵐξ:Ambient n∂volume,ξ∉S→∃σ:Fin K,∀j:Fin d,J j=σ→
      ∃i:Fin s,|c j*⟪ξ,w j⟫_ℝ|≤B*|r i*⟪ξ,v i⟫_ℝ|) (f:AmbientL2 n):
    let m:=actualSmoothGroupSymbol v r
    let l:=actualAlternativeOperator I J B hB w c
    actualBoundedMultiplier m f=actualBoundedMultiplier l f+
      actualBoundedMultiplier m (actualFrequencyProjection n S hS f)-
      actualBoundedMultiplier l (actualFrequencyProjection n S hS f):=by
  exact actual_multiplier_good_identity _ _ S hS (hGood.mono (fun ξ h hξ=>
    (actualAlternativeOperator_good I J B hB w c v r ξ hPart hExp (h hξ)).symm)) f

end
end R604
