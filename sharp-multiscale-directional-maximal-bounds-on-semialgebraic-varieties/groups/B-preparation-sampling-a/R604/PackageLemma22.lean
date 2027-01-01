module
public import R604.ActualLemma22ExactLengths
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
noncomputable section
theorem paper_lemma_2_2_exact_lengths (n s K:ℕ)(L:Fin K→Fin s→ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀{ι:Type*}(E:Finset ι)
      (V:ι→Fin s→Ambient (n+1))
      (W:ι→(σ:Fin K)→(i:Fin s)→Fin (L σ i)→Ambient (n+1))
      (c:ι→(σ:Fin K)→(i:Fin s)→Fin (L σ i)→ℝ)
      (B:ℝ)(hB:1≤B)
      (hExp:∀z∈E,∀σ i,V z i=∑a:Fin (L σ i),c z σ i a • W z σ i a),
      ∃M:ι→(Fin s→ℝ)→BoundedFrequencySymbol (n+1),
      (∀z∈E,∀r ξ,(M z r).value ξ=
        (∏i:Fin s,smoothMainCutoff (r i*⟪ξ,V z i⟫_ℝ)) *
        (1-∏σ:Fin K,(1-alternativeExtraProduct (exactSubstitutionJ L) B (exactSubstitutionW L (W z)) (exactSubstitutionC L (c z) r) σ ξ)))∧
      (∀z∈E,∀ξ:Ambient (n+1),
        (∃σ:Fin K,∀i a,|c z σ i a*⟪ξ,W z σ i a⟫_ℝ|≤B* |⟪ξ,V z i⟫_ℝ|)→
        ∀r:Fin s→ℝ,(M z r).value ξ=
          (actualSmoothGroupSymbol (V z) r).value ξ)∧
      ∀f:AmbientL2 (n+1),∃R:({z // z∈E})→(Fin s→ℝ)→Ambient (n+1)→ℂ,
        (∀(z:{z // z∈E}) r,(actualBoundedMultiplier (M z r) f:
          Ambient (n+1)→ℂ)=ᵐ[volume] R z r)∧
        ∀ᵐx:Ambient (n+1)∂volume,
          (⨆z:({z // z∈E}),⨆r:Fin s→ℝ,⨆(_ : ∀i,0<r i),ENNReal.ofReal ‖R z r x‖)≤
            ENNReal.ofReal (C*B^N)*groupMaximal E (fun z=>exactSubstitutionW L (W z)) f x:=by
  obtain ⟨N,C,hC,H⟩:=actual_lemma_2_2_exact_lengths n s K L
  refine ⟨N,C,hC,?_⟩
  intro ι E V W c B hB hExp
  refine ⟨fun z r=>exactSubstitutionSymbol L B hB (W z) (c z) r,?_,(H E V W c B hB hExp).1,(H E V W c B hB hExp).2⟩
  intro z hz r ξ
  exact actualAlternativeOperator_value (exactSubstitutionI L) (exactSubstitutionJ L) B hB
    (exactSubstitutionW L (W z)) (exactSubstitutionC L (c z) r) (V z) r ξ
    (fun σ i j h=>exactSubstitution_partition L σ i j h)
    (exactSubstitution_expansion L (V z) (W z) (c z) (hExp z hz) r)

end
end R604
