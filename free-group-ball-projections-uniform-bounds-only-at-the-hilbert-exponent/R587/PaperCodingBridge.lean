module
public import R587.PublicPaperVocabulary
public import R587.PaperGapBridge
public import R587.ActualCodingProposition
@[expose] public section
namespace R587
open Filter MeasureTheory Set ProbabilityTheory PaperGenerator
open scoped ENNReal
noncomputable section
variable {n k:ℕ}
-- R587.paperGapProduct is defined in the literal public mathematical vocabulary.
-- R587.paperCodingMixture is defined in the literal public mathematical vocabulary.

theorem paperGapProduct_eq (D:PaperRadialProjection k)(d:ℕ)(U:Fin d→Fin n×Bool):
  paperGapProduct D d U=gapProduct D.toActual d U:=by
  simp only [paperGapProduct,gapProduct,paperGapLaw_eq]
theorem paperCodingMixture_eq (D:PaperRadialProjection k)(wLaw:PMF (CodingSkeleton n)):
  paperCodingMixture D wLaw=codingMixture D.toActual wLaw:=by
  simp only [paperCodingMixture,codingMixture,paperGapProduct_eq]
theorem paperProposition8_1 {A₀ C₁ η:ℝ}(hA:0<A₀)(hC:0≤C₁)(hη:0<η):
    ∃ C:ℝ,0<C ∧ ∃ M₀:ℕ,
      ∀ M≥M₀, let n:=codingN M; let k:=codingK A₀ M;
        Nonempty (PaperRadialProjection k) ∧
        ∀ (D:PaperRadialProjection k)(c N:ℕ), (c:ℝ)≤C₁*n → C*(M:ℝ)^8≤N →
          ∀ (wLaw:PMF (CodingSkeleton n)),
            wLaw.toMeasure.real {s|(k:ℝ)/4 < |(s.d:ℝ)-c|}≤η/2 →
          ∃ (ι:FreeGroup (PaperGenerator n k)→*FreeRankTwo)
            (shift:(d:ℕ)→(Fin d→Fin n×Bool)→(Fin (d+1)→FreeRankTwo)→ℤ),
          Function.Injective ι ∧
          (∀ (d:ℕ)(U:Fin d→Fin n×Bool)(g:Fin (d+1)→FreeRankTwo),
            skeletonValid d U g → ∀i j:Fin k,
            ι (FreeGroup.mk (markedWord i j (patternOfGaps (k:=k) d U g).word))∈freeWordBall 2 N ↔
            (d:ℤ)-(c:ℤ)+shift d U g≤(i.val:ℤ)-(j.val:ℤ)) ∧
          (∀ᵐ z ∂paperCodingMixture D wLaw,skeletonValid z.skeleton.d z.skeleton.letters z.gaps) ∧
          (paperCodingMixture D wLaw).real {z|
             (k:ℝ)/4 < |(z.skeleton.d:ℝ)-c| ∨
              η < |((shift z.skeleton.d z.skeleton.letters z.gaps:ℤ):ℝ)| / (M:ℝ)}≤η:=by
  obtain ⟨C,hC',M₀,hM₀⟩:=actual_prefix_free_length_coding hA hC hη
  refine ⟨C,hC',M₀,?_⟩
  intro M hM
  dsimp only
  obtain ⟨hk,hD,H⟩:=hM₀ M hM
  refine ⟨hD.map PaperRadialProjection.ofActual,?_⟩
  intro D c N hc hN wLaw hBad
  obtain ⟨L,hL,hI,hSelect,hValid,hMeasure⟩:=H D.toActual c N hc hN wLaw hBad
  refine ⟨prefixLift (prefixFamily _ _) (paperExponents L),codingShift hk L c N,hI,hSelect,?_,?_⟩
  · rw [paperCodingMixture_eq]
    exact hValid
  · rw [paperCodingMixture_eq]
    exact hMeasure

end
end R587
