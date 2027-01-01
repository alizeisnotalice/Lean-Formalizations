module
public import R587.ActualCodingMixture
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Proposition 8.1, including every integer N above the uniform M^8
cutoff, the literal injective word embedding, the original signed
integer selector on every reduced word, and its good-mass event for
the actual two-stage word law.  No discard occurs in the selector. -/
theorem actual_prefix_free_length_coding {A₀ C₁ η:ℝ}(hA:0<A₀)(hC:0≤C₁)(hη:0<η):
    ∃ C:ℝ,0<C ∧ ∃ M₀:ℕ,
      ∀ M≥M₀, let n:=codingN M; let k:=codingK A₀ M;
        ∃ hk:0<k, Nonempty (SmallRadialProjection k) ∧
        ∀ (D:SmallRadialProjection k)(c N:ℕ), (c:ℝ)≤C₁*n → C*(M:ℝ)^8≤N →
          ∀ (wLaw:PMF (CodingSkeleton n)),
            wLaw.toMeasure.real {s|(k:ℝ)/4 < |(s.d:ℝ)-c|}≤η/2 →
          ∃ L:ℕ, 0<L ∧
          Function.Injective (prefixLift (prefixFamily n k) (paperExponents L)) ∧
          (∀ (d:ℕ)(U:Fin d→Fin n×Bool)(g:Fin (d+1)→FreeRankTwo),
            skeletonValid d U g → ∀i j:Fin k,
            prefixLift (prefixFamily n k) (paperExponents L)
              (FreeGroup.mk (markedWord i j (patternOfGaps (k:=k) d U g).word))∈freeWordBall 2 N ↔
            (d:ℤ)-(c:ℤ)+codingShift hk L c N d U g≤(i.val:ℤ)-(j.val:ℤ)) ∧
          (∀ᵐ z ∂codingMixture D wLaw,skeletonValid z.skeleton.d z.skeleton.letters z.gaps) ∧
          (codingMixture D wLaw).real {z|
             (k:ℝ)/4 < |(z.skeleton.d:ℝ)-c| ∨
              η < |((codingShift hk L c N z.skeleton.d z.skeleton.letters z.gaps:ℤ):ℝ)| / (M:ℝ)}≤η:=by
  obtain ⟨K,hK,C,hC',M₀,hM₀⟩:=coding_conditional hA hC hη
  refine ⟨C,hC',M₀,?_⟩
  intro M hM
  dsimp only
  obtain ⟨hk,hD,h⟩:=hM₀ M hM
  refine ⟨hk,hD,?_⟩
  intro D c N hc hN wLaw hBad
  obtain ⟨L,hL,hInj,hSelect,hShift⟩:=h D c N hc hN
  refine ⟨L,hL,hInj,hSelect,codingMixture_valid_ae D wLaw,?_⟩
  apply codingMixture_bad_bound D wLaw hη _ _ hBad
  intro s hs
  have hd:|(s.d:ℝ)-c|≤(codingK A₀ M:ℝ)/4:=le_of_not_gt hs
  have hEq:{g|CodingSample.mk s g∈{z|
      (codingK A₀ M:ℝ)/4 < |(z.skeleton.d:ℝ)-c| ∨
       η < |((codingShift hk L c N z.skeleton.d z.skeleton.letters z.gaps:ℤ):ℝ)| / (M:ℝ)}}=
    {g|η < |((codingShift hk L c N s.d s.letters g:ℤ):ℝ)| / (M:ℝ)}:=by
    ext g
    simp [not_lt_of_ge hd]
  rw [hEq]
  exact hShift s.d s.letters hd

end PaperGenerator
end R587
