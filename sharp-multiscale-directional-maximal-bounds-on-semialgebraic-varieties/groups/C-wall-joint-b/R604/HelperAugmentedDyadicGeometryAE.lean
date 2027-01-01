module
public import R604.ActualDyadicGeometryAE
public import R604.HelperAugmentedDyadicPhysicalGroups

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual canonical pairwise dyadic comparison geometry and one common
strict-height projection for each old segment on the genuine spectral
product space. The two comparison families are fixed at their actual
sample levels. No arbitrary group-norm or moment bound is assumed. -/
theorem actual_augmented_dyadic_geometry_ae {n s q E L r:ℕ}{α:Type*}[Fintype α]
    (P:SamplingPreparedCell 1 n (s+q) E α)(Q:ℕ[X])(src:PreparedCanonicalMarkerSource P Q)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (col:ℕ→α)(idx:α→ℕ)(hIdx:∀z,idx z≤L∧P.y z=P.y (col (idx z)))
    (f:AmbientL2 n)(hf:f≠0):
    let ρ:Measure (Ambient n×ℝ):=(actualSpectralProbability f).prod conflictUniformPriority
    let ν:=Measure.pi (fun _:Fin r=>ρ)
    let C:=P.reindex col
    let R:=(actualPhysicalRootMarks C.a C.c C.D C.hac).priorityFamily
    ∀ᵐw:(Fin r→Ambient n×ℝ)×(Fin r→Ambient n×ℝ)∂ν.prod ν,
      let F₀:=canonicalAugmentedTotalFamily src Ψ hΨ (dyadicOldSpectral w.1)
      let F₁:=canonicalAugmentedTotalFamily src Ψ hΨ (dyadicFullSpectral w.1 w.2)
      ∃g:α→AugmentedDyadicPhysicalGroup n s q L r,
        (∀z,(g z).1∈R.segmentFamily Finset.univ (fun i=>w.1 i.val))∧
        (∀c:MarkSegmentName (Fin r) L ((s+q)*(n+1)^2),
          ((Finset.univ.image g).filter (fun a=>a.1=c)).card≤
            (augmentedDyadicPhysicalGroupCountPoly n s q P.b).eval E*R.newSegmentCount w.1 w.2 c)∧
        (∀a∈Finset.univ.image g,∃S₀:Set (Ambient 1),∃W₀:Ambient 1→Fin (s*n+q)→Ambient n,
          ∃S₁:Set (Ambient 1),∃W₁:Ambient 1→Fin (s*n+q)→Ambient n,
          GroupCarrier ((augmentedNamedCarrierPoly 1 n s q P.b).eval E) 1 S₀ W₀∧
          GroupCarrier ((augmentedNamedCarrierPoly 1 n s q P.b).eval E) 1 S₁ W₁∧
          ∀z,g z=a→P.y z∈S₀∧P.y z∈S₁∧W₀ (P.y z)=Fin.addCases (F₀.w z) (F₀.signAt z)∧W₁ (P.y z)=Fin.addCases (F₁.w z) (F₁.signAt z))∧
        (∀z,F₀.bad z⊆physicalOldSegmentSet P col w.1 (g z).1∧
          F₁.bad z⊆physicalOldSegmentSet P col w.1 (g z).1):=by
  dsimp only
  have H:=actual_dyadic_good_columns_ae (r:=r) P col f hf
  filter_upwards [H] with w hW
  obtain ⟨g,hOld,hCount,hGeo,hGap⟩:=actual_augmented_dyadic_physical_groups P Q src Ψ hΨ col idx hIdx w.1 w.2 hW.1 hW.2.1 hW.2.2.1 hW.2.2.2
  refine ⟨g,hOld,hCount,hGeo,?_⟩
  intro z
  have H0:=actual_dyadic_shared_projection P Q src col w.1 w.2 (g z).1 z (idx z) (hIdx z).2 (hGap z).1 (hGap z).2.1 (hGap z).2.2
  change (src.totalFamily (dyadicOldSpectral w.1)).bad z ⊆ physicalOldSegmentSet P col w.1 (g z).1 ∧ (src.totalFamily (dyadicFullSpectral w.1 w.2)).bad z ⊆ physicalOldSegmentSet P col w.1 (g z).1 at H0
  rw [(canonical_total_family_budget src (dyadicOldSpectral w.1)).2 z,
    (canonical_total_family_budget src (dyadicFullSpectral w.1 w.2)).2 z] at H0
  rw [(canonical_augmented_total_budget src Ψ hΨ (dyadicOldSpectral w.1)).2.2 z,
    (canonical_augmented_total_budget src Ψ hΨ (dyadicFullSpectral w.1 w.2)).2.2 z]
  exact H0

end
end R604
