module
public import R604.HelperAugmentedDescent
public import R604.ActualConflictSharedProjection
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 1000000
theorem ActualAugmentedComparisonFamily.err_shared {n s q d K:ℕ}{α:Type*}{v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d K α v u)(z:α)(r:Fin s→ℚ)(f:AmbientL2 n)
    (S:Set (Ambient n))(hS:MeasurableSet S)(hInc:F.bad z⊆S):
    F.err z r f=F.err z r (actualFrequencyProjection n S hS f):=by
  rw [F.err_projected z r f,F.err_projected z r (actualFrequencyProjection n S hS f)]
  congr 1
  exact (actualProjection_nested (F.bad_meas z) hS hInc f).symm

def augmentedComparisonDifference {n s q d₁ d₂ K₁ K₂:ℕ}{α:Type*}{v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d₁ K₁ α v u)(G:ActualAugmentedComparisonFamily n s q d₂ K₂ α v u)
    (z:α)(r:Fin s→ℚ)(f:AmbientL2 n):AmbientL2 n:=
  actualBoundedMultiplier (G.op z r) f-actualBoundedMultiplier (F.op z r) f

theorem augmentedComparisonDifference_shared {n s q d₁ d₂ K₁ K₂:ℕ}{α:Type*}{v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d₁ K₁ α v u)(G:ActualAugmentedComparisonFamily n s q d₂ K₂ α v u)
    (z:α)(r:Fin s→ℚ)(f:AmbientL2 n)(S:Set (Ambient n))(hS:MeasurableSet S)
    (hF:F.bad z⊆S)(hG:G.bad z⊆S)(hΨ:F.Ψ=G.Ψ):
    augmentedComparisonDifference F G z r f=augmentedComparisonDifference F G z r (actualFrequencyProjection n S hS f):=by
  have H:∀u:AmbientL2 n,augmentedComparisonDifference F G z r u=F.err z r u-G.err z r u:=by
    intro u
    unfold augmentedComparisonDifference ActualAugmentedComparisonFamily.err
    rw [hΨ]
    abel
  rw [H,H,F.err_shared z r f S hS hF,G.err_shared z r f S hS hG]


end
end R604
