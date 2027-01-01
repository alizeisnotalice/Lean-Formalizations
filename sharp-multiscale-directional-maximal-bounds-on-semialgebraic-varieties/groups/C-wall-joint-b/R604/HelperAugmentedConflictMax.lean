module
public import R604.HelperAugmentedConflictProjection
public import R604.ActualConflictCurveGroup
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 1000000
def augmentedComparisonDifferenceMax {n s q d₁ d₂ K₁ K₂:ℕ}{α:Type*}{v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d₁ K₁ α v u)(G:ActualAugmentedComparisonFamily n s q d₂ K₂ α v u)
    (E:Finset α)(f:AmbientL2 n)(x:Ambient n):ℝ≥0∞:=
  ⨆z∈E,⨆r:Fin s→ℚ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖augmentedComparisonDifference F G z r f x‖

theorem augmentedComparisonDifferenceMax_measurable {n s q d₁ d₂ K₁ K₂:ℕ}{α:Type*}{v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d₁ K₁ α v u)(G:ActualAugmentedComparisonFamily n s q d₂ K₂ α v u)
    (E:Finset α)(f:AmbientL2 n):Measurable (augmentedComparisonDifferenceMax F G E f):=by
  unfold augmentedComparisonDifferenceMax
  apply Measurable.biSup (E:Set α) E.finite_toSet.countable
  intro z hz
  apply Measurable.iSup;intro r
  apply Measurable.iSup;intro hr
  exact (Lp.stronglyMeasurable _).measurable.norm.ennreal_ofReal

theorem augmentedComparisonDifferenceMax_shared {n s q d₁ d₂ K₁ K₂:ℕ}{α:Type*}{v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d₁ K₁ α v u)(G:ActualAugmentedComparisonFamily n s q d₂ K₂ α v u)
    (E:Finset α)(f:AmbientL2 n)(S:Set (Ambient n))(hS:MeasurableSet S)
    (hF:∀z∈E,F.bad z⊆S)(hG:∀z∈E,G.bad z⊆S)(hΨ:F.Ψ=G.Ψ):
    ∀x,augmentedComparisonDifferenceMax F G E f x=
      augmentedComparisonDifferenceMax F G E (actualFrequencyProjection n S hS f) x:=by
  intro x
  unfold augmentedComparisonDifferenceMax
  apply iSup_congr
  intro z
  apply iSup_congr
  intro hz
  apply iSup_congr
  intro r
  rw [augmentedComparisonDifference_shared F G z r f S hS (hF z hz) (hG z hz) hΨ]

theorem augmentedComparisonDifferenceMax_le {n s q d₁ d₂ K₁ K₂:ℕ}{α:Type*}{v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d₁ K₁ α v u)(G:ActualAugmentedComparisonFamily n s q d₂ K₂ α v u)
    (E:Finset α)(f:AmbientL2 n):
    ∀ᵐx:Ambient n∂volume,augmentedComparisonDifferenceMax F G E f x≤F.maxRat E f x+G.maxRat E f x:=by
  have H:∀ᵐx:Ambient n∂volume,∀z∈E,∀r:Fin s→ℚ,augmentedComparisonDifference F G z r f x=
      actualBoundedMultiplier (G.op z r) f x-actualBoundedMultiplier (F.op z r) f x:=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>ae_all_iff.mpr (fun r=>Lp.coeFn_sub _ _))
  filter_upwards [H] with x hx
  unfold augmentedComparisonDifferenceMax
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  rw [hx z hz r]
  have h:=ENNReal.ofReal_le_ofReal (norm_sub_le (actualBoundedMultiplier (G.op z r) f x) (actualBoundedMultiplier (F.op z r) f x))
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),add_comm] at h
  apply h.trans
  unfold ActualAugmentedComparisonFamily.maxRat
  exact add_le_add
    (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl))))
    (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl))))


end
end R604
