module
public import Gap.Core.RankOne.Integrated
public import Gap.Selection.WeakSquareTimeAverage

/-! # Closed tangent vector graph with the genuine covariant derivative -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

abbrev ValueJet (n : ℕ) := WithLp 2 (Amb n × TensorCoordinates n)

def valueJet (Y : Amb n → Amb n) (x : Amb n) : ValueJet n :=
  WithLp.toLp 2 (Y x, derivative Y x)

theorem valueJet_sq (Y : Amb n → Amb n) (x : Amb n) :
    ‖valueJet Y x‖^2 = volumeCost Y x := WithLp.prod_norm_sq_eq_of_L2 _

theorem valueJet_cont {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    Continuous (valueJet Y) :=
  (WithLp.prod_continuous_toLp 2 (Amb n) (TensorCoordinates n)).comp
    (hY.continuous.prodMk (derivative_continuous hY))

theorem valueJet_measurable {U : ℝ → Amb n → Amb n} (hU : Measurable (Function.uncurry U))
    (hu : ∀ r, ContDiff ℝ ∞ (U r)) :
    StronglyMeasurable (Function.uncurry (fun r => valueJet (U r))) :=
  ((WithLp.prod_continuous_toLp 2 (Amb n) (TensorCoordinates n)).measurable.comp
    (hU.prodMk (derivative_measurable hU hu))).stronglyMeasurable

def graph (n : ℕ) : Submodule ℝ (Lp (ValueJet n) 2 (round n)) :=
  (Submodule.span ℝ (Set.range (fun U : {Y : Amb n → Amb n // ContDiff ℝ ∞ Y ∧ Tangent Y} =>
    (memLp_roundSupport (round_support n)
      (valueJet_cont U.property.1)).toLp (valueJet U.val)))).topologicalClosure

theorem graph_mem {U : Amb n → Amb n} (hu : ContDiff ℝ ∞ U) (ht : Tangent U) :
    (memLp_roundSupport (round_support n) (valueJet_cont hu)).toLp (valueJet U) ∈ graph n := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨⟨U,hu,ht⟩,rfl⟩

end YauGap.RankOne
