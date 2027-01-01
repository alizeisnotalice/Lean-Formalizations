module
public import Gap.Core.Components.Measurable
public import Gap.Core.Components.Summed
public import Gap.Selection.WeakSquareTimeAverage

/-! # Closed round graph of the function and its tangential gradient -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

abbrev ValueJet (n : ℕ) := WithLp 2 (ℝ × Amb n)

def valueJet (Y : Amb n → ℝ) (x : Amb n) : ValueJet n :=
  WithLp.toLp 2 (Y x, gradS Y x)

theorem valueJet_sq (Y : Amb n → ℝ) (x : Amb n) :
    ‖valueJet Y x‖^2 = volumeCost Y x := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖Y x‖^2 + ‖gradS Y x‖^2 = _
  rw [Real.norm_eq_abs,sq_abs]
  rfl

theorem valueJet_cont {Y : Amb n → ℝ} (hY : ContDiff ℝ ∞ Y) :
    Continuous (valueJet Y) :=
  (WithLp.prod_continuous_toLp 2 ℝ (Amb n)).comp
    (hY.continuous.prodMk ((contDiff_gradS hY).continuous))

theorem valueJet_measurable {U : ℝ → Amb n → ℝ} (hU : Measurable (Function.uncurry U))
    (hu : ∀ r, ContDiff ℝ ∞ (U r)) :
    StronglyMeasurable (Function.uncurry (fun r => valueJet (U r))) :=
  ((WithLp.prod_continuous_toLp 2 ℝ (Amb n)).measurable.comp
    (hU.prodMk (gradS_parameter_measurable hU hu))).stronglyMeasurable

def graph (n : ℕ) : Submodule ℝ (Lp (ValueJet n) 2 (round n)) :=
  (Submodule.span ℝ (Set.range (fun U : {Y : Amb n → ℝ // ContDiff ℝ ∞ Y} =>
    (memLp_roundSupport (round_support n)
      (valueJet_cont U.property)).toLp (valueJet U.val)))).topologicalClosure

theorem graph_mem {U : Amb n → ℝ} (hu : ContDiff ℝ ∞ U) :
    (memLp_roundSupport (round_support n) (valueJet_cont hu)).toLp (valueJet U) ∈ graph n := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨⟨U,hu⟩,rfl⟩

end YauGap.Components
