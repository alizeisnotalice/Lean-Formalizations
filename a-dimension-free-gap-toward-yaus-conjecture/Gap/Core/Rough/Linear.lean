module
public import Gap.Core.Rough.Sections

/-! # Linearity of the primitive and the value-gradient pair on smooth data -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Rough
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Components
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Endpoint YauGap.Recovery
variable {B T r t : ℝ} {V : MovingHeatLevel n}

theorem grad_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    gradS (f-g) = gradS f-gradS g := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ g,Moving.gradS_add hf (show ContDiff ℝ ∞ ((-1:ℝ) • g) from contDiff_const.smul hg),
    Moving.gradS_smul _ hg,neg_one_smul,sub_eq_add_neg]

theorem valueJet_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    valueJet (f-g) = valueJet f-valueJet g := by
  funext x
  unfold valueJet
  rw [grad_sub hf hg]
  rfl

theorem heat_sub (hn : 0 < n) (hf : Continuous f) (hg : Continuous g) (l : NNReal) (x : Amb n) :
    scalarRotationHeat hn l (f-g) x =
    scalarRotationHeat hn l f x - scalarRotationHeat hn l g x := by
  have hi {F : Amb n → ℝ} (hF : Continuous F) :
      Integrable (fun a : TensorRotationGroup n => F ((a : End n) x)) (tensorHeatLaw n hn l) :=
    (hF.comp (continuous_subtypeVal.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_sub (hi hf) (hi hg)

theorem primitive_sub (hn : 0 < n) (hf : Continuous f) (hg : Continuous g) (L : ℝ) :
    primitive hn L (f-g) = primitive hn L f - primitive hn L g := by
  funext x
  have hi {F : Amb n → ℝ} (hF : Continuous F) :
      IntervalIntegrable (fun l => scalarRotationHeat hn l.toNNReal F x) volume 0 L :=
    ((scalarRotationHeat_joint_continuous hn hF).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  unfold primitive
  simp_rw [heat_sub hn hf hg]
  exact intervalIntegral.integral_sub (hi hf) (hi hg)

end YauGap.Rough
