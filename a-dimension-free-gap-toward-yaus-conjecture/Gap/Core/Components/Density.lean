module
public import Gap.Geometry.LocalChargeDualM16
public import Gap.Core.Transport.Local

/-! # Representing the common law and all its restrictions by one nonnegative Borel density -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Recovery YauGap.Endpoint YauGap.Comparison
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {S : CommonPhysicalSources hn p h s ι}
  (B : Transport.Range S c C T)

structure Density (S : CommonPhysicalSources hn p h s ι) (W : Amb n → ℝ) : Prop where
  meas : Measurable W
  pos : ∀ x, 0 ≤ W x
  eq : W =ᵐ[weighted ρ] S.weight
  int : Integrable W (weighted ρ)

theorem density_exists (S : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s) :
    ∃ W, Density S W := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  obtain ⟨w,hw,he,_⟩ := exists_common_density S hs
  obtain ⟨M,hM⟩ := hw.bdd
  let W : Amb n → ℝ := fun x => max (w x) 0
  have hm : Measurable W := hw.meas.max measurable_const
  have hp : W =ᵐ[weighted ρ] w :=
    h.2.2.1.2.1.mono fun x hx => max_eq_left (hw.pos x hx)
  refine ⟨W,hm,fun x => le_max_right _ _,hp.trans he,?_⟩
  apply (integrable_const M).mono' hm.aestronglyMeasurable
  filter_upwards [hp,h.2.2.1.2.1] with x hx hxr
  rw [hx,Real.norm_eq_abs]
  exact hM x hxr

theorem Density.restrict (hw : Density S W) (I : Set (Amb n)) (hI : MeasurableSet I) :
    centralDensityLaw (weighted ρ) W I = S.law.restrict I := by
  rw [Endpoint.CommonPhysicalSources.law,MeasureTheory.restrict_withDensity hI]
  exact withDensity_congr_ae ((ae_restrict_of_ae hw.eq).mono fun x hx => congrArg ENNReal.ofReal hx)

def cost (S : CommonPhysicalSources hn p h s ι) (g : Amb n → ℝ) :=
  ∫ x, g x^2 / S.weight x ∂weighted ρ

theorem Density.cost_eq (hw : Density S W) (g : Amb n → ℝ) :
    cost S g = ∫ x,g x^2/W x ∂weighted ρ :=
  integral_congr_ae (hw.eq.mono fun x hx => congrArg (fun a => g x^2/a) hx.symm)

theorem cost_nonneg (S : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s) (g : Amb n → ℝ) :
    0 ≤ cost S g := integral_nonneg fun x => div_nonneg (sq_nonneg _) ((S.weight_bounded hs).1 x)

end YauGap.Components
