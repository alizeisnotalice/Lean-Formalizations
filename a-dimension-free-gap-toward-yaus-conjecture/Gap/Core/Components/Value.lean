module
public import Gap.Core.Components.Sobolev
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Identification of weak first components by localized volume tests -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def firstJet (n : ℕ) : ValueJet n := WithLp.toLp 2 (1,0)

theorem inner_first (z : ValueJet n) : ⟪z,firstJet n⟫_ℝ = z.fst := by
  change ⟪z.fst,(1:ℝ)⟫_ℝ + ⟪z.snd,(0:Amb n)⟫_ℝ = _
  simp

theorem inner_set {I : Set (Amb n)} (hI : MeasurableSet I)
    {W : JetLp n} (hW : ⇑W =ᵐ[round n] I.indicator (fun _ => firstJet n)) (Z : Amb n → ValueJet n) :
    (∫ x, ⟪Z x,W x⟫_ℝ ∂round n) = ∫ x in I,(Z x).fst ∂round n := by
  rw [← integral_indicator hI]
  apply integral_congr_ae
  filter_upwards [hW] with x hx
  rw [hx]
  by_cases hm : x ∈ I
  · rw [indicator_of_mem hm,indicator_of_mem hm,inner_first]
  · rw [indicator_of_notMem hm,indicator_of_notMem hm,inner_zero_right]

theorem weak_value {μ : Measure ℝ} [SFinite μ] {U : ℝ → Amb n → ℝ} {J : JetLp n}
    (hi : Integrable (Function.uncurry U) (μ.prod (round n)))
    (he : ∀ W : JetLp n, ⟪J,W⟫_ℝ = ∫ t,∫ x,⟪valueJet (U t) x,W x⟫_ℝ ∂round n ∂μ) :
    value J =ᵐ[round n] (fun x => ∫ t, U t x ∂μ) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => ((value_mem J).integrable (by norm_num)).integrableOn)
    (fun _ _ _ => hi.integral_prod_right.integrableOn)
  intro I hI _
  let w := I.indicator (fun _ => firstJet n)
  have hw : MemLp w 2 (round n) := (memLp_const (firstJet n)).indicator hI.nullMeasurableSet
  let W := hw.toLp w
  have hW : ⇑W =ᵐ[round n] w := hw.coeFn_toLp
  have hJ := he W
  rw [L2.inner_def,inner_set hI hW J] at hJ
  simp_rw [inner_set hI hW] at hJ
  exact hJ.trans (integral_integral_swap (f := U)
    (hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)))

end YauGap.Components
