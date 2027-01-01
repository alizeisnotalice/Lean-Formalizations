module
public import Gap.Recovery.ActualPhaseP23Tail

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

theorem phaseOriginalBandCost_measurable {δ C : ℝ} {hδ : 0<δ}
    (S : ActualPhaseP18Data P δ C hδ) (ε : ℝ)
    {D : ℕ→Set (ℝ×Amb (I k).dim)} (hD : ∀ i,MeasurableSet (D i))
    {χ : ℝ→ℝ} (hχ : Continuous χ) (lo up : ℝ)
    (i : ℕ) (hi : i∈P.indices) :
    Measurable (phaseOriginalBandCost S ε D χ lo up i) := by
  let _ : IsProbabilityMeasure (weighted (I k).ρ) := (I k).pair.2.2.1.1
  let R : Set (Amb (I k).dim) := {x|r.a k x/amplitudeLevel i∈Icc lo up}
  have hR : MeasurableSet R := measurableSet_Icc.preimage ((r.smooth k).2.1.continuous.measurable.div_const _)
  let d := gradS ((amplitudeLevel i)⁻¹ • r.a k)
  have hd : Continuous d := (contDiff_gradS ((r.smooth k).2.1.const_smul (amplitudeLevel i)⁻¹)).continuous
  let g x := ⟪(I k).A x (d x),d x⟫_ℝ
  have hg : Continuous g := ((I k).pair.2.1.continuous.clm_apply hd).inner hd
  let V (z : ℝ×Amb (I k).dim) := ENNReal.ofReal
    (χ (S.second.F i z)*exceptionalHeat ε (D i) z.1 z.2*g z.2)
  let R' : Set (ℝ×Amb (I k).dim) := {z|z.2∈R}
  have hV : Measurable V := (((hχ.measurable.comp ((S.second.fields i hi).1)).mul
    (exceptionalHeat_measurable (hD i))).mul (hg.measurable.comp measurable_snd)).ennreal_ofReal
  have hR' : MeasurableSet R' := hR.preimage measurable_snd
  have he : phaseOriginalBandCost S ε D χ lo up i=(fun t=>∫⁻ x,R'.indicator V (t,x) ∂weighted (I k).ρ) := by
    funext t
    apply lintegral_congr
    intro x
    change R.indicator (fun y=>V (t,y)) x=R'.indicator V (t,x)
    by_cases hx:x∈R
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (show (t,x)∈R' from hx)]
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (show (t,x)∉R' from hx)]
  rw [he]
  exact (hV.indicator hR').lintegral_prod_right'

end YauGap.Recovery
