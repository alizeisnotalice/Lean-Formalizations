module
public import Gap.Recovery.ActualPhaseP31CommonJet
public import Gap.Geometry.CommonGradientLawM6
public import Gap.Geometry.CommonChargeDefectM10

public import Gap.Recovery.ActualPhaseP31CommonCostReadout

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s c C T : ℝ} {hn:0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

theorem actual_M22_common_jet_defect_time_cap (B : Transport.Range S c C T)
    {f : ℝ→ℝ} (hF : ∀ x,|f x|≤1)
    {P:ℝ}(hP:0≤P)(hUpper : ∀ᵐ x∂round n,S.weight x≤P)
    (W : ActualP31CommonJet B f) :
    (∫⁻ t,∫⁻ x,ENNReal.ofReal (chargeDefectDensity ρ (W.val t) A x) ∂round n∂logTime T)≤
      ENNReal.ofReal (commonBandLength c C*P*(∑ i∈S.indices,S.c i*(S.component i).M^2*
        ∫ x,chargeDefectDensity ρ (weightedH2Value p (S.component i).q) A x∂round n)) := by
  apply actual_common_charge_defect_time B hP hUpper
  filter_upwards [Comparison.ae_time T] with t ht
  have h := (Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le (W.val_eq t ht)
  filter_upwards [h] with x hx
  have hV := W.bounded t x
  refine ⟨?_,fun hx=>(W.support t ht x hx).1⟩
  rw [abs_of_nonneg hV.1,hx]
  apply mul_le_of_le_one_right ((S.weight_bounded B.hs.le).1 x)
  change (f (S.scale t x/s))^2≤1
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF _) 2


end YauGap.Recovery
