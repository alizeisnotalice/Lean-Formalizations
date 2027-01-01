module
public import Gap.Recovery.ActualRecoveryM24
public import Gap.Recovery.ActualRecoveryForwardChargeData

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat RecoveryGradientList
open scoped ENNReal ContDiff NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {hn : 0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- Original actual row-specific log-scale partition, not a common
fictitious scalar center. The amplitude bounds 1/2 and 3 yield the
precise enlarged M:24 amplitude window 1/4 to 6. -/
theorem actual_recovery_M24_row_receiver (Q : ℕ→CommonPhysicalSources hn p pair s ι)
    (L : RecoveryGradientList n ℕ) (hρ : L.ρ=ρ) (hsL : L.s=s)
    (a b : Amb n→ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hm : ∀ i,L.weight i=ENNReal.ofReal (amplitudeLevel i)^2)
    (hf : ∀ i,L.f i=(amplitudeLevel i)⁻¹ • a) (hbEq : ∀ i,L.b i=(amplitudeLevel i)⁻¹ • b)
    (hTU : ∀ i∈L.indices,2*L.T≤(Q i).U)
    (hAmp : ∀ i∈L.indices,∀ᵐ t ∂logTime L.T,∀ᵐ y ∂L.patch i t,L.f i y∈Icc (1/2:ℝ) 3)
    {D B : ℝ} (hCost : (5:ℝ≥0∞)*ENNReal.ofReal (8*Real.log 2+Real.log ((2^52:ℝ)*2)/48)*
      ((∫⁻ x,ENNReal.ofReal (s*‖gradS a x‖^2) ∂round n)+∫⁻ x,ENNReal.ofReal (4*|a x*b x|) ∂weighted ρ)≤ENNReal.ofReal B)
    (hHeat : ∀ j i,i∈L.indices→∀ᵐ t ∂logTime L.T,∀ r∈Ioc 0 (1/2:ℝ),∀ᵐ x ∂round n,
      x∈logarithmicDyadicBands (fun y=>Real.log ((Q i).scale t y/s)) j →
      (∫ y,kernel n (r*t) y x ∂L.patch i t)≤D*(L.s/t)*(t/(r*t))^(51/100:ℝ)*
        Real.exp (-((Real.log 2)^2/491520000)*(j:ℝ)^2)) :
    Nonempty (L.RowDisplacementBandData (1/2) 3 ((Real.log 2)^2/491520000) D B) := by
  have hs : 0<s := hsL ▸ L.scale_pos
  let c (i : ℕ) (z : ℝ×Amb n) := Real.log ((Q i).scale z.1 z.2/s)
  have hC (i : ℕ) : Measurable (c i) :=
    Real.measurable_log.comp (((Q i).scale_joint_measurable hs.le).div_const s)
  refine ⟨⟨c,hC,hAmp,?_,hHeat⟩⟩
  intro j
  have h := actual_recovery_M24 L hρ hsL Q a b ha hb hm hf hbEq hTU j
  have h' := h.trans hCost
  rw [hρ,hsL]
  convert h' using 1 <;> norm_num [c]

end YauGap.Recovery
