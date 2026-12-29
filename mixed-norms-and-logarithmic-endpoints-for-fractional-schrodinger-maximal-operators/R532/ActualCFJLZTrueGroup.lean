module
public import R532.ActualCFJLZWindowSpectrumIdentity

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 2000000

def phaseAdjustedCoeff (ν H:ℝ)(c:ℤ→ℂ)(j:ℤ):ℂ:=
  c j*Complex.exp ((↑(tubeTranslation H j*ν):ℂ)*Complex.I)

@[simp] theorem phaseAdjustedCoeff_norm (ν H:ℝ)(c:ℤ→ℂ)(j:ℤ):
    ‖phaseAdjustedCoeff ν H c j‖=‖c j‖:=by simp [phaseAdjustedCoeff,Complex.norm_exp]

theorem phaseAdjustedCoeff_mass (ν H:ℝ)(J:Finset ℤ)(c:ℤ→ℂ):
    groupedPacketMass H J (phaseAdjustedCoeff ν H c)=groupedPacketMass H J c:=by
  simp [groupedPacketMass]

theorem coefficient_exact_phase (ν H u:ℝ)(c:ℤ→ℂ)(j:ℤ):
    phaseAdjustedCoeff ν H c j*Complex.exp ((↑(-tubeTranslation H j*twoPi*u):ℂ)*Complex.I)=
      c j*Complex.exp ((↑(-Real.pi*(j:ℝ)*(H*(twoPi*u-ν))/2):ℂ)*Complex.I):=by
  unfold phaseAdjustedCoeff tubeTranslation
  rw [mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

def actualGroupedPhysical (q Ω:LinePacket)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    (ν H K R:ℝ)(hH:0 < H)(hK:0 < K)
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (J:Finset ℤ)(coeff:ℤ→ℂ):Packet:=
  ∑j∈J,phaseAdjustedCoeff ν H coeff j • originalSinglePhysical q Ω φ hf ν H K (tubeTranslation H j) R hH hK hS hΩ

theorem actualGroupedPhysical_apply (q Ω:LinePacket)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    (ν H K R:ℝ)(hH:8 ≤ H)(hK:0 < K)(hν:|ν| ≤ 2)
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (J:Finset ℤ)(coeff:ℤ→ℂ)(z:Plane):
    actualGroupedPhysical q Ω φ hf ν H K R (by linarith) hK hS hΩ J coeff z=
      originalWindowedWavePacket q Ω φ ν H K J (phaseAdjustedCoeff ν H coeff) z:=by
  simp only [actualGroupedPhysical,SchwartzMap.sum_apply,SchwartzMap.smul_apply,
    originalSinglePhysical_apply q Ω φ hf ν H K _ R hH hK hν hS hΩ,
    smul_eq_mul,originalWindowedWavePacket,originalGroupedWavePacket,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem actualGroupedPhysical_support (q Ω:LinePacket)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    (ν H K R:ℝ)(hH:0 < H)(hK:0 < K)
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (J:Finset ℤ)(coeff:ℤ→ℂ):
    ForwardSupport (actualGroupedPhysical q Ω φ hf ν H K R hH hK hS hΩ J coeff)
      {ξ| |twoPi*ξ 0-ν| ≤ 2/H ∧ |ξ 1-cyclePhase φ (ξ 0)| ≤ R/K^2}:=by
  unfold actualGroupedPhysical
  apply forwardFreq_sum
  intro j hj ξ hx
  have hh:𝓕 (originalSinglePhysical q Ω φ hf ν H K (tubeTranslation H j) R hH hK hS hΩ) ξ ≠ 0:=by
    intro hz
    apply hx
    change 𝓕 (phaseAdjustedCoeff ν H coeff j • originalSinglePhysical q Ω φ hf ν H K (tubeTranslation H j) R hH hK hS hΩ) ξ=0
    rw [FourierTransform.fourier_smul,SchwartzMap.smul_apply]
    rw [hz,smul_zero]
  exact originalSinglePhysical_forwardSupport q Ω φ hf ν H K (tubeTranslation H j) R hH hK hS hΩ hh

theorem actualGroupedPhysical_decay (q Ω:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2){M:ℝ}(hM:0 ≤ M)(N:ℕ):
    ∃C:ℝ,0 ≤ C ∧ ∀(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)(ν H K W b R:ℝ)
      (hH:8 ≤ H)(hHK:H ≤ K),
      W=K^2/H → |ν| ≤ 2 →
      (∀x∈phaseDomain,∀j:ℕ,2 ≤ j → j ≤ max 2 N → |iteratedDeriv j φ x| ≤ M) →
      ∀(hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R),
      ∀(J:Finset ℤ)(coeff:ℤ→ℂ),(∀j∈J,b≤tubeTranslation H j ∧ tubeTranslation H j≤b+W) →
      ∀z:Plane,‖actualGroupedPhysical q Ω φ hf ν H K R (by linarith) (by linarith) hS hΩ J coeff z‖ ≤
        C*Real.sqrt (W*groupedPacketMass H J coeff)/H*leafTimeDecay K z*
          tubeWeight W (deriv φ ν) b N z:=by
  obtain ⟨C,hC,h⟩:=original_windowedWavePacket_decay q Ω hq hS hM N
  refine ⟨C,hC,?_⟩
  intro φ hf ν H K W b R hH hHK hWdef hν hDer hΩ J coeff hJ z
  have hh:=h φ hf ν H K W b hH hHK hWdef hν hDer J (phaseAdjustedCoeff ν H coeff) hJ z
  rw [phaseAdjustedCoeff_mass] at hh
  simpa only [actualGroupedPhysical_apply q Ω φ hf ν H K R hH (by linarith) hν hS hΩ J coeff z] using hh

end
end R532.Decoupling
