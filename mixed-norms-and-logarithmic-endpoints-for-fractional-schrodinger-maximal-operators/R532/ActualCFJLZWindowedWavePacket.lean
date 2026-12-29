module
public import R532.ActualCFJLZGroupedWavePacket

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 1500000

def originalWindowedWavePacket (q Ω:LinePacket)(φ:ℝ→ℝ)(ν H K:ℝ)(J:Finset ℤ)(coeff:ℤ→ℂ)(z:Plane):ℂ:=
  Ω (z 1/K^2)*originalGroupedWavePacket q φ ν H J coeff z

theorem original_windowedWavePacket_decay (q Ω:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2){M:ℝ}(hM:0 ≤ M)(N:ℕ):
    ∃C:ℝ,0 ≤ C ∧ ∀(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)(ν H K W b:ℝ),
      8 ≤ H → H ≤ K → W=K^2/H → |ν| ≤ 2 →
      (∀x∈phaseDomain,∀j:ℕ,2 ≤ j → j ≤ max 2 N → |iteratedDeriv j φ x| ≤ M) →
      ∀(J:Finset ℤ)(coeff:ℤ→ℂ),(∀j∈J,b≤tubeTranslation H j ∧ tubeTranslation H j≤b+W) →
      ∀z:Plane,‖originalWindowedWavePacket q Ω φ ν H K J coeff z‖ ≤
        C*Real.sqrt (W*groupedPacketMass H J coeff)/H*leafTimeDecay K z*
          tubeWeight W (deriv φ ν) b N z:=by
  obtain ⟨C,hC,h⟩:=original_groupedWavePacket_decay q hq hS hM N
  obtain ⟨D,hD,hΩ⟩:=linePacket_time_decay Ω N
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  intro φ hf ν H K W b hH hHK hWdef hν hDer J coeff hJ z
  have hHp:0 < H:=by linarith
  have hK:0 < K:=hHp.trans_le hHK
  have hW:0 < W:=by rw [hWdef]; positivity
  have hF:=h φ hf ν H K W b hH hHK hWdef hν hDer J coeff hJ z
  have hdec:=hΩ (z 1/K^2)
  rw [abs_div,abs_of_pos (sq_pos_of_pos hK)] at hdec
  unfold originalWindowedWavePacket
  rw [norm_mul]
  calc
    _ ≤ ‖Ω (z 1/K^2)‖*(C*Real.sqrt (W*groupedPacketMass H J coeff)/H*(1+|z 1|/K^2)^N*
        tubeWeight W (deriv φ ν) b N z):=mul_le_mul_of_nonneg_left hF (norm_nonneg _)
    _ = (C*Real.sqrt (W*groupedPacketMass H J coeff)/H*tubeWeight W (deriv φ ν) b N z)*
        (‖Ω (z 1/K^2)‖*(1+|z 1|/K^2)^N):=by ring
    _ ≤ (C*Real.sqrt (W*groupedPacketMass H J coeff)/H*tubeWeight W (deriv φ ν) b N z)*
        (D*lineDecay 1 (z 1/K^2)):=mul_le_mul_of_nonneg_left hdec (mul_nonneg (by positivity) (tubeWeight_pos hW _ _ _ _).le)
    _ = _:=by unfold leafTimeDecay; ring

end
end R532.Decoupling
