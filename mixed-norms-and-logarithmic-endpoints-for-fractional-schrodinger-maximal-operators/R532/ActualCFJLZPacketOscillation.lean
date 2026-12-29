module
public import R532.ActualCFJLZTubeReconstructionSum

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology FourierTransform SchwartzMap ContDiff

def cfjlzPacketTest (m:ℝ→ℂ)(ν S:ℝ)(s:ℝ):ℂ:=m (ν+s/S)

theorem cfjlzPacketTest_smooth (m:ℝ→ℂ)(hm:ContDiff ℝ ∞ m)(ν S:ℝ):
    ContDiff ℝ ∞ (cfjlzPacketTest m ν S):=hm.comp (contDiff_const.add (contDiff_id.div_const _))

theorem cfjlzPacketTest_derivative (m:ℝ→ℂ)(hm:ContDiff ℝ ∞ m)(ν S:ℝ)(j:ℕ)(s:ℝ):
    iteratedDeriv j (cfjlzPacketTest m ν S) s=(S⁻¹:ℝ)^j • iteratedDeriv j m (ν+s/S):=by
  unfold cfjlzPacketTest
  rw [show (fun s=>m (ν+s/S))=(fun s=>m (ν+S⁻¹*s)) by funext x;congr 1;ring]
  rw [iteratedDeriv_comp_const_smul (f:=fun x:ℝ=>m (ν+x)) ((hm.comp (contDiff_const.add contDiff_id)).of_le (by simp)),
    iteratedDeriv_comp_const_add]
  dsimp only
  rw [show ν+S⁻¹*s=ν+s/S by ring]

def cfjlzPacketImag (φ:ℝ→ℝ)(ν S:ℝ)(s:ℝ):ℂ:=Complex.I*(scaledPhaseReal φ ν S s:ℂ)

theorem cfjlzPacketImag_smooth (φ:ℝ→ℝ)(hφ:ContDiffOn ℝ ∞ φ phaseDomain)(ν S:ℝ):
    ContDiff ℝ ∞ (cfjlzPacketImag φ ν S):=contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (scaledPhaseReal_smooth hφ ν S))

def cfjlzPacketOsc (φ:ℝ→ℝ)(hφ:ContDiffOn ℝ ∞ φ phaseDomain)(m:ℝ→ℂ)(hm:ContDiff ℝ ∞ m)(ν S t:ℝ):LinePacket:=
  (localFrequencyCutoff_compact.mul_right).toSchwartzMap
    (localFrequencyCutoff_smooth.mul ((cfjlzPacketTest_smooth m hm ν S).mul
        (oscMultiplier_smooth (cfjlzPacketImag_smooth φ hφ ν S) (t/S^2))))

theorem cfjlzPacketOsc_apply (φ:ℝ→ℝ)(hφ:ContDiffOn ℝ ∞ φ phaseDomain)(m:ℝ→ℂ)(hm:ContDiff ℝ ∞ m)(ν S t s:ℝ):
    cfjlzPacketOsc φ hφ m hm ν S t s=actualLocalTestPacket (cfjlzPacketTest m ν S) (cfjlzPacketTest_smooth m hm ν S) s*
      oscMultiplier (cfjlzPacketImag φ ν S) (t/S^2) s:=by
  change localFrequencyCutoff s*(cfjlzPacketTest m ν S s*oscMultiplier (cfjlzPacketImag φ ν S) (t/S^2) s)=_
  rw [actualLocalTestPacket_apply,mul_assoc]

/-- Exact physical angular-frequency inverse integral, including the
translation phase and the original (2π)⁻¹ normalization. -/
theorem cfjlzSingleMode_osc (φ:ℝ→ℝ)(hφ:ContDiffOn ℝ ∞ φ phaseDomain)(m:ℝ→ℂ)(hm:ContDiff ℝ ∞ m)
    {H ν:ℝ}(hH:16≤H)(hν:|ν|≤2)(j:ℤ)(z:Plane):
    actualPhaseEvolution φ (cfjlzSingleModeFrequency H ν j) m z=
      Complex.exp (Complex.I*((z.1*ν+z.2*φ ν:ℝ):ℂ))/(2*(Real.pi:ℂ)*(H/2:ℝ))*
      𝓕⁻ (cfjlzPacketOsc φ hφ m hm ν (H/2) z.2) ((z.1+z.2*deriv φ ν-cfjlzTubeShift H j)/(2*Real.pi*(H/2))):=by
  let S:=H/2
  have hS:0<S:=by dsimp [S];linarith
  let f:=fun ξ=>m ξ*physicalPhaseDensity φ (cfjlzSingleModeFrequency H ν j) z ξ
  let c:=Complex.exp (Complex.I*((z.1*ν+z.2*φ ν:ℝ):ℂ))/(2*(Real.pi:ℂ)*(S:ℂ))
  let u:ℝ:=(z.1+z.2*deriv φ ν-cfjlzTubeShift H j)/(2*Real.pi*S)
  have hEq:∀s,(S:ℂ)⁻¹*f (ν+s/S)=c*linePhase s u*cfjlzPacketOsc φ hφ m hm ν S z.2 s:=by
    intro s
    have hHs:H*(ν+s/S-ν)=2*s:=by dsimp [S];field_simp [show H≠0 by linarith];ring
    have hq:cfjlzTubeCutoff (2*s)=localFrequencyCutoff s:=by unfold cfjlzTubeCutoff;rw [show 2*s/2=s by ring]
    rw [cfjlzPacketOsc_apply,actualLocalTestPacket_apply]
    unfold f physicalPhaseDensity cfjlzSingleModeFrequency
    rw [hHs,hq]
    by_cases hs:s∈Icc (-1:ℝ) 1
    · have hPhase:=scaledPhaseReal_value_eq φ (show 8≤S by dsimp [S];linarith) hν ((abs_le.mpr hs).trans (by norm_num))
      have hExp:Complex.exp (Complex.I*((z.1*(ν+s/S)+z.2*φ (ν+s/S):ℝ):ℂ))*
          cfjlzFourierMode j (2*s)=Complex.exp (Complex.I*((z.1*ν+z.2*φ ν:ℝ):ℂ))*
          linePhase s u*oscMultiplier (cfjlzPacketImag φ ν S) (z.2/S^2) s:=by
        unfold cfjlzFourierMode linePhase oscMultiplier cfjlzPacketImag u
        rw [hPhase]
        simp only [←Complex.exp_add]
        congr 1
        push_cast
        unfold cfjlzTubeShift
        push_cast
        have hSC:(S:ℂ)≠0:=by exact_mod_cast hS.ne'
        have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
        have hSH:(H:ℂ)=2*(S:ℂ):=by dsimp [S];push_cast;ring
        rw [hSH]
        field_simp [hSC,hπ]
        <;>ring
      unfold c cfjlzPacketTest
      have hSC:(S:ℂ)≠0:=by exact_mod_cast hS.ne'
      have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
      calc
        _=(S:ℂ)⁻¹/(2*(Real.pi:ℂ))*m (ν+s/S)*localFrequencyCutoff s*
          (Complex.exp (Complex.I*((z.1*(ν+s/S)+z.2*φ (ν+s/S):ℝ):ℂ))*cfjlzFourierMode j (2*s)):=by ring
        _=_:=by rw [hExp];field_simp [hSC,hπ] <;> ring
    · have he:localFrequencyCutoff s=0:=by by_contra! hh;exact hs (localFrequencyCutoff_support hh)
      simp [he]
  change (∫ξ,f ξ)=c*𝓕⁻ (cfjlzPacketOsc φ hφ m hm ν S z.2) u
  rw [lineFourierInv_integral,←integral_const_mul]
  have HH:(∫s,(S:ℂ)⁻¹*f (ν+s/S))=∫ξ,f ξ:=by
    rw [integral_const_mul,real_affine_frequency_integral _ _ hS,Complex.real_smul,←mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hS.ne'),one_mul]
  rw [←HH]
  apply integral_congr_ae
  exact ae_of_all _ (fun s=>(hEq s).trans (by ring))

end R532.CFJLZSelection
