module
public import R532.ActualCFJLZPacketOscillation

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology FourierTransform SchwartzMap ContDiff

theorem cfjlzPacket_osc_inv_bound (N:ℕ)(D M:ℝ)(hD:0≤D)(hM:0≤M):
    ∃C:ℝ,0≤C∧∀(φ:ℝ→ℝ)(hφ:ContDiffOn ℝ ∞ φ phaseDomain)(m:ℝ→ℂ)(hm:ContDiff ℝ ∞ m)
      (ν S t k:ℝ),1≤k→1+|t/S^2|≤k→0<S→
      (∀j≤N,∀s∈Icc (-1:ℝ) 1,‖iteratedDeriv j (cfjlzPacketTest m ν S) s‖≤D*k^j)→
      (∀j:ℕ,1≤j→j≤N→∀s∈Icc (-1:ℝ) 1,|iteratedDeriv j (scaledPhaseReal φ ν S) s|≤M)→
      ∀u,(2*Real.pi*|u|)^N*‖𝓕⁻ (cfjlzPacketOsc φ hφ m hm ν S t) u‖≤C*k^N:=by
  obtain ⟨B,hB,hQ⟩:=actualLocalTestPacket_derivative N D hD
  obtain ⟨C,hC,hKernel⟩:=actual_wavepacket_fourier_kernel_bound N B M hB hM
  refine ⟨C,hC,?_⟩
  intro φ hφ m hm ν S t k hk ht hS hTest hPhase u
  let q:=actualLocalTestPacket (cfjlzPacketTest m ν S) (cfjlzPacketTest_smooth m hm ν S)
  let g:=cfjlzPacketImag φ ν S
  have hg:ContDiff ℝ ∞ g:=cfjlzPacketImag_smooth φ hφ ν S
  have hI:∀s∈Icc (-1:ℝ) 1,(g s).re=0:=by simp [g,cfjlzPacketImag,Complex.mul_re]
  have hDer:∀s∈Icc (-1:ℝ) 1,∀j:ℕ,1≤j→j≤N→‖iteratedDeriv j g s‖≤M:=by
    intro s hs j hj hj'
    unfold g cfjlzPacketImag
    rw [iteratedDeriv_const_mul_field,complex_cast_iterated_deriv _ (scaledPhaseReal_smooth hφ ν S),norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]
    exact hPhase j hj hj' s hs
  exact hKernel q g hg k (t/S^2) hk ht (actualLocalTestPacket_support _ _)
    (hQ _ _ k hk hTest) hI hDer _ (cfjlzPacketOsc_apply φ hφ m hm ν S t) u

theorem cfjlzPacket_osc_inv_trivial (φ:ℝ→ℝ)(hφ:ContDiffOn ℝ ∞ φ phaseDomain)(m:ℝ→ℂ)(hm:ContDiff ℝ ∞ m)
    (ν S t D:ℝ)(hD:0≤D)(hM:∀s∈Icc (-1:ℝ) 1,‖m (ν+s/S)‖≤D)(u:ℝ):
    ‖𝓕⁻ (cfjlzPacketOsc φ hφ m hm ν S t) u‖≤2*D:=by
  let f:=cfjlzPacketOsc φ hφ m hm ν S t
  have hS:Function.support (f:ℝ→ℂ)⊆Icc (-1:ℝ) 1:=by
    intro s hs
    apply localFrequencyCutoff_support
    intro hh
    exact hs (by simp [f,cfjlzPacketOsc_apply,hh])
  have hP:∀s∈Icc (-1:ℝ) 1,‖f s‖≤D:=by
    intro s hs
    unfold f
    rw [cfjlzPacketOsc_apply,actualLocalTestPacket_apply,norm_mul,norm_mul,oscMultiplier_norm _ _ (by simp [cfjlzPacketImag,Complex.mul_re]),mul_one]
    exact (mul_le_mul_of_nonneg_right (localFrequencyCutoff_norm s) (norm_nonneg _)).trans_eq (one_mul _) |>.trans (hM s hs)
  have he:(fun s=>‖f s‖)=(Icc (-1:ℝ) 1).indicator (fun s=>‖f s‖):=by
    funext s
    by_cases hs:s∈Icc (-1:ℝ) 1
    · simp [hs]
    · have h:f s=0:=by by_contra! H;exact hs (hS H)
      simp [h,hs]
  apply (lineFourierInv_norm_le_L1 _ _).trans
  rw [he,integral_indicator measurableSet_Icc]
  calc
    _≤∫_ in Icc (-1:ℝ) 1,D:=setIntegral_mono_on f.integrable.norm.integrableOn (integrableOn_const (by simp)) measurableSet_Icc hP
    _=_:=by norm_num [setIntegral_const,Measure.real,Real.volume_Icc,smul_eq_mul] <;> ring

end R532.CFJLZSelection
