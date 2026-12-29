module
public import R532.Gliding.BandpassL1

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology BigOperators FourierTransform SchwartzMap ContDiff ComplexConjugate
noncomputable section

theorem glideJapanese_even (x:ℝ):actualJapanese (-x)=actualJapanese x:=by simp [actualJapanese]

theorem glideLogLevel_even (j:ℕ)(x:ℝ):actualLogLevel j (-x)=actualLogLevel j x:=by
  induction j with
  | zero=>exact glideJapanese_even x
  | succ j ih=>change actualLogStep (actualLogLevel j (-x))=actualLogStep (actualLogLevel j x);rw [ih]

theorem glidePaperSymbol_conj (s γ κ τ η:ℝ):
    glidePaperSymbol s γ κ τ (-η)=conj (glidePaperSymbol s γ κ τ η):=by
  unfold glidePaperSymbol actualLogWeight
  rw [Complex.conj_ofReal,show 2*Real.pi*(-η)=-(2*Real.pi*η) by ring,glideJapanese_even]
  simp only [glideLogLevel_even]

theorem glideTranslateSymbol_conj (x η:ℝ):glideTranslateSymbol x (-η)=conj (glideTranslateSymbol x η):=by
  unfold glideTranslateSymbol
  rw [← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem glideBandpass_conj {R S:ℝ}(hR:0<R)(hS:0<S)(η:ℝ):
    glideBandpass R S hR hS (-η)=conj (glideBandpass R S hR hS η):=by
  simp only [glideBandpass_apply,Complex.conj_ofReal,neg_div,glideCutoff_even]

theorem glideBandpassSumSpectrum_conj {ι:Type*}(I:Finset ι)(X:ι→ℝ)(h R S:ℝ)(hR:0<R)(hS:0<S)(η:ℝ):
    glideBandpassSumSpectrum I X h R S hR hS (-η)=conj (glideBandpassSumSpectrum I X h R S hR hS η):=by
  simp only [glideBandpassSumSpectrum_apply,glideTranslateSymbol_conj,glideBandpass_conj,map_mul,map_sum,Complex.conj_ofReal]

theorem glideInverse_real_of_conj (f:GlideSchwartz)(hf:∀η,f (-η)=conj (f η)):
    glideReal (𝓕⁻ f):=by
  intro x
  let F:ℝ→ℂ:=fun η=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*f η
  have hEq:(𝓕⁻ f) x=∫η,F η:=glideInverse_integral f x
  have hF:∀η,F (-η)=conj (F η):=by
    intro η
    unfold F
    rw [hf,map_mul,← Complex.exp_conj]
    congr 2
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  have hC:conj (∫η,F η)=∫η,F η:=by
    rw [← integral_conj]
    simp_rw [← hF]
    exact integral_neg_eq_self F volume
  rw [hEq]
  have hI:=congrArg Complex.im hC
  simp only [Complex.conj_im] at hI
  linarith

theorem glideBandpassInput_real {ι:Type*}(I:Finset ι)(X:ι→ℝ)(h R S:ℝ)(hR:0<R)(hS:0<S)(s γ κ τ:ℝ):
    glideReal (glideBandpassInput I X h R S hR hS s γ κ τ):=by
  let f:=glideBandpassInput I X h R S hR hS s γ κ τ
  have H:∀η,(𝓕 f) (-η)=conj ((𝓕 f) η):=by
    intro η
    unfold f
    rw [glideBandpassInput_fourier,glideBandpassInput_fourier,glidePaperSymbol_conj,glideBandpassSumSpectrum_conj,map_mul]
  have hR:=glideInverse_real_of_conj (𝓕 f) H
  simpa using hR

end
end R532
