module
public import R532.Gliding.PaperWeight
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology BigOperators FourierTransform SchwartzMap ContDiff
noncomputable section

/-- The actual even smooth cutoff equal to one on [-1,1], zero off [-2,2]. -/
def glideCutoff (x:ℝ):ℝ:=Real.smoothTransition ((4-x^2)/3)

theorem glideCutoff_smooth:ContDiff ℝ (⊤:ℕ∞) glideCutoff:=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem glideCutoff_bounds (x:ℝ):0≤glideCutoff x ∧ glideCutoff x≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem glideCutoff_even (x:ℝ):glideCutoff (-x)=glideCutoff x:=by simp [glideCutoff]

theorem glideCutoff_one {x:ℝ}(hx:|x|≤1):glideCutoff x=1:=by
  unfold glideCutoff
  apply Real.smoothTransition.one_of_one_le
  have H:x^2≤1:=by
    have H:=pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs,one_pow] at H
    exact H
  linarith

theorem glideCutoff_zero {x:ℝ}(hx:2≤|x|):glideCutoff x=0:=by
  unfold glideCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have H:4≤x^2:=by
    have H:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hx 2
    rw [sq_abs] at H
    norm_num at H
    exact H
  linarith

def glideCutoffFn (R η:ℝ):ℂ:=(glideCutoff (η/R):ℂ)

theorem glideCutoffFn_smooth (R:ℝ):ContDiff ℝ (⊤:ℕ∞) (glideCutoffFn R):=
  Complex.ofRealCLM.contDiff.comp (glideCutoff_smooth.comp (by fun_prop))

theorem glideCutoffFn_support {R:ℝ}(hR:0<R):Function.support (glideCutoffFn R)⊆Icc (-2*R) (2*R):=by
  intro η hη
  by_contra! hh
  have hA:2*R≤|η|:=by
    change ¬(-2*R≤η ∧ η≤2*R) at hh
    rw [show -2*R=-(2*R) by ring,← abs_le] at hh
    exact (lt_of_not_ge hh).le
  have hB:2≤|η/R|:=by rw [abs_div,abs_of_pos hR];exact (le_div_iff₀ hR).mpr hA
  exact hη (by simp [glideCutoffFn,glideCutoff_zero hB])

def glideCutoffSchwartz (R:ℝ)(hR:0<R):GlideSchwartz:=
  (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (glideCutoffFn_support hR)).toSchwartzMap (glideCutoffFn_smooth R)

theorem glideCutoffSchwartz_apply {R:ℝ}(hR:0<R)(η:ℝ):glideCutoffSchwartz R hR η=glideCutoffFn R η:=rfl

/-- Mathematical Fourier coordinates η=ξ/2π. Physical cutoffs are
χ(ξ/(AN))−χ(ξ/(bN)); use the corresponding positive Mathlib scales R,S. -/
def glideBandpass (R S:ℝ)(hR:0<R)(hS:0<S):GlideSchwartz:=
  glideCutoffSchwartz R hR-glideCutoffSchwartz S hS

theorem glideBandpass_apply {R S:ℝ}(hR:0<R)(hS:0<S)(η:ℝ):
    glideBandpass R S hR hS η=(glideCutoff (η/R)-glideCutoff (η/S):ℝ):=by
  simp [glideBandpass,glideCutoffSchwartz_apply,glideCutoffFn]

theorem glideBandpass_zero_low {R S:ℝ}(hR:0<R)(hS:0<S)(hSR:S≤R){η:ℝ}(hη:|η|≤S):
    glideBandpass R S hR hS η=0:=by
  rw [glideBandpass_apply,glideCutoff_one (by rw [abs_div,abs_of_pos hR,div_le_one hR];exact hη.trans hSR),glideCutoff_one (by rw [abs_div,abs_of_pos hS,div_le_one hS];exact hη),sub_self,Complex.ofReal_zero]

theorem glideBandpass_one {R S:ℝ}(hR:0<R)(hS:0<S){η:ℝ}(hη:2*S≤|η|)(hη':|η|≤R):
    glideBandpass R S hR hS η=1:=by
  rw [glideBandpass_apply,glideCutoff_one (by rwa [abs_div,abs_of_pos hR,div_le_one hR]),glideCutoff_zero (by rwa [abs_div,abs_of_pos hS,le_div_iff₀ hS]),sub_zero,Complex.ofReal_one]

theorem glideBandpass_bound {R S:ℝ}(hR:0<R)(hS:0<S)(η:ℝ):‖glideBandpass R S hR hS η‖≤1:=by
  rw [glideBandpass_apply,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [(glideCutoff_bounds (η/R)).1,(glideCutoff_bounds (η/R)).2,(glideCutoff_bounds (η/S)).1,(glideCutoff_bounds (η/S)).2]

def glideTranslateSymbol (x η:ℝ):ℂ:=Complex.exp ((-2*Real.pi*x*η:ℝ)*Complex.I)

theorem glideTranslateSymbol_temperate (x:ℝ):(glideTranslateSymbol x).HasTemperateGrowth:=
  Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

def glideTranslatedSpectrum (R S:ℝ)(hR:0<R)(hS:0<S)(x:ℝ):GlideSchwartz:=
  SchwartzMap.smulLeftCLM ℂ (glideTranslateSymbol x) (glideBandpass R S hR hS)

theorem glideTranslatedSpectrum_apply {R S:ℝ}(hR:0<R)(hS:0<S)(x η:ℝ):
    glideTranslatedSpectrum R S hR hS x η=glideTranslateSymbol x η*glideBandpass R S hR hS η:=by
  rw [glideTranslatedSpectrum,SchwartzMap.smulLeftCLM_apply_apply (glideTranslateSymbol_temperate x),smul_eq_mul]

def glideBandpassSumSpectrum {ι:Type*}(I:Finset ι)(X:ι→ℝ)(h R S:ℝ)(hR:0<R)(hS:0<S):GlideSchwartz:=
  (h:ℂ) • ∑i∈I,glideTranslatedSpectrum R S hR hS (X i)

def glideBandpassSum {ι:Type*}(I:Finset ι)(X:ι→ℝ)(h R S:ℝ)(hR:0<R)(hS:0<S):GlideSchwartz:=
  𝓕⁻ (glideBandpassSumSpectrum I X h R S hR hS)

theorem glideBandpassSum_fourier {ι:Type*}(I:Finset ι)(X:ι→ℝ)(h R S:ℝ)(hR:0<R)(hS:0<S):
    𝓕 (glideBandpassSum I X h R S hR hS)=glideBandpassSumSpectrum I X h R S hR hS:=by simp [glideBandpassSum]

theorem glideBandpassSumSpectrum_apply {ι:Type*}(I:Finset ι)(X:ι→ℝ)(h R S:ℝ)(hR:0<R)(hS:0<S)(η:ℝ):
    glideBandpassSumSpectrum I X h R S hR hS η=
      (h:ℂ)*(∑i∈I,glideTranslateSymbol (X i) η)*glideBandpass R S hR hS η:=by
  simp only [glideBandpassSumSpectrum,SchwartzMap.smul_apply,SchwartzMap.sum_apply,smul_eq_mul,glideTranslatedSpectrum_apply]
  rw [← Finset.sum_mul];ring

theorem glidePaperSymbol_neg_inverse (s γ κ τ η:ℝ):
    glidePaperSymbol s γ κ τ η*glidePaperSymbol (-s) (-γ) (-κ) (-τ) η=1:=by
  unfold glidePaperSymbol actualLogWeight
  rw [← Complex.ofReal_mul]
  norm_cast
  have hJ:=lt_of_lt_of_le zero_lt_one (actualJapanese_ge_one (2*Real.pi*η))
  have h₁:=actualLogLevel_pos 1 (2*Real.pi*η)
  have h₂:=actualLogLevel_pos 2 (2*Real.pi*η)
  have h₃:=actualLogLevel_pos 3 (2*Real.pi*η)
  rw [Real.rpow_neg hJ.le,Real.rpow_neg h₁.le,Real.rpow_neg h₂.le,Real.rpow_neg h₃.le]
  field_simp [Real.rpow_pos_of_pos hJ s |>.ne',Real.rpow_pos_of_pos h₁ γ |>.ne',Real.rpow_pos_of_pos h₂ κ |>.ne',Real.rpow_pos_of_pos h₃ τ |>.ne']

def glideBandpassInput {ι:Type*}(I:Finset ι)(X:ι→ℝ)(h R S:ℝ)(hR:0<R)(hS:0<S)(s γ κ τ:ℝ):GlideSchwartz:=
  SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (-s) (-γ) (-κ) (-τ)) (glideBandpassSum I X h R S hR hS)

theorem glideBandpassInput_fourier {ι:Type*}(I:Finset ι)(X:ι→ℝ)(h R S:ℝ)(hR:0<R)(hS:0<S)(s γ κ τ η:ℝ):
    (𝓕 (glideBandpassInput I X h R S hR hS s γ κ τ)) η=
      glidePaperSymbol (-s) (-γ) (-κ) (-τ) η*glideBandpassSumSpectrum I X h R S hR hS η:=by
  rw [glideBandpassInput,SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,glideBandpassSum_fourier,
    SchwartzMap.smulLeftCLM_apply_apply (glidePaperSymbol_temperate _ _ _ _),smul_eq_mul]

theorem glideBandpassInput_weighted {ι:Type*}(I:Finset ι)(X:ι→ℝ)(h R S:ℝ)(hR:0<R)(hS:0<S)(s γ κ τ:ℝ):
    SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol s γ κ τ) (glideBandpassInput I X h R S hR hS s γ κ τ)=
      glideBandpassSum I X h R S hR hS:=by
  unfold glideBandpassInput
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (glidePaperSymbol_temperate _ _ _ _) (glidePaperSymbol_temperate _ _ _ _)]
  have hEq:(glidePaperSymbol s γ κ τ)*(glidePaperSymbol (-s) (-γ) (-κ) (-τ))=fun _=>1:=funext (glidePaperSymbol_neg_inverse s γ κ τ)
  rw [hEq]
  simp

end
end R532
