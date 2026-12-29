module
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical Topology ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 3000000

abbrev GlideL2:=Lp ℂ 2 (volume:Measure ℝ)
abbrev GlideSchwartz:=SchwartzMap ℝ ℂ

/-- Original angular-frequency phase, using the actual normalized
Mathlib Fourier transform, so ξ=2π η. -/
def glidePhase (α t η:ℝ):ℂ:=
  Complex.exp ((t*|2*Real.pi*η|^α:ℝ)*Complex.I)

theorem glidePhase_norm (α t η:ℝ):‖glidePhase α t η‖=1:=by
  rw [glidePhase,Complex.norm_exp]
  simp [Complex.mul_re]

theorem glidePhase_continuous {α:ℝ}(hα:0<α)(t:ℝ):Continuous (glidePhase α t):=by
  unfold glidePhase
  fun_prop (disch:=positivity)

theorem glidePhase_measurable (α t:ℝ):Measurable (glidePhase α t):=by
  unfold glidePhase
  fun_prop

theorem glidePhase_mul_memLp (α t:ℝ)(f:GlideL2):
    MemLp (fun η=>glidePhase α t η*f η) 2 volume:=by
  apply (Lp.memLp f).of_le_mul (c:=1)
  · exact ((glidePhase_measurable α t).mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
  · exact ae_of_all _ (fun η=>by rw [norm_mul,glidePhase_norm])

def glidePhaseMul (α t:ℝ)(f:GlideL2):GlideL2:=
  (glidePhase_mul_memLp α t f).toLp _

theorem glidePhaseMul_ae (α t:ℝ)(f:GlideL2):
    (glidePhaseMul α t f:ℝ → ℂ)=ᵐ[volume]fun η=>glidePhase α t η*f η:=
  MemLp.coeFn_toLp _

theorem glidePhaseMul_norm (α t:ℝ)(f:GlideL2):‖glidePhaseMul α t f‖=‖f‖:=by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [glidePhaseMul_ae α t f] with η hη
  rw [hη,norm_mul,glidePhase_norm,one_mul]

def glidePhaseLinear (α t:ℝ):GlideL2 →ₗ[ℂ]GlideL2 where
  toFun:=glidePhaseMul α t
  map_add' f g:=by
    apply Lp.ext
    filter_upwards [glidePhaseMul_ae α t (f+g),glidePhaseMul_ae α t f,glidePhaseMul_ae α t g,
      Lp.coeFn_add f g,Lp.coeFn_add (glidePhaseMul α t f) (glidePhaseMul α t g)] with x h1 h2 h3 h4 h5
    rw [h1,h5,h4]
    simp [Pi.add_apply,h2,h3,mul_add]
  map_smul' c f:=by
    apply Lp.ext
    filter_upwards [glidePhaseMul_ae α t (c•f),glidePhaseMul_ae α t f,
      Lp.coeFn_smul c f,Lp.coeFn_smul c (glidePhaseMul α t f)] with x h1 h2 h3 h4
    change glidePhaseMul α t (c•f) x=(c•glidePhaseMul α t f) x
    rw [h1,h4,h3]
    simp only [Pi.smul_apply,smul_eq_mul,h2]
    ring

def glidePhaseCLM (α t:ℝ):GlideL2 →L[ℂ]GlideL2:=
  (glidePhaseLinear α t).mkContinuous 1 (fun f=>by change ‖glidePhaseMul α t f‖ ≤ 1*‖f‖;rw [glidePhaseMul_norm,one_mul])

/-- The genuine unitary L² fractional Schrödinger evolution. -/
def glideEvolution (α t:ℝ):GlideL2 →L[ℂ]GlideL2:=
  fourierInvCLM ℂ GlideL2 ∘L glidePhaseCLM α t ∘L fourierCLM ℂ GlideL2

theorem glideEvolution_norm (α t:ℝ)(f:GlideL2):
    ‖glideEvolution α t f‖=‖f‖:=by
  change ‖𝓕⁻ (glidePhaseMul α t (𝓕 f))‖=‖f‖
  change ‖(Lp.fourierTransformₗᵢ ℝ ℂ).symm (glidePhaseMul α t (𝓕 f))‖=‖f‖
  rw [LinearIsometryEquiv.norm_map,glidePhaseMul_norm,Lp.norm_fourier_eq]

def glideWaveFourier (α t:ℝ)(f:GlideSchwartz)(η:ℝ):ℂ:=
  glidePhase α t η*(𝓕 f) η

theorem glideWaveFourier_integrable (α t:ℝ)(f:GlideSchwartz):Integrable (glideWaveFourier α t f):=
  Integrable.bdd_mul (𝓕 f).integrable (glidePhase_measurable α t).aestronglyMeasurable
    (ae_of_all _ (fun η=>by rw [glidePhase_norm]))

def glideObserve (α t:ℝ)(f:GlideSchwartz)(x:ℝ):ℂ:=
  (𝓕⁻ (glideWaveFourier α t f)) x

theorem glideObserve_bound (α t:ℝ)(f:GlideSchwartz)(x:ℝ):
    ‖glideObserve α t f x‖ ≤ ∫η,‖(𝓕 f) η‖:=by
  unfold glideObserve
  rw [Real.fourierInv_eq_fourier_neg]
  apply (Real.norm_fourier_le_integral_norm _ _).trans_eq
  apply integral_congr_ae
  exact ae_of_all _ (fun η=>by change ‖glidePhase α t η*(𝓕 f) η‖=‖(𝓕 f) η‖;rw [norm_mul,glidePhase_norm,one_mul])

theorem glideObserve_continuous (α t:ℝ)(f:GlideSchwartz):Continuous (glideObserve α t f):=by
  unfold glideObserve
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop :Continuous (fun p:ℝ × ℝ=>(-innerₗ ℝ) p.1 p.2)) (glideWaveFourier_integrable α t f)

theorem glideObserve_ae (α t:ℝ)(f:GlideSchwartz):
    (glideEvolution α t (f.toLp 2):ℝ → ℂ)=ᵐ[volume]glideObserve α t f:=by
  let g:=glidePhaseMul α t ((𝓕 f).toLp 2)
  have hG:(g:ℝ → ℂ)=ᵐ[volume]glideWaveFourier α t f:=by
    filter_upwards [glidePhaseMul_ae α t ((𝓕 f).toLp 2),(𝓕 f).coeFn_toLp (p:=2) (by norm_num) volume] with x h1 h2
    rw [h1,h2]
    rfl
  have hGint:Integrable (g:ℝ → ℂ):=(glideWaveFourier_integrable α t f).congr hG.symm
  have hU:glideEvolution α t (f.toLp 2)=𝓕⁻ g:=by
    change 𝓕⁻ (glidePhaseMul α t (𝓕 (f.toLp 2)))=_
    rw [SchwartzMap.toLp_fourier_eq]
  rw [hU]
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕⁻ g)).locallyIntegrable (by norm_num)
  · exact (glideObserve_continuous α t f).locallyIntegrable
  intro q hq hqc
  let v:GlideSchwartz:=(hqc.comp_left rfl :HasCompactSupport (Complex.ofRealCLM ∘ q)).toSchwartzMap (by fun_prop)
  have hTest:∀x:ℝ,v x=(q x:ℂ):=fun _=>rfl
  have hTD:=Lp.fourierInv_toTemperedDistribution_eq g
  have H:=congrArg (fun T:TemperedDistribution ℝ ℂ=>T v) hTD
  simp only [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply] at H
  have hI:=VectorFourier.integral_fourierIntegral_smul_eq_flip (μ:=volume) (ν:=volume) (L:= -innerₗ ℝ)
    (f:=glideWaveFourier α t f) (g:=(v:ℝ → ℂ)) Real.continuous_fourierChar
    (by fun_prop :Continuous (fun p:ℝ × ℝ=>(-innerₗ ℝ) p.1 p.2))
    (glideWaveFourier_integrable α t f) v.integrable
  have hSwap:(∫x:ℝ,glideObserve α t f x*v x)=∫η:ℝ,glideWaveFourier α t f η*(𝓕⁻ v) η:=by
    have hflip:(-innerₗ ℝ).flip = -innerₗ ℝ:=by
      ext x y
      simp [real_inner_comm]
    rw [hflip] at hI
    have hEq(g:ℝ → ℂ)(x:ℝ):VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ) g x=(𝓕⁻ g) x:=by
      rw [Real.fourierInv_eq]
      simp [VectorFourier.fourierIntegral]
    have hSch(x:ℝ):(𝓕⁻ (v:ℝ → ℂ)) x=(𝓕⁻ v) x:=congrFun (SchwartzMap.fourierInv_coe v) x
    simp_rw [hEq,smul_eq_mul] at hI
    calc
      _=∫x:ℝ,glideWaveFourier α t f x*(𝓕⁻ (v:ℝ → ℂ)) x:=hI
      _=_:=by
        apply integral_congr_ae
        exact ae_of_all _ (fun x=>congrArg (fun y:ℂ=>glideWaveFourier α t f x*y) (hSch x))
  calc
    _=∫x:ℝ,v x*(𝓕⁻ g) x:=by apply integral_congr_ae;exact ae_of_all _ (fun x=>by change q x • (𝓕⁻ g) x=v x*(𝓕⁻ g) x;rw [hTest];rfl)
    _=∫η:ℝ,(𝓕⁻ v) η*g η:=by simpa only [smul_eq_mul] using H.symm
    _=∫η:ℝ,glideWaveFourier α t f η*(𝓕⁻ v) η:=by apply integral_congr_ae;filter_upwards [hG] with x hx;rw [hx,mul_comm]
    _=∫x:ℝ,glideObserve α t f x*v x:=hSwap.symm
    _=_:=by apply integral_congr_ae;exact ae_of_all _ (fun x=>by change glideObserve α t f x*v x=q x • glideObserve α t f x;rw [hTest,mul_comm];rfl)

end
end R532
