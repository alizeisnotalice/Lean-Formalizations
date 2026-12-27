module
public import R551.ActualLaplaceLine
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
@[expose] public section
noncomputable section
namespace R551
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace FourierTransform ContDiff

theorem angularFourier_zero_ae {d : ℕ} {f : Space d → ℂ} (hf : Integrable f)
    (hz : ∀ ξ, angularFourier f ξ=0) : f =ᵐ[volume] 0 := by
  have hstd (ξ : Space d) : 𝓕 f ξ = 0 := by
    have h := hz ((2*Real.pi) • ξ)
    rw [angularFourier_eq_standard,smul_smul,inv_mul_cancel₀ (by positivity : 2*Real.pi≠0),one_smul] at h
    exact h
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hcompact
  let G : SchwartzMap (Space d) ℂ :=
    (hcompact.comp_left (g:=Complex.ofRealCLM) rfl).toSchwartzMap
      (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  let H : SchwartzMap (Space d) ℂ := 𝓕⁻ G
  have hH : Integrable H := H.integrable
  have he := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ (Space d)) Real.continuous_fourierChar
      (show Continuous fun p : Space d × Space d => ⟪p.1,p.2⟫ from continuous_inner)
      hf hH
  have htransform : (𝓕 (H : Space d → ℂ)) = G := by
    rw [SchwartzMap.fourier_coe]
    exact congrArg (fun W : SchwartzMap (Space d) ℂ => (W : Space d → ℂ))
      (FourierTransform.fourier_fourierInv_eq G)
  have hswap : ∫ t, 𝓕 f t • H t = ∫ t, f t • (𝓕 (H : Space d → ℂ)) t := by
    simpa [Real.fourier_eq,VectorFourier.fourierIntegral,LinearMap.flip_apply,real_inner_comm] using he
  simp only [hstd,zero_smul,integral_zero,htransform] at hswap
  calc _ = ∫ t, f t • G t := ?_
    _ = 0 := hswap.symm
  apply integral_congr_ae
  filter_upwards with t
  change (g t:ℝ) • f t = f t*(g t:ℂ)
  rw [Complex.real_smul]
  ring

theorem angularFourier_phase_ae {d : ℕ} {f g : Space d → ℂ}
    (hf : Integrable f) (hg : Integrable g) (c : ℂ)
    (he : ∀ ξ, angularFourier f ξ=c*angularFourier g ξ) :
    f =ᵐ[volume] fun t => c*g t := by
  have h : Integrable (fun t => f t-c*g t) := hf.sub (hg.const_mul c)
  have hzero (ξ : Space d) : angularFourier (fun t => f t-c*g t) ξ = 0 := by
    have hf' : Integrable (fun t => f t*angularModulation ξ t) :=
      hf.mul_bdd (angularModulation_continuous ξ).aestronglyMeasurable
        (c:=1) (ae_of_all _ (fun t => (angularModulation_norm ξ t).le))
    have hg' : Integrable (fun t => g t*angularModulation ξ t) :=
      hg.mul_bdd (angularModulation_continuous ξ).aestronglyMeasurable
        (c:=1) (ae_of_all _ (fun t => (angularModulation_norm ξ t).le))
    unfold angularFourier
    simp_rw [sub_mul, mul_assoc]
    rw [integral_sub hf' (hg'.const_mul c),integral_const_mul,show (∫ t, f t*angularModulation ξ t)=angularFourier f ξ from rfl,
      show (∫ t, g t*angularModulation ξ t)=angularFourier g ξ from rfl,he,sub_self]
  filter_upwards [angularFourier_zero_ae h hzero] with t ht
  exact sub_eq_zero.mp ht

end R551
