module
public import R551.ActualGaussianDensity
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set MeasureTheory
open scoped ENNReal ComplexConjugate

theorem gaussianCorrelation_integrable {d : ℕ} {f : Space d→ℂ} (hf : MemLp f 2 volume)
    (a : Space d) : Integrable (fun t => f t*(gaussianTranslate a t:ℂ)) :=
  hf.integrable_mul ((gaussianTranslate a).memLp 2 (by norm_num)).ofReal

theorem gaussian_pair_integral {d : ℕ} {f : Space d→ℂ} (hf : MemLp f 2 volume)
    (a b : Space d) : (∫ t, f t * (gaussianTest a b t:ℂ)) =
      gaussianCorrelation f a+gaussianCorrelation f b := by
  unfold gaussianTest gaussianCorrelation
  simp only [SchwartzMap.add_apply,Complex.ofReal_add,mul_add]
  exact integral_add (gaussianCorrelation_integrable hf a) (gaussianCorrelation_integrable hf b)

theorem gaussian_tests_total_real {d : ℕ} {f : Space d→ℝ} (hf : MemLp f 2 volume)
    (a : ℕ→Space d) (ha : DenseRange a)
    (hz : ∀ n, (∫ t, f t*gaussianTranslate (a n) t)=0) : f =ᵐ[volume] 0 := by
  have h := gaussian_tests_total_complex hf.ofReal a ha (fun n => by
    change (∫ t : Space d, (f t:ℂ)*(gaussianTranslate (a n) t:ℂ))=0
    simp_rw [←Complex.ofReal_mul]
    rw [integral_complex_ofReal,hz,Complex.ofReal_zero])
  filter_upwards [h] with t ht
  change (f t:ℂ)=0 at ht
  change f t=0
  exact_mod_cast ht

theorem pair_norm_cross {a b c d : ℂ} (ha : ‖a‖=‖c‖) (hb : ‖b‖=‖d‖)
    (hab : ‖a+b‖=‖c+d‖) : (a*conj b).re=(c*conj d).re := by
  have h1 := congrArg (fun r : ℝ => r^2) ha
  have h2 := congrArg (fun r : ℝ => r^2) hb
  have h3 := congrArg (fun r : ℝ => r^2) hab
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im] at h1 h2 h3
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith

theorem gaussianCorrelation_re_linear {d : ℕ} {f g : Space d→ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (a : Space d) (c e : ℂ) :
    (∫ t, ((f t*c-g t*e).re)*gaussianTranslate a t) =
      (gaussianCorrelation f a*c-gaussianCorrelation g a*e).re := by
  have hF := (gaussianCorrelation_integrable hf a).mul_const c
  have hG := (gaussianCorrelation_integrable hg a).mul_const e
  have h := integral_re (hF.sub hG)
  change (∫ t, ((f t * ↑(gaussianTranslate a t) * c) -
    (g t * ↑(gaussianTranslate a t) * e)).re) = _ at h
  simp only [Pi.sub_apply] at h
  rw [integral_sub hF hG,integral_mul_const,integral_mul_const] at h
  change (∫ t, (f t * ↑(gaussianTranslate a t)*c-g t*↑(gaussianTranslate a t)*e).re) =
    (gaussianCorrelation f a*c-gaussianCorrelation g a*e).re at h
  rw [←h]
  apply integral_congr_ae
  filter_upwards with t
  simp [Complex.mul_re, Complex.mul_im]
  ring

def realRankKernel {d : ℕ} (f g : Space d→ℂ) (t u : Space d) : ℝ :=
  (f t*conj (f u)-g t*conj (g u)).re

theorem gaussian_tests_rank_real {d : ℕ} {f g : Space d→ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (a : ℕ→Space d) (ha : DenseRange a)
    (he : ∀ i j, ‖∫ t, f t*(gaussianTest (a i) (a j) t:ℂ)‖ =
      ‖∫ t, g t*(gaussianTest (a i) (a j) t:ℂ)‖) :
    ∀ᵐ t ∂volume, ∀ᵐ u ∂volume, realRankKernel f g t u=0 := by
  have hsingle (i : ℕ) : ‖gaussianCorrelation f (a i)‖=‖gaussianCorrelation g (a i)‖ := by
    have hh := he i i
    rw [gaussian_pair_integral hf,gaussian_pair_integral hg,←two_smul ℕ,←two_smul ℕ,
      ←Nat.cast_smul_eq_nsmul ℂ,←Nat.cast_smul_eq_nsmul ℂ,norm_smul,norm_smul] at hh
    norm_num at hh
    linarith
  have hcross (i j : ℕ) : (gaussianCorrelation f (a i) * conj (gaussianCorrelation f (a j))).re =
      (gaussianCorrelation g (a i)*conj (gaussianCorrelation g (a j))).re := by
    have hh := he i j
    rw [gaussian_pair_integral hf,gaussian_pair_integral hg] at hh
    exact pair_norm_cross (hsingle i) (hsingle j) hh
  have hfirst (j : ℕ) : ∀ᵐ t ∂volume,
      (f t*conj (gaussianCorrelation f (a j))-g t*conj (gaussianCorrelation g (a j))).re=0 := by
    apply gaussian_tests_total_real
      (((hf.mul_const _).sub (hg.mul_const _)).re) a ha
    intro i
    change (∫ t, ((f t*conj (gaussianCorrelation f (a j))-g t*conj (gaussianCorrelation g (a j))).re)*gaussianTranslate (a i) t)=0
    rw [gaussianCorrelation_re_linear hf hg,Complex.sub_re,hcross i j,sub_self]
  filter_upwards [ae_all_iff.mpr hfirst] with t ht
  have hsecond : ∀ᵐ u ∂volume, (f u*conj (f t)-g u*conj (g t)).re=0 := by
    apply gaussian_tests_total_real (((hf.mul_const _).sub (hg.mul_const _)).re) a ha
    intro j
    change (∫ u, ((f u*conj (f t)-g u*conj (g t)).re)*gaussianTranslate (a j) u)=0
    rw [gaussianCorrelation_re_linear hf hg]
    have hh := ht j
    simp only [Complex.mul_re,Complex.sub_re,Complex.conj_re,Complex.conj_im] at hh ⊢
    linarith [show (gaussianCorrelation f (a j)).re*(f t).re=
      (f t).re*(gaussianCorrelation f (a j)).re by ring,
      show (gaussianCorrelation f (a j)).im*(f t).im=(f t).im*(gaussianCorrelation f (a j)).im by ring,
      show (gaussianCorrelation g (a j)).re*(g t).re=(g t).re*(gaussianCorrelation g (a j)).re by ring,
      show (gaussianCorrelation g (a j)).im*(g t).im=(g t).im*(gaussianCorrelation g (a j)).im by ring]
  filter_upwards [hsecond] with u hu
  unfold realRankKernel
  simp only [Complex.mul_re,Complex.sub_re,Complex.conj_re,Complex.conj_im] at hu ⊢
  linarith [show (f u).re*(f t).re=(f t).re*(f u).re by ring,
    show (f u).im*(f t).im=(f t).im*(f u).im by ring,
    show (g u).re*(g t).re=(g t).re*(g u).re by ring,
    show (g u).im*(g t).im=(g t).im*(g u).im by ring]

end R551
