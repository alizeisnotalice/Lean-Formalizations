module
public import R532.ActualAnnularGraphSchur
public import R532.ActualFiniteGram

@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal ComplexConjugate
noncomputable section

/-- Actual adjoint square-norm estimate for any bounded measurable test.
The Gram kernel is the true Bochner integral of the Fourier kernel. -/
theorem annular_finite_gram_schur {X Z:Type*}[MeasurableSpace X][MeasurableSpace Z]
    (μ:Measure X)(ν:Measure Z)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (k:X→Z→ℂ)(h:X→ℂ)(hk:Measurable (uncurry k))(hh:Measurable h)
    (B D:ℝ)(hB:0≤B)(hD:0≤D)(hkB:∀x z,‖k x z‖≤B)(hhD:∀x,‖h x‖≤D)
    (M:ℝ)(hM:0≤M)
    (hSchur:∫⁻p,ENNReal.ofReal ‖actualFiniteGramKernel ν k p.1 p.2‖*
       ENNReal.ofReal ‖h p.1‖*ENNReal.ofReal ‖h p.2‖∂(μ.prod μ)≤
      ENNReal.ofReal M*∫⁻x,(ENNReal.ofReal ‖h x‖)^2∂μ):
    ∫z,‖actualFiniteAdjoint μ k h z‖^2∂ν≤M*(∫x,‖h x‖^2∂μ):=by
  let F:X×X→ℂ:=fun p=>conj (h p.1)*actualFiniteGramKernel ν k p.1 p.2*h p.2
  have hGram:Measurable (fun p:X×X=>actualFiniteGramKernel ν k p.1 p.2):=by
    unfold actualFiniteGramKernel
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    exact (hk.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (Complex.continuous_conj.measurable.comp (hk.comp (measurable_fst.snd.prodMk measurable_snd)))
  have hFM:Measurable F:=
    ((Complex.continuous_conj.measurable.comp (hh.comp measurable_fst)).mul hGram).mul (hh.comp measurable_snd)
  have hGramB (x y:X):‖actualFiniteGramKernel ν k x y‖≤(B*B)*ν.real univ:=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun z=>by
      rw[norm_mul,Complex.norm_conj]
      exact mul_le_mul (hkB x z) (hkB y z) (norm_nonneg _) hB)
  have hFB:∀p,‖F p‖≤D*(B*B*ν.real univ)*D:=by
    intro p
    unfold F
    rw[norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul (mul_le_mul (hhD _) (hGramB _ _) (norm_nonneg _) hD) (hhD _) (norm_nonneg _) (by positivity)
  have hFI:=actualFinite_integrable (μ.prod μ) F hFM hFB
  have hFR:Integrable (fun p=> (F p).re) (μ.prod μ):=hFI.re
  have hGramEq:=actualFiniteGram_identity μ ν k h hk hh hB hD hkB hhD
  have he:∫z,‖actualFiniteAdjoint μ k h z‖^2∂ν=∫p,(F p).re∂(μ.prod μ):=by
    rw[integral_prod _ hFR]
    exact hGramEq
  have hL:∫p,(F p).re∂(μ.prod μ)≤∫p,‖F p‖∂(μ.prod μ):=
    integral_mono_ae hFR hFI.norm (ae_of_all _ fun p=>Complex.re_le_norm _)
  have hNormEq:(fun p=>ENNReal.ofReal ‖F p‖)=fun p=>ENNReal.ofReal ‖actualFiniteGramKernel ν k p.1 p.2‖*
       ENNReal.ofReal ‖h p.1‖*ENNReal.ofReal ‖h p.2‖:=by
    funext p
    unfold F
    rw[norm_mul,norm_mul,Complex.norm_conj,ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _)]
    ring
  have hhSq:Integrable (fun x=>‖h x‖^2) μ:=Integrable.of_bound
    (hh.norm.pow_const _).aestronglyMeasurable (D^2) (ae_of_all _ fun x=>by
      rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hhD x) _)
  have hPowEq:(fun x=>(ENNReal.ofReal ‖h x‖)^2)=fun x=>ENNReal.ofReal (‖h x‖^2):=by
    funext x;rw[ENNReal.ofReal_pow (norm_nonneg _)]
  rw[←hNormEq,hPowEq,←ofReal_integral_eq_lintegral_ofReal hFI.norm (ae_of_all _ fun _=>norm_nonneg _),
    ←ofReal_integral_eq_lintegral_ofReal hhSq (ae_of_all _ fun _=>sq_nonneg _),←ENNReal.ofReal_mul hM] at hSchur
  have hN:=integral_nonneg (μ:=μ) (fun x=>sq_nonneg ‖h x‖)
  exact he.trans_le (hL.trans ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM hN)).mp hSchur))

end
end R532
