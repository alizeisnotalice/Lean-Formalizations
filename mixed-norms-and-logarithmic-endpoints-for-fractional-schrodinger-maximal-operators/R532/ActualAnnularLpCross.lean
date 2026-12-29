module
public import R532.ActualAnnularIntervalGram
public import R532.ActualAnnularGreedyComplete

@[expose] public section
namespace R532
open MeasureTheory Set Function
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
noncomputable section

abbrev AnnularL2 (ν:Measure ℝ):=Lp ℂ 2 ν

theorem annularLp_inner (ν:Measure ℝ)(f g:ℝ→ℂ)(hf:MemLp f 2 ν)(hg:MemLp g 2 ν):
    inner ℝ (hf.toLp f) (hg.toLp g)=Complex.re (∫ξ,conj (f ξ)*g ξ∂ν):=by
  rw[L2.inner_def]
  have hI:Integrable (fun ξ=>conj (f ξ)*g ξ) ν:=by
    have H:=L2.integrable_inner (𝕜:=ℂ) (hf.toLp f) (hg.toLp g)
    apply H.congr
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with ξ hF hG
    rw[hF,hG]
    exact RCLike.inner_apply' _ _
  change _=RCLike.re (∫ξ,conj (f ξ)*g ξ∂ν)
  rw[←integral_re hI]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with ξ hF hG
  rw[hF,hG]
  simp[Complex.inner,mul_comm]

theorem annularLp_norm_square (ν:Measure ℝ)(f:ℝ→ℂ)(hf:MemLp f 2 ν):
    ‖hf.toLp f‖^2=∫ξ,‖f ξ‖^2∂ν:=by
  calc
    _=inner ℝ (hf.toLp f) (hf.toLp f):=(real_inner_self_eq_norm_sq _).symm
    _=Complex.re (∫ξ,conj (f ξ)*f ξ∂ν):=annularLp_inner ν f f hf hf
    _=_:=?_
  have hI:Integrable (fun ξ=>conj (f ξ)*f ξ) ν:=by
    have H:Integrable (fun ξ=>(‖f ξ‖^2:ℝ)) ν:=hf.norm.integrable_sq
    apply H.ofReal.congr
    exact ae_of_all _ fun ξ=>by
      change ((‖f ξ‖^2:ℝ):ℂ)=conj (f ξ)*f ξ
      rw[←Complex.normSq_eq_norm_sq,←Complex.mul_conj,mul_comm]
  change RCLike.re (∫ξ,conj (f ξ)*f ξ∂ν)=_
  rw[←integral_re hI]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    change (conj (f ξ)*f ξ).re=‖f ξ‖^2
    rw[mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem annularAdjoint_memLp (μ ν:Measure ℝ)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (k:ℝ→ℝ→ℂ)(h:ℝ→ℂ)(hk:Measurable (uncurry k))(hh:Measurable h)
    (B:ℝ)(hB:0≤B)(hK:∀u ξ,‖k u ξ‖≤B)(hH:∀u,‖h u‖≤1):
    MemLp (actualFiniteAdjoint μ k h) 2 ν:=by
  apply (memLp_const (B*μ.real univ : ℝ)).mono'
    (actualFiniteAdjoint_measurable μ k h hk hh).aestronglyMeasurable
  exact ae_of_all _ fun ξ=>norm_integral_le_of_norm_le_const (ae_of_all _ fun u=>by
    rw[norm_mul,Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_right (hK u ξ) (norm_nonneg _)).trans
      (mul_le_of_le_one_right hB (hH u)))

theorem annularAdjointLp_norm (μ ν:Measure ℝ)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (k:ℝ→ℝ→ℂ)(h:ℝ→ℂ)(hk:Measurable (uncurry k))(hh:Measurable h)
    (B:ℝ)(hB:0≤B)(hK:∀u ξ,‖k u ξ‖≤B)(hH:∀u,‖h u‖≤1):
    ‖(annularAdjoint_memLp μ ν k h hk hh B hB hK hH).toLp (actualFiniteAdjoint μ k h)‖≤
      B*μ.real univ*Real.sqrt (ν.real univ):=by
  rw[←Real.sqrt_sq (norm_nonneg _),annularLp_norm_square]
  have hF:∀ξ,‖actualFiniteAdjoint μ k h ξ‖≤B*μ.real univ:=fun ξ=>
    norm_integral_le_of_norm_le_const (ae_of_all _ fun u=>by
      rw[norm_mul,Complex.norm_conj]
      exact (mul_le_mul_of_nonneg_right (hK u ξ) (norm_nonneg _)).trans
        (mul_le_of_le_one_right hB (hH u)))
  have hI:Integrable (fun ξ=>‖actualFiniteAdjoint μ k h ξ‖^2) ν:=
    (annularAdjoint_memLp μ ν k h hk hh B hB hK hH).norm.integrable_sq
  have H:(∫ξ,‖actualFiniteAdjoint μ k h ξ‖^2∂ν)≤
      (B*μ.real univ)^2*ν.real univ:=by
    have H:=integral_mono_ae hI (integrable_const ((B*μ.real univ)^2))
      (ae_of_all _ fun ξ=>pow_le_pow_left₀ (norm_nonneg _) (hF ξ) 2)
    simpa only [integral_const,smul_eq_mul,mul_comm] using H
  exact (Real.sqrt_le_sqrt H).trans_eq (by rw[Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg hB (measureReal_nonneg))])

theorem annularAdjointLp_pair (μ ν:Measure ℝ)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (k:ℝ→ℝ→ℂ)(h g:ℝ→ℂ)(hk:Measurable (uncurry k))(hh:Measurable h)(hg:Measurable g)
    (hg2:MemLp g 2 ν)(B:ℝ)(hB:0≤B)(hK:∀u ξ,‖k u ξ‖≤B)(hH:∀u,‖h u‖≤1):
    inner ℝ ((annularAdjoint_memLp μ ν k h hk hh B hB hK hH).toLp (actualFiniteAdjoint μ k h))
      (hg2.toLp g)=Complex.re (∫u,conj (h u)*annularFiniteForward ν k g u∂μ):=by
  rw[annularLp_inner]
  congr 1
  exact (annularForward_pair μ ν k g h hk hg (hg2.integrable (by norm_num)) hh B 1 hB (by norm_num) hK hH).symm

end
end R532
