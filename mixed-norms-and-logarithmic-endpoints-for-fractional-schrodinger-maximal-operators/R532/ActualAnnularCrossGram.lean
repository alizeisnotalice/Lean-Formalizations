module
public import R532.ActualAnnularPhysicalBilinear

@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal ComplexConjugate
noncomputable section

/-- Exact mixed Gram pairing for distinct bounded test kernels and
distinct finite output sets, using actual triple Fubini. -/
theorem annular_cross_gram {X Y Z:Type*}
    [MeasurableSpace X][MeasurableSpace Y][MeasurableSpace Z]
    (μ:Measure X)(ρ:Measure Y)(ν:Measure Z)
    [IsFiniteMeasure μ][IsFiniteMeasure ρ][IsFiniteMeasure ν]
    (k:X→Z→ℂ)(l:Y→Z→ℂ)(g:X→ℂ)(h:Y→ℂ)
    (hk:Measurable (uncurry k))(hl:Measurable (uncurry l))(hg:Measurable g)(hh:Measurable h)
    (B D:ℝ)(hB:0≤B)(hD:0≤D)
    (hkB:∀x z,‖k x z‖≤B)(hlB:∀y z,‖l y z‖≤B)
    (hgD:∀x,‖g x‖≤D)(hhD:∀y,‖h y‖≤D):
    (∫z,conj (actualFiniteAdjoint μ k g z)*actualFiniteAdjoint ρ l h z∂ν)=
      ∫x,∫y,conj (g x)*(∫z,k x z*conj (l y z)∂ν)*h y∂ρ∂μ:=by
  let F:Z→X→Y→ℂ:=fun z x y=>conj (g x)*k x z*conj (l y z)*h y
  have hFM:Measurable (fun p:Z×X×Y=>F p.1 p.2.1 p.2.2):=
    (((Complex.continuous_conj.measurable.comp (hg.comp measurable_snd.fst)).mul
      (hk.comp (measurable_snd.fst.prodMk measurable_fst))).mul
      (Complex.continuous_conj.measurable.comp (hl.comp (measurable_snd.snd.prodMk measurable_fst)))).mul
      (hh.comp measurable_snd.snd)
  have hFB:∀z x y,‖F z x y‖≤D*B*B*D:=by
    intro z x y
    unfold F
    simp only [norm_mul,Complex.norm_conj]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hgD x) (hkB x z) (norm_nonneg _) hD)
      (hlB y z) (norm_nonneg _) (mul_nonneg hD hB)) (hhD y) (norm_nonneg _) (by positivity)
  have hPair(z:Z):conj (actualFiniteAdjoint μ k g z)*actualFiniteAdjoint ρ l h z=
      ∫x,∫y,F z x y∂ρ∂μ:=by
    unfold actualFiniteAdjoint
    rw[←integral_conj,←integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      simp only [map_mul,Complex.conj_conj]
      rw[←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by unfold F;ring
  have hPair₂(x:X)(y:Y):∫z,F z x y∂ν=conj (g x)*(∫z,k x z*conj (l y z)∂ν)*h y:=by
    rw[mul_assoc,←integral_mul_const,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by unfold F;ring
  simp_rw[hPair,actualFiniteTriple_swap ν μ ρ F hFM hFB,hPair₂]

theorem annular_cross_gram_bound {X Y Z:Type*}
    [MeasurableSpace X][MeasurableSpace Y][MeasurableSpace Z]
    (μ:Measure X)(ρ:Measure Y)(ν:Measure Z)
    [IsFiniteMeasure μ][IsFiniteMeasure ρ][IsFiniteMeasure ν]
    (k:X→Z→ℂ)(l:Y→Z→ℂ)(g:X→ℂ)(h:Y→ℂ)
    (hk:Measurable (uncurry k))(hl:Measurable (uncurry l))(hg:Measurable g)(hh:Measurable h)
    (B e:ℝ)(hB:0≤B)(he:0≤e)
    (hkB:∀x z,‖k x z‖≤B)(hlB:∀y z,‖l y z‖≤B)
    (hgD:∀x,‖g x‖≤1)(hhD:∀y,‖h y‖≤1)
    (hCross:∀ᵐ x∂μ,∀ᵐ y∂ρ,‖∫z,k x z*conj (l y z)∂ν‖≤e):
    ‖∫z,conj (actualFiniteAdjoint μ k g z)*actualFiniteAdjoint ρ l h z∂ν‖≤
      e*μ.real univ*ρ.real univ:=by
  rw[annular_cross_gram μ ρ ν k l g h hk hl hg hh B 1 hB (by norm_num) hkB hlB hgD hhD]
  have H:∀ᵐ x∂μ,‖∫y,conj (g x)*(∫z,k x z*conj (l y z)∂ν)*h y∂ρ‖≤e*ρ.real univ:=by
    filter_upwards [hCross] with x hx
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hx] with y hy
    rw[norm_mul,norm_mul,Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hgD x)) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hy (norm_nonneg _)).trans (mul_le_of_le_one_right he (hhD y)))
  exact (norm_integral_le_of_norm_le_const H).trans_eq (by ring)

end
end R532
