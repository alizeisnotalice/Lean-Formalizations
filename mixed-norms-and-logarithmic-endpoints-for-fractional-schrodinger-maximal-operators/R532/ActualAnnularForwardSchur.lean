module
public import R532.ActualAnnularAdjointNorm

@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal ComplexConjugate
noncomputable section

/-- Actual Fubini identity between a frequency-space input and an output
test. The input needs only L¹; no boundedness/truncation of its values. -/
theorem annularForward_pair {X Z:Type*}[MeasurableSpace X][MeasurableSpace Z]
    (μ:Measure X)(ν:Measure Z)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (k:X→Z→ℂ)(g:Z→ℂ)(h:X→ℂ)
    (hk:Measurable (uncurry k))(hg:Measurable g)(hInt:Integrable g ν)(hh:Measurable h)
    (B D:ℝ)(hB:0≤B)(hD:0≤D)(hK:∀x z,‖k x z‖≤B)(hH:∀x,‖h x‖≤D):
    (∫x,conj (h x)*annularFiniteForward ν k g x∂μ)=
      ∫z,conj (actualFiniteAdjoint μ k h z)*g z∂ν:=by
  let F:X×Z→ℂ:=fun p=>conj (h p.1)*k p.1 p.2*g p.2
  have hFM:Measurable F:=((Complex.continuous_conj.measurable.comp (hh.comp measurable_fst)).mul hk).mul (hg.comp measurable_snd)
  have hDom:Integrable (fun p:X×Z=>D*B*‖g p.2‖) (μ.prod ν):=
    (show Integrable (fun p:X×Z=>‖g p.2‖) (μ.prod ν) from hInt.norm.comp_snd μ).const_mul (D*B)
  have hFI:Integrable F (μ.prod ν):=hDom.mono' hFM.aestronglyMeasurable (ae_of_all _ fun p=>by
    unfold F
    rw[norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hH _) (hK _ _) (norm_nonneg _) hD) (norm_nonneg _))
  have hSwap:=integral_integral_swap (f:=fun x z=>F (x,z)) hFI
  calc
    _=∫x,∫z,F (x,z)∂ν∂μ:=by
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by
        change conj (h x)*(∫z,k x z*g z∂ν)=∫z,F (x,z)∂ν
        rw[←integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun z=>by unfold F;ring
    _=∫z,∫x,F (x,z)∂μ∂ν:=hSwap
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun z=>by
        change (∫x,F (x,z)∂μ)=conj (∫x,conj (k x z)*h x∂μ)*g z
        rw[←integral_conj,←integral_mul_const]
        apply integral_congr_ae
        exact ae_of_all _ fun x=>by unfold F;simp only [map_mul,Complex.conj_conj];ring

/-- The adjoint Schur bound implies the actual L² forward norm, using the
single admissible bounded test h=Vg. -/
theorem annularForward_L2 {X Z:Type*}[MeasurableSpace X][MeasurableSpace Z]
    (μ:Measure X)(ν:Measure Z)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (k:X→Z→ℂ)(g:Z→ℂ)(hk:Measurable (uncurry k))(hg:Measurable g)
    (hg2:MemLp g 2 ν)(B M:ℝ)(hB:0≤B)(hM:0≤M)(hK:∀x z,‖k x z‖≤B)
    (hAdj:∀h:X→ℂ,Measurable h→∀D≥0,(∀x,‖h x‖≤D)→
      (∫z,‖actualFiniteAdjoint μ k h z‖^2∂ν)≤M*(∫x,‖h x‖^2∂μ)):
    ∫x,‖annularFiniteForward ν k g x‖^2∂μ≤M*(∫z,‖g z‖^2∂ν):=by
  let h:=annularFiniteForward ν k g
  have hh:Measurable h:=annularForward_measurable ν k g hk hg
  have hInt:Integrable g ν:=hg2.integrable (by norm_num)
  let D:=B*(∫z,‖g z‖∂ν)
  have hD:0≤D:=mul_nonneg hB (integral_nonneg fun _=>norm_nonneg _)
  have hH:∀x,‖h x‖≤D:=fun x=>annularForward_bound ν k g B hB hK
    (fun x=>hk.comp (measurable_const.prodMk measurable_id)) hInt x
  let hA:=actualFiniteAdjoint μ k h
  have hAM:Measurable hA:=actualFiniteAdjoint_measurable μ k h hk hh
  have hAB:∀z,‖hA z‖≤(B*D)*μ.real univ:=fun z=>
    norm_integral_le_of_norm_le_const (ae_of_all _ fun x=>by
      rw[norm_mul,Complex.norm_conj]
      exact mul_le_mul (hK x z) (hH x) (norm_nonneg _) hB)
  have hA2:MemLp hA 2 ν:=(memLp_const ((B*D)*μ.real univ : ℝ)).mono'
    hAM.aestronglyMeasurable (ae_of_all _ fun z=>
      hAB z)
  have HE:=hAdj h hh D hD hH
  have HP:=annularForward_pair μ ν k g h hk hg hInt hh B D hB hD hK hH
  have hPair:((∫x,‖h x‖^2∂μ:ℝ):ℂ)=∫z,conj (hA z)*g z∂ν:=by
    rw[←HP]
    calc
      _=∫x,((‖h x‖^2:ℝ):ℂ)∂μ:=(integral_ofReal (𝕜:=ℂ) (μ:=μ) (f:=fun x=>‖h x‖^2)).symm
      _=_:=by
        apply integral_congr_ae
        exact ae_of_all _ fun x=>by
          change ((‖h x‖^2:ℝ):ℂ)=conj (h x)*h x
          rw[←Complex.normSq_eq_norm_sq,←Complex.mul_conj,mul_comm]
  let U:ℝ:=∫x,‖h x‖^2∂μ
  let V:ℝ:=∫z,‖g z‖^2∂ν
  let A:ℝ:=∫z,‖hA z‖^2∂ν
  have hU:0≤U:=integral_nonneg fun _=>sq_nonneg _
  have hV:0≤V:=integral_nonneg fun _=>sq_nonneg _
  have hA0:0≤A:=integral_nonneg fun _=>sq_nonneg _
  have Hholder:=integral_mul_norm_le_Lp_mul_Lq (p:=2) (q:=2) (by norm_num [Real.holderConjugate_iff])
    (show MemLp hA (ENNReal.ofReal 2) ν by simpa using hA2)
    (show MemLp g (ENNReal.ofReal 2) ν by simpa using hg2)
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at Hholder
  have Hbound:U≤Real.sqrt A*Real.sqrt V:=by
    calc
      _=‖∫z,conj (hA z)*g z∂ν‖:=by
        rw[←hPair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hU]
      _≤∫z,‖conj (hA z)*g z‖∂ν:=norm_integral_le_integral_norm _
      _≤_:=by simp only [norm_mul,Complex.norm_conj];exact Hholder
  have Hsquare:U^2≤A*V:=by
    have H:=pow_le_pow_left₀ hU Hbound 2
    rw[mul_pow,Real.sq_sqrt hA0,Real.sq_sqrt hV] at H
    exact H
  have hAV:A≤M*U:=HE
  change U≤M*V
  by_cases h0:U=0
  · rw[h0];positivity
  · have hpos:0<U:=lt_of_le_of_ne hU (Ne.symm h0)
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [Hsquare,mul_le_mul_of_nonneg_right hAV hV]

end
end R532
