module
public import R532.ActualDiagonalAdjointStrong
public import R532.ActualDiagonalSoftKernelEnvelope
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology ContDiff InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def diagonalGoodTimeTest (E:Set ℝ)(K m k d:ℕ)(i b:ℤ)(T:ℝ→ℝ)(v:ℝ→ℂ):ℝ→ℂ:=
  (E∩diagonalGoodTimeSet (volume.restrict E) K m k d i b T).indicator v

theorem diagonalGoodTimeTest_norm (E:Set ℝ)(K m k d:ℕ)(i b:ℤ)(T:ℝ→ℝ)(v:ℝ→ℂ)(x:ℝ):
    ‖diagonalGoodTimeTest E K m k d i b T v x‖=diagonalGoodTimeAmplitude E K m k d i b T v x:=by
  unfold diagonalGoodTimeTest diagonalGoodTimeAmplitude
  by_cases H:x∈E∩diagonalGoodTimeSet (volume.restrict E) K m k d i b T <;> simp[H]

theorem diagonalGoodTimeTest_supported (E:Set ℝ)(hE:MeasurableSet E)(K m k d:ℕ)(i b:ℤ)
    (T:ℝ→ℝ)(hT:Measurable T)(v:ℝ→ℂ)(hv:Measurable v)(hV:∀x,‖v x‖≤1):
    ActualSupportedTest (diagonalDyadicCell K m i) (diagonalGoodTimeTest E K m k d i b T v):=by
  refine ⟨hv.indicator (hE.inter (diagonalGoodTimeSet_measurable _ K m k d i b T hT)),?_,?_⟩
  · intro x
    unfold diagonalGoodTimeTest
    by_cases H:x∈E∩diagonalGoodTimeSet (volume.restrict E) K m k d i b T <;> simp[H,hV x]
  · intro x hx
    unfold diagonalGoodTimeTest
    apply indicator_of_notMem
    intro H
    exact hx H.2.1.1

theorem diagonalPhysical_good_energy {α:ℝ}(hα:0<α)(hα1:α<1)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃C≥0,∀N:ℝ,∀hN:0<N,∀(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
      (T:ℝ→ℝ)(hT:Measurable T)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
      (K m k d:ℕ)(i b:ℤ),b∈diagonalDyadicIndices 1 d→
      1≤N^(1-α)*((2:ℝ)^m)⁻¹→1≤N*((2:ℝ)^m)⁻¹*((2:ℝ)^d)⁻¹→
      ∀(v:ℝ→ℂ)(hv:Measurable v)(hV:∀x,‖v x‖≤1),
      let Q:=diagonalDyadicCell K m i
      let q:=diagonalConditional (volume.restrict E) Q (diagonalTimeCell T d b)
      let l:=((2:ℝ)^m)⁻¹
      let a:=((2:ℝ)^(m+k))⁻¹
      let δ:=l*((2:ℝ)^d)⁻¹
      let h:=diagonalGoodTimeTest E K m k d i b T v
      let hh:=diagonalGoodTimeTest_supported E hE K m k d i b T hT v hv hV
      let A:=(diagonalPhysicalData hN α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB).physicalOperator
      ENNReal.ofReal ‖A.adjoint ((actualSupportedTest_memLp hh (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).toLp h)‖^2 ≤
        ENNReal.ofReal (Real.sqrt N*C)*
        (ENNReal.ofReal (6*Real.sqrt a)*(∫⁻x in Q,ENNReal.ofReal (‖h x‖)^2)+
         ENNReal.ofReal (32*q^2*l*Real.sqrt δ*(∫z,diagonalSoftTimeWeightBase z))) :=by
  obtain ⟨C,hC,hKer⟩:=diagonalSoft_fractional_TTstar hα hα1 χ hχ hs
  refine ⟨C,hC,?_⟩
  intro N hN E hE hEV T hT B hB hχB K m k d i b hb hAl hNδ v hv hV
  dsimp only
  let Q:=diagonalDyadicCell K m i
  let l:=((2:ℝ)^m)⁻¹
  let δ:=l*((2:ℝ)^d)⁻¹
  let h:=diagonalGoodTimeTest E K m k d i b T v
  let μ:=volume.restrict Q
  let D:=diagonalPhysicalData hN α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB
  let hh:=diagonalGoodTimeTest_supported E hE K m k d i b T hT v hv hV
  let u:=D.physicalOperator.adjoint ((actualSupportedTest_memLp hh (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).toLp h)
  let G:=actualFiniteGramKernel (volume.restrict D.F) D.k
  have hQ:=diagonalDyadicCell_measurable K m i
  have hQV:=diagonalDyadicCell_finite K m i
  haveI:IsFiniteMeasure μ:=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hQV⟩
  have hl:0<l:=by dsimp[l];positivity
  have hδ:0<δ:=by dsimp[δ];positivity
  have hScale:0≤Real.sqrt N*C:=mul_nonneg (Real.sqrt_nonneg _) hC
  have hBound(x y:ℝ)(hxy:x≠y):
      ‖actualTTstarPair G h x y‖≤(Real.sqrt N*C)*diagonalSoftTimeWeight δ x y*‖h x‖*‖h y‖:=by
    by_cases hx:h x=0
    · simp[actualTTstarPair,hx]
    by_cases hy:h y=0
    · simp[actualTTstarPair,hy]
    have hx':x∈E∩diagonalGoodTimeSet (volume.restrict E) K m k d i b T:=by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    have hy':y∈E∩diagonalGoodTimeSet (volume.restrict E) K m k d i b T:=by
      by_contra hn
      exact hy (indicator_of_notMem hn _)
    have ht:=diagonalTimeCell_distance T d b hy'.2.2 hx'.2.2
    have ht':|T y-T x|≤δ/l:=by
      unfold δ
      rw[mul_div_cancel_left₀ _ hl.ne']
      exact ht
    have HK:=hKer N hN l hl δ hδ hAl (by dsimp[δ,l];rw[←mul_assoc];exact hNδ) T x y hxy ht'
    have hG:‖G x y‖≤Real.sqrt N*(C*diagonalSoftTimeWeight δ x y):=by
      unfold G
      rw[diagonalPhysicalGram hN α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB x y,
        if_pos ⟨hx'.1,hy'.1⟩, norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left HK (Real.sqrt_nonneg _)
    unfold actualTTstarPair
    refine (Complex.abs_re_le_norm _).trans ?_
    rw[norm_mul,norm_mul,norm_star]
    calc
      _≤‖h x‖*(Real.sqrt N*(C*diagonalSoftTimeWeight δ x y))*‖h y‖:=by gcongr
      _=_:=by ring
  have hEq:‖u‖^2=∫x in Q,∫y in Q,actualTTstarPair G h x y:=by
    have H:=D.physicalOperator_adjoint_quadratic Q hQ hQV h hh
    rw[inner_self_eq_norm_sq_to_K] at H
    change ((‖u‖:ℂ)^2).re = _ at H
    have HE:((‖u‖:ℂ)^2).re=‖u‖^2:=by
      change (((‖u‖:ℝ):ℂ)^2).re = _
      rw[←Complex.ofReal_pow,Complex.ofReal_re]
    rw[HE] at H
    exact H
  have hGm:Measurable (fun z:ℝ×ℝ=>ENNReal.ofReal (diagonalSoftTimeWeight δ z.1 z.2)*ENNReal.ofReal (‖h z.1‖)*ENNReal.ofReal (‖h z.2‖)):=
    (((diagonalSoftTimeWeight_measurable δ).ennreal_ofReal).mul (hh.1.norm.ennreal_ofReal.comp measurable_fst)).mul
      (hh.1.norm.ennreal_ofReal.comp measurable_snd)
  have hIntegral:ENNReal.ofReal ‖u‖^2≤ENNReal.ofReal (Real.sqrt N*C)*
      (∫⁻z,ENNReal.ofReal (diagonalSoftTimeWeight δ z.1 z.2)*ENNReal.ofReal (‖h z.1‖)*ENNReal.ofReal (‖h z.2‖)∂(μ.prod μ)):=by
    rw[←ENNReal.ofReal_pow (norm_nonneg _),hEq]
    calc
      _≤‖∫x in Q,∫y in Q,actualTTstarPair G h x y‖ₑ:=by
        rw[←ofReal_norm,Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _≤∫⁻x in Q,‖∫y in Q,actualTTstarPair G h x y‖ₑ:=eNorm_integral_le_lintegral_eNorm _
      _≤∫⁻x in Q,∫⁻y in Q,ENNReal.ofReal (Real.sqrt N*C)*
          (ENNReal.ofReal (diagonalSoftTimeWeight δ x y)*ENNReal.ofReal (‖h x‖)*ENNReal.ofReal (‖h y‖)):=by
        apply lintegral_mono
        intro x
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        apply lintegral_mono_ae
        filter_upwards [ae_mono (Measure.restrict_le_self (s:=Q)) (Measure.ae_ne (volume:Measure ℝ) x)] with y hxy
        rw[←ofReal_norm]
        simp_rw[←ENNReal.ofReal_mul (diagonalSoftTimeWeight_nonneg hδ x y),
          ←ENNReal.ofReal_mul (mul_nonneg (diagonalSoftTimeWeight_nonneg hδ x y) (norm_nonneg _)),
          ←ENNReal.ofReal_mul hScale]
        exact ENNReal.ofReal_le_ofReal ((hBound x y (Ne.symm hxy)).trans_eq (by ring))
      _=_:=by
        rw[lintegral_prod _ hGm.aemeasurable]
        simp_rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
  have H:=diagonalGoodSoftTime_quadratic E hE hEV K m k d i b hb T hT v hv hV
  simp_rw[←diagonalGoodTimeTest_norm E K m k d i b T v] at H
  exact hIntegral.trans (by gcongr)
end
end R532
