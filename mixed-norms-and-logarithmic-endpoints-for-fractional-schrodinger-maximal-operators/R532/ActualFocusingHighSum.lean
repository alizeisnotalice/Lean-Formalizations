module
public import R532.ActualFocusingRankStrong
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualFocusingOrder (α p q:ℝ):ℝ:=α/2+(1-α)/p-1/q

def actualFocusingFiniteSum (I:Finset ℕ)(α s:ℝ)(T:ℝ→ℝ)(g:ℕ→SchwartzMap ℝ ℂ)(x:ℝ):ℂ:=
  ∑j:I,(((2:ℝ)^j.val)^(-s):ℝ) • actualPhysicalAnnularOperator α ((2:ℝ)^j.val) T actualFocusingCutoff (g j.val) x

theorem actualFocusingHighPartial_eq {α s:ℝ}(hα:0<α)(hs:0<s)
    (T:ℝ→ℝ)(n:ℕ)(x:ℝ)(g:SchwartzMap ℝ ℂ):
    actualFocusingFiniteSum (Finset.range n) α s T (fun j=>actualCrossingWeightedPacket s j g) x=
      actualCrossingHighPartial α s n (T x) x g:=by
  let F:=fun ξ=>actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 (T x) x ξ*actualEndpointFourier g ξ
  have hF:=actualCrossingRay_integrable hα hs (T x) x g
  have hInt(j:ℕ):Integrable (fun ξ=>actualCrossingDyadicCutoff (ξ/(2:ℝ)^j)*F ξ):=by
    apply (hF.norm.const_mul 2).mono'
    have hC:=actualCrossingDyadicCutoff_smooth.continuous.comp (continuous_id.div_const ((2:ℝ)^j))
    · exact hC.aestronglyMeasurable.mul hF.aestronglyMeasurable
    · exact ae_of_all _ fun ξ=>by
        change ‖actualCrossingDyadicCutoff (ξ/(2:ℝ)^j)*F ξ‖≤2*‖F ξ‖
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (by linarith [actualCrossingLowCutoff_norm (ξ/(2:ℝ)^j),actualCrossingLowCutoff_norm (2*(ξ/(2:ℝ)^j))])
  have hOne(j:ℕ):
      ((2:ℝ)^j)^(-s) • actualPhysicalAnnularOperator α ((2:ℝ)^j) T actualFocusingCutoff
        (actualCrossingWeightedPacket s j g) x=
      (∫ξ,actualCrossingDyadicCutoff (ξ/(2:ℝ)^j)*F ξ)/(2*(Real.pi:ℂ)):=by
    let N:ℝ:=2^j
    have hN:0<N:=by dsimp[N];positivity
    rw [Complex.real_smul,actualPhysicalAnnularOperator,←mul_div_assoc,←integral_const_mul]
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro ξ
    dsimp only
    rw [actualCrossingWeightedPacket_fourier]
    change ((N^(-s):ℝ):ℂ)*_ = _
    have hNpow:((N^(-s):ℝ):ℂ)*((N^s:ℝ):ℂ)=1:=by
      rw [←Complex.ofReal_mul,←Real.rpow_add hN,neg_add_cancel,Real.rpow_zero,Complex.ofReal_one]
    unfold F actualFractionalPhysicalRayIntegrand actualPhaseExp actualLogWeight
    simp only [Real.rpow_zero,mul_one,div_one,one_mul]
    rw [mul_comm Complex.I]
    calc
      _=(((N^(-s):ℝ):ℂ)*((N^s:ℝ):ℂ))*(actualFocusingCutoff (ξ/N)*actualCrossingDyadicCutoff (ξ/N))*
         ((actualJapanese ξ^(-s):ℝ):ℂ)*Complex.exp (↑(x*ξ+T x*|ξ|^α)*Complex.I)*actualEndpointFourier g ξ:=by ring
      _=_:=by rw [hNpow,one_mul,actualFocusingCutoff_product];ring
  unfold actualFocusingFiniteSum
  simp_rw [hOne]
  change (∑j∈(Finset.range n).attach,(∫ξ,actualCrossingDyadicCutoff (ξ/(2:ℝ)^j.val)*F ξ)/(2*(Real.pi:ℂ)))=_
  rw [Finset.sum_attach (Finset.range n) (fun j=>(∫ξ,actualCrossingDyadicCutoff (ξ/(2:ℝ)^j)*F ξ)/(2*(Real.pi:ℂ)))]
  rw [←Finset.sum_div,←integral_finsetSum _ (fun j _=>hInt j)]
  unfold actualCrossingHighPartial
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    dsimp only
    rw [←Finset.sum_mul,actualCrossingDyadic_sum]
    unfold F
    ring


end
end R532
