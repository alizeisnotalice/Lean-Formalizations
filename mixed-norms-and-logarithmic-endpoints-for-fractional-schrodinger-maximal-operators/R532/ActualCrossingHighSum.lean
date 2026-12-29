module
public import R532.ActualCrossingWeightedPacket

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual angular high-frequency sums. The only truncation is the
smooth genuine dyadic spectral partition, not a time-dependent
frequency or norm model. -/
def actualCrossingHighPartial (α s:ℝ)(n:ℕ)(t x:ℝ)(g:SchwartzMap ℝ ℂ):ℂ:=
  (∫ξ:ℝ,(actualCrossingLowCutoff (2*ξ/(2:ℝ)^n)-actualCrossingLowCutoff (2*ξ))*
    actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ*actualEndpointFourier g ξ)/(2*(Real.pi:ℂ))

def actualCrossingHighMultiplier (α s:ℝ)(t x:ℝ)(g:SchwartzMap ℝ ℂ):ℂ:=
  (∫ξ:ℝ,(1-actualCrossingLowCutoff (2*ξ))*
    actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ*actualEndpointFourier g ξ)/(2*(Real.pi:ℂ))

def actualCrossingLowMultiplier (α s:ℝ)(t x:ℝ)(g:SchwartzMap ℝ ℂ):ℂ:=
  (∫ξ:ℝ,actualCrossingLowCutoff (2*ξ)*
    actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ*actualEndpointFourier g ξ)/(2*(Real.pi:ℂ))

theorem actualCrossingRay_norm (α s t x ξ:ℝ):
    ‖actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ‖=actualJapanese ξ^(-s):=by
  unfold actualFractionalPhysicalRayIntegrand actualLogWeight
  simp only [Real.rpow_zero,mul_one,div_one,one_mul]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by unfold actualJapanese;positivity) _),
    actualPhaseExp_norm,mul_one]

theorem actualCrossingRay_integrable {α s:ℝ}(hα:0<α)(hs:0<s)(t x:ℝ)(g:SchwartzMap ℝ ℂ):
    Integrable (fun ξ=>actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ*actualEndpointFourier g ξ):=by
  have hC:Continuous (fun ξ=>actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ*actualEndpointFourier g ξ):=
    (actualFractionalPhysicalRay_continuous hα 1 s 0 0 0 t x).mul (actualEndpointFourier_continuous g)
  refine (actualEndpointFourier_integrable g).norm.mono' hC.aestronglyMeasurable ?_
  exact ae_of_all _ fun ξ=>by
    rw [norm_mul,actualCrossingRay_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (actualJapanese_ge_one _) (neg_nonpos.mpr hs.le))

theorem actualCrossingHighLow_eq {α s:ℝ}(hα:0<α)(hs:0<s)(t x:ℝ)(g:SchwartzMap ℝ ℂ):
    actualEndpointMultiplier α s 0 0 0 t x g=actualCrossingHighMultiplier α s t x g+actualCrossingLowMultiplier α s t x g:=by
  let F:=fun ξ=>actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ*actualEndpointFourier g ξ
  have hF:=actualCrossingRay_integrable hα hs t x g
  let A:=fun ξ=>actualCrossingLowCutoff (2*ξ)
  have hA:Continuous A:=actualCrossingLowCutoff_smooth.continuous.comp (continuous_const.mul continuous_id)
  have hI:Integrable (fun ξ=>A ξ*F ξ):=by
    apply hF.norm.mono' (hA.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    exact ae_of_all _ fun ξ=>by
      change ‖A ξ*F ξ‖≤‖F ξ‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg (F ξ)) (actualCrossingLowCutoff_norm _)
  have hJ:Integrable (fun ξ=>(1-A ξ)*F ξ):=by
    have H:=hF.sub hI
    exact H.congr (ae_of_all _ fun ξ=>by
      change F ξ-A ξ*F ξ=(1-A ξ)*F ξ
      ring)
  unfold actualEndpointMultiplier actualCrossingHighMultiplier actualCrossingLowMultiplier
  change (∫ξ,F ξ)/(2*(Real.pi:ℂ))=
      (∫ξ,(1-A ξ)*_ *_)/(2*(Real.pi:ℂ))+(∫ξ,A ξ*_*_)/(2*(Real.pi:ℂ))
  rw [←add_div]
  congr 1
  rw [show (fun ξ=>(1-A ξ)*actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ*actualEndpointFourier g ξ)=(fun ξ=>(1-A ξ)*F ξ) from funext fun ξ=>by unfold F;ring,
    show (fun ξ=>A ξ*actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ*actualEndpointFourier g ξ)=(fun ξ=>A ξ*F ξ) from funext fun ξ=>by unfold F;ring,
    ←integral_add hJ hI]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by dsimp only;ring

theorem actualCrossingHighPartial_eq {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3)
    (T:ℝ→ℝ)(n:ℕ)(x:ℝ)(g:SchwartzMap ℝ ℂ):
    actualCrossingFiniteSum (Finset.range n) α p T actualCrossingOuterCutoff
      (fun j=>actualCrossingWeightedPacket (actualCrossingOrder α p) j g) x=
      actualCrossingHighPartial α (actualCrossingOrder α p) n (T x) x g:=by
  let s:=actualCrossingOrder α p
  have hs:0<s:=by
    change 0<(3/2-α)/p+(α-1)/2
    have hp0:0<p:=by linarith
    have H:(3/2-α)/3<(3/2-α)/p:=
      div_lt_div_of_pos_left (by linarith) hp0 hp3
    have H':0≤(3/2-α)/3+(α-1)/2:=by linarith
    linarith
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
      ((2:ℝ)^(-(j:ℝ)*s)) • actualPhysicalAnnularOperator α ((2:ℝ)^j) T actualCrossingOuterCutoff
        (actualCrossingWeightedPacket s j g) x=
      (∫ξ,actualCrossingDyadicCutoff (ξ/(2:ℝ)^j)*F ξ)/(2*(Real.pi:ℂ)):=by
    let N:ℝ:=2^j
    have hN:0<N:=by dsimp[N];positivity
    rw [actualCrossing_dyadic_scaling,Complex.real_smul,actualPhysicalAnnularOperator,←mul_div_assoc,←integral_const_mul]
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
      _=(((N^(-s):ℝ):ℂ)*((N^s:ℝ):ℂ))*(actualCrossingOuterCutoff (ξ/N)*actualCrossingDyadicCutoff (ξ/N))*
         ((actualJapanese ξ^(-s):ℝ):ℂ)*Complex.exp (↑(x*ξ+T x*|ξ|^α)*Complex.I)*actualEndpointFourier g ξ:=by ring
      _=_:=by rw [hNpow,one_mul,actualCrossingCutoff_product];ring
  unfold actualCrossingFiniteSum
  simp_rw [← show s=actualCrossingOrder α p from rfl,hOne]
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

theorem actualCrossingHighPartial_tendsto {α s:ℝ}(hα:0<α)(hs:0<s)(t x:ℝ)(g:SchwartzMap ℝ ℂ):
    Tendsto (fun n:ℕ=>actualCrossingHighPartial α s n t x g) atTop
      (𝓝 (actualCrossingHighMultiplier α s t x g)):=by
  let F:=fun ξ=>actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ*actualEndpointFourier g ξ
  have hF:=actualCrossingRay_integrable hα hs t x g
  have hL:Tendsto (fun n:ℕ=>∫ξ,(actualCrossingLowCutoff (2*ξ/(2:ℝ)^n)-actualCrossingLowCutoff (2*ξ))*F ξ)
    atTop (𝓝 (∫ξ,(1-actualCrossingLowCutoff (2*ξ))*F ξ)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ=>2*‖F ξ‖)
    · exact Filter.Eventually.of_forall fun n=>((actualCrossingLowCutoff_smooth.continuous.comp
        ((continuous_const.mul continuous_id).div_const _)).sub
        (actualCrossingLowCutoff_smooth.continuous.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul hF.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun n=>ae_of_all volume fun ξ=>by
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (by linarith [actualCrossingLowCutoff_norm (2*ξ/(2:ℝ)^n),actualCrossingLowCutoff_norm (2*ξ)])
    · exact hF.norm.const_mul _
    · apply ae_of_all
      intro ξ
      have hP:Tendsto (fun n:ℕ=>(2:ℝ)^n) atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      have hZ:Tendsto (fun n:ℕ=>2*ξ/(2:ℝ)^n) atTop (𝓝 0):=by exact (tendsto_const_nhds.div_atTop hP)
      have h1:actualCrossingLowCutoff 0=1:=actualCrossingLowCutoff_one (by norm_num)
      simpa [h1] using ((actualCrossingLowCutoff_smooth.continuous.continuousAt.tendsto.comp hZ).sub_const (actualCrossingLowCutoff (2*ξ))).mul_const (F ξ)
  convert hL.div_const (2*(Real.pi:ℂ)) using 1
  · funext n;unfold actualCrossingHighPartial F;congr 1;apply integral_congr_ae;exact ae_of_all _ fun ξ=>by ring
  · unfold actualCrossingHighMultiplier F
    apply congrArg nhds
    apply congrArg (fun z:ℂ=>z/(2*(Real.pi:ℂ)))
    apply integral_congr_ae
    exact ae_of_all _ fun ξ=>by ring

end
end R532
