module
public import R545.ActualSpatialPairBounds
public import R545.ActualGraphProductVolume
public import R545.ActualFejerFourier

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform ComplexConjugate
noncomputable section
set_option maxHeartbeats 9000000

def actualExtensionTestRow {d:ℕ}(G:EVec d×ℝ→ℂ)(t:ℝ)(x:EVec d):ℂ:=
  Complex.exp (Complex.ofReal (2*Real.pi*t*‖x‖^2)*Complex.I)*(𝓕 (fun ξ=>G (ξ,t)) (-x))

def actualExtensionTest {d:ℕ}(G:EVec d×ℝ→ℂ)(x:EVec d):ℂ:=
  ∫t,actualExtensionTestRow G t x

theorem actual_box_test_integrable {d:ℕ}{R A:ℝ}(hA:0≤A)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0):
    Integrable G (volume.prod volume):=by
  have hV:(volume.prod volume) (graphFrequencyBox d R)≠∞:=by
    rw[graphFrequencyBox,Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne (by simp)
  have hI:Integrable ((graphFrequencyBox d R).indicator (fun _=>A)) (volume.prod volume):=
    (integrableOn_const (C:=A) hV).integrable_indicator (graphFrequencyBox_measurable d R)
  exact hI.mono hG.aestronglyMeasurable (Eventually.of_forall fun p=>by
    by_cases hp:p∈graphFrequencyBox d R
    · rw[indicator_of_mem hp,Real.norm_of_nonneg hA];exact hB p
    · rw[indicator_of_notMem hp,hSupp p hp,norm_zero,norm_zero])

theorem actual_box_test_row_integrable {d:ℕ}{R A:ℝ}(hA:0≤A)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0)(t:ℝ):
    Integrable (fun ξ=>G (ξ,t)):=by
  have hI:Integrable ((closedBall (0:EVec d) R).indicator (fun _=>A)):=
    (integrableOn_const (C:=A) measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  exact hI.mono (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun ξ=>by
      by_cases hξ:ξ∈closedBall (0:EVec d) R
      · rw[indicator_of_mem hξ,Real.norm_of_nonneg hA];exact hB (ξ,t)
      · rw[indicator_of_notMem hξ,hSupp (ξ,t) (fun h=>hξ h.1),norm_zero,norm_zero])

theorem actual_extension_row_measurable {d:ℕ}(G:EVec d×ℝ→ℂ)(hG:Measurable G):
    Measurable (fun p:ℝ×EVec d=>actualExtensionTestRow G p.1 p.2):=by
  unfold actualExtensionTestRow
  apply Measurable.mul (by fun_prop)
  simp only[Real.fourier_eq']
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  change StronglyMeasurable (fun z:(ℝ×EVec d)×EVec d=>
    Complex.exp (Complex.ofReal (-2*Real.pi*⟪z.2,-z.1.2⟫)*Complex.I)*G (z.2,z.1.1))
  apply Measurable.stronglyMeasurable
  exact (by fun_prop : Measurable (fun z:(ℝ×EVec d)×EVec d=>
    Complex.exp (Complex.ofReal (-2*Real.pi*⟪z.2,-z.1.2⟫)*Complex.I))).mul
      (hG.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))

theorem actual_extension_row_bound {d:ℕ}{R A:ℝ}(hA:0≤A)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0)(t:ℝ)(x:EVec d):
    ‖actualExtensionTestRow G t x‖≤(Icc (-R) R).indicator
      (fun _=>A*(volume (closedBall (0:EVec d) R)).toReal) t:=by
  have hI:=actual_box_test_row_integrable hA G hG hB hSupp t
  unfold actualExtensionTestRow
  rw[norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  by_cases ht:t∈Icc (-R) R
  · rw[indicator_of_mem ht,Real.fourier_eq']
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only[norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]
    have hComp:Integrable ((closedBall (0:EVec d) R).indicator (fun _=>A)):=
      (integrableOn_const (C:=A) measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
    refine (integral_mono hI.norm hComp (fun ξ=>?_)).trans_eq ?_
    · by_cases hξ:ξ∈closedBall (0:EVec d) R
      · rw[indicator_of_mem hξ];exact hB _
      · rw[indicator_of_notMem hξ,hSupp (ξ,t) (fun h=>hξ h.1),norm_zero]
    · rw[integral_indicator measurableSet_closedBall,integral_const,smul_eq_mul,Measure.real,
        Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]
  · rw[indicator_of_notMem ht,show (fun ξ=>G (ξ,t))=(0:EVec d→ℂ) from funext (fun ξ=>hSupp (ξ,t) (fun h=>ht h.2))]
    rw [Real.fourier_eq']; simp

theorem actual_extension_row_time_integrable {d:ℕ}{R A:ℝ}(hA:0≤A)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0)(x:EVec d):
    Integrable (fun t=>actualExtensionTestRow G t x):=by
  let B:=A*(volume (closedBall (0:EVec d) R)).toReal
  have hI:Integrable ((Icc (-R) R).indicator (fun _=>B)):=
    (integrableOn_const (C:=B) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  exact hI.mono ((actual_extension_row_measurable G hG).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun t=>by
      have H:=actual_extension_row_bound hA G hG hB hSupp t x
      by_cases ht:t∈Icc (-R) R
      · rw[indicator_of_mem ht,Real.norm_of_nonneg (by dsimp[B];positivity)];simpa[ht,B] using H
      · rw[indicator_of_notMem ht,norm_zero];simpa[ht] using H)

theorem actual_extension_test_measurable {d:ℕ}(G:EVec d×ℝ→ℂ)(hG:Measurable G):
    Measurable (actualExtensionTest G):=by
  unfold actualExtensionTest
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((actual_extension_row_measurable G hG).comp measurable_swap).stronglyMeasurable

theorem actual_chirp_rows_identity {d:ℕ}(h t s:ℝ)(G:EVec d×ℝ→ℂ)(x:EVec d):
    chirpGaussian h 0 x*actualExtensionTestRow G t x*conj (actualExtensionTestRow G s x)=
    chirpGaussian h (t-s) x*𝓕 (fun ξ=>G (ξ,t)) (-x)*conj (𝓕 (fun ξ=>G (ξ,s)) (-x)):=by
  unfold chirpGaussian chirpDamp actualExtensionTestRow
  rw[map_mul,←Complex.exp_conj]
  simp only[map_mul,Complex.conj_ofReal,Complex.conj_I]
  rw[show -((Real.pi:ℂ)*((h:ℂ)-2*(↑(t-s):ℂ)*Complex.I))*(‖x‖:ℂ)^2 =
    -((Real.pi:ℂ)*((h:ℂ)-2*(↑(0:ℝ):ℂ)*Complex.I))*(‖x‖:ℂ)^2+
      Complex.ofReal (2*Real.pi*t*‖x‖^2)*Complex.I+
      Complex.ofReal (2*Real.pi*s*‖x‖^2)*(-Complex.I) by push_cast;ring,
      Complex.exp_add,Complex.exp_add]
  ring

/-- Actual weighted test energy identity with the two true spatial pair
integrals. Gaussian damping makes every rearrangement absolutely integrable. -/
theorem actual_extension_test_TTstar {d:ℕ}{R A h:ℝ}(hA:0≤A)(hh:0<h)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0):
    (∫x,chirpGaussian h 0 x*((‖actualExtensionTest G x‖^2:ℝ):ℂ))=
      ∫p:ℝ×ℝ,actualSpatialPairBilinear h (p.1-p.2) (fun ξ=>G (ξ,p.1)) (fun ξ=>G (ξ,p.2))∂volume.prod volume:=by
  let B:=A*(volume (closedBall (0:EVec d) R)).toReal
  let D:ℝ→ℝ:=(Icc (-R) R).indicator (fun _=>B)
  let P:=fun (x:EVec d)(p:ℝ×ℝ)=>chirpGaussian h 0 x*actualExtensionTestRow G p.1 x*conj (actualExtensionTestRow G p.2 x)
  have hD:Integrable D:=(integrableOn_const (C:=B) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hD0(t:ℝ):0≤D t:=indicator_nonneg (fun _ _=>by dsimp[B];positivity) _
  have hP:Measurable (Function.uncurry P):=by
    unfold P Function.uncurry
    exact ((by unfold chirpGaussian;fun_prop :Measurable (fun z:EVec d×(ℝ×ℝ)=>chirpGaussian h 0 z.1)).mul
      ((actual_extension_row_measurable G hG).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))).mul
        (Complex.continuous_conj.measurable.comp ((actual_extension_row_measurable G hG).comp
          ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
  have hPI:Integrable (Function.uncurry P) (volume.prod (volume.prod volume)):=by
    apply ((chirpGaussian_integrable (d:=d) (t:=0) hh).norm.mul_prod (hD.mul_prod hD)).mono hP.aestronglyMeasurable
    filter_upwards with z
    dsimp[P,Function.uncurry]
    rw[norm_mul,norm_mul,Complex.norm_conj,abs_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (hD0 _) (hD0 _)))]
    rw[mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (actual_extension_row_bound hA G hG hB hSupp z.2.1 z.1)
      (actual_extension_row_bound hA G hG hB hSupp z.2.2 z.1)
      (norm_nonneg _) (hD0 _)) (norm_nonneg _)
  have hX(p:ℝ×ℝ):(∫x,P x p)=
      actualSpatialPairBilinear h (p.1-p.2) (fun ξ=>G (ξ,p.1)) (fun ξ=>G (ξ,p.2)):=by
    rw[actual_spatialPair_fourier_identity hh (p.1-p.2) (fun ξ=>G (ξ,p.1)) (fun ξ=>G (ξ,p.2))
      (hG.comp (measurable_id.prodMk measurable_const)) (hG.comp (measurable_id.prodMk measurable_const))
      (actual_box_test_row_integrable hA G hG hB hSupp p.1)
      (actual_box_test_row_integrable hA G hG hB hSupp p.2)]
    exact integral_congr_ae (Eventually.of_forall fun x=>actual_chirp_rows_identity h p.1 p.2 G x)
  have hY(x:EVec d):(∫p,P x p∂volume.prod volume)=
      chirpGaussian h 0 x*((‖actualExtensionTest G x‖^2:ℝ):ℂ):=by
    unfold P actualExtensionTest
    simp_rw[mul_assoc]
    rw[integral_const_mul,integral_prod_mul (f:=fun t=>actualExtensionTestRow G t x) (g:=fun s=>conj (actualExtensionTestRow G s x)),integral_conj]
    congr 1
    rw[Complex.mul_conj']
    push_cast
    rfl
  simp_rw[←hX,←hY]
  exact integral_integral_swap hPI

end
end R545.Actual
