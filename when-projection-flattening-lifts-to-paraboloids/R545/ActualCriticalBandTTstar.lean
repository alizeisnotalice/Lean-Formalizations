module
public import R545.ActualExtensionTestTTstar
public import R545.ActualCriticalExponent
public import R545.ActualDyadicBandInterpolation
public import R545.ActualCriticalTimeYoung
public import R545.ActualCriticalTimeKernel

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform ComplexConjugate
noncomputable section
set_option maxHeartbeats 9000000

def actualTestBandRow {d:ℕ}(G:EVec d×ℝ→ℂ)(r t:ℝ):ℝ≥0∞:=
  (∫⁻ξ,ENNReal.ofReal (‖G (ξ,t)‖^r))^(1/r)

theorem actualTestBandRow_measurable {d:ℕ}(G:EVec d×ℝ→ℂ)(hG:Measurable G)(r:ℝ):
    Measurable (actualTestBandRow G r):=by
  unfold actualTestBandRow
  apply Measurable.pow_const
  apply Measurable.lintegral_prod_right
  exact (((hG.comp measurable_swap).norm).pow_const _).ennreal_ofReal

theorem actual_bounded_row_power_integrable {d:ℕ}{R A:ℝ}(hA:0≤A)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0)(t:ℝ){p:ℝ}(hp:0<p):
    Integrable (fun ξ=>‖G (ξ,t)‖^p):=by
  have hI:Integrable ((closedBall (0:EVec d) R).indicator (fun _=>A^p)):=
    (integrableOn_const (C:=A^p) measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  apply hI.mono (((hG.comp (measurable_id.prodMk measurable_const)).norm).pow_const _).aestronglyMeasurable
  filter_upwards with ξ
  change ‖‖G (ξ,t)‖^p‖ ≤ ‖(closedBall (0:EVec d) R).indicator (fun _=>A^p) ξ‖
  by_cases hξ:ξ∈closedBall (0:EVec d) R
  · rw[indicator_of_mem hξ,Real.norm_of_nonneg (Real.rpow_nonneg hA _),Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hB _) hp.le
  · rw[indicator_of_notMem hξ,hSupp (ξ,t) (fun h=>hξ h.1),norm_zero,Real.zero_rpow hp.ne',norm_zero]

theorem actual_bounded_row_power_real {d:ℕ}{R A:ℝ}(hA:0≤A)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0)(t:ℝ){r:ℝ}(hr:0<r):
    actualTestBandRow G r t=ENNReal.ofReal ((∫ξ,‖G (ξ,t)‖^r)^(1/r)):=by
  unfold actualTestBandRow
  rw[←ofReal_integral_eq_lintegral_ofReal (actual_bounded_row_power_integrable hA G hG hB hSupp t hr)
      (Eventually.of_forall fun _=>Real.rpow_nonneg (norm_nonneg _) _),ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]

/-- Exact single dyadic amplitude row-pair estimate. The only
interpolation used here is the scalar minimum interpolation of the two
actual physical endpoint norm estimates. -/
theorem actual_critical_band_row_pair {d:ℕ}(hd:0<d){R L a:ℝ}(hL:1≤L)(ha:0<a)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0)
    (hBand:∀p,G p=0∨(a≤‖G p‖∧‖G p‖≤2*a))
    (t s:ℝ):
    ENNReal.ofReal ‖actualSpatialPairBilinear (2/L^2) (t-s) (fun ξ=>G (ξ,t)) (fun ξ=>G (ξ,s))‖≤
      ENNReal.ofReal (4*actualSpatialPairConst d)*
        (actualTestBandRow G (paraboloidCriticalExponent d/(paraboloidCriticalExponent d-1)) t)*
        (actualTestBandRow G (paraboloidCriticalExponent d/(paraboloidCriticalExponent d-1)) s)*
        criticalTimeKernel L R (paraboloidCriticalExponent d) (t-s):=by
  let q:=paraboloidCriticalExponent d
  let r:=q/(q-1)
  let θ:=2/r-1
  have hq:2<q:=by
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    dsimp[q,paraboloidCriticalExponent]
    linarith [show 0<4/(d:ℝ) by positivity]
  have hr:1<r:=(one_lt_div (by linarith)).2 (by linarith)
  have hr2:r<2:=(div_lt_iff₀ (by linarith)).2 (by linarith)
  have hr0:0<r:=by linarith
  have hD:1≤actualSpatialPairConst d:=le_max_left _ _
  have hD0:0<actualSpatialPairConst d:=zero_lt_one.trans_le hD
  have hG2(p:EVec d×ℝ):‖G p‖≤2*a:=by rcases hBand p with H|H;rw[H,norm_zero];positivity;exact H.2
  let f:=fun ξ:EVec d=>G (ξ,t)
  let g:=fun ξ:EVec d=>G (ξ,s)
  have hf:Measurable f:=hG.comp (measurable_id.prodMk measurable_const)
  have hg:Measurable g:=hG.comp (measurable_id.prodMk measurable_const)
  have hfI:=actual_box_test_row_integrable (by positivity:0≤2*a) G hG hG2 hSupp t
  have hgI:=actual_box_test_row_integrable (by positivity:0≤2*a) G hG hG2 hSupp s
  by_cases ht:t∈Icc (-R) R
  swap
  · have hf0:f=0:=funext fun ξ=>hSupp (ξ,t) (fun h=>ht h.2)
    rw[show (fun ξ=>G (ξ,t))=0 from hf0,actualSpatialPairBilinear]
    simp
  by_cases hs:s∈Icc (-R) R
  swap
  · have hg0:g=0:=funext fun ξ=>hSupp (ξ,s) (fun h=>hs h.2)
    rw[show (fun ξ=>G (ξ,s))=0 from hg0,actualSpatialPairBilinear]
    simp
  let S (u:ℝ):Set (EVec d):={ξ|a≤‖G (ξ,u)‖}
  have hSm(u:ℝ):MeasurableSet (S u):=measurableSet_le measurable_const
    ((hG.comp (measurable_id.prodMk measurable_const)).norm)
  let B:=closedBall (0:EVec d) R
  let ω:Measure (EVec d):=volume.restrict B
  letI:IsFiniteMeasure ω:=⟨by dsimp[ω];rw[Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
  have hSub(u:ℝ):S u⊆B:=by
    intro ξ hξ
    by_contra hh
    have h:=hSupp (ξ,u) (fun H=>hh H.1)
    change a≤‖G (ξ,u)‖ at hξ
    rw[h,norm_zero] at hξ
    linarith
  have hEq(u:ℝ)(p:ℝ)(hp:0<p):
      (∫ξ,‖G (ξ,u)‖^p∂ω)=∫ξ,‖G (ξ,u)‖^p:=by
    dsimp[ω]
    rw[←integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards with ξ
    by_cases hξ:ξ∈B
    · exact indicator_of_mem hξ _
    · rw[indicator_of_notMem hξ,hSupp (ξ,u) (fun h=>hξ h.1),norm_zero,Real.zero_rpow hp.ne']
  have hCtl(u:ℝ):
      (∫ξ,‖G (ξ,u)‖)≤2*a*ω.real (S u) ∧
      (∫ξ,‖G (ξ,u)‖^2)^(1/2:ℝ)≤2*a*(ω.real (S u))^(1/2:ℝ) ∧
      a*(ω.real (S u))^(1/r)≤(∫ξ,‖G (ξ,u)‖^r)^(1/r):=by
    have H:=actual_finite_band_norm_control ω (fun ξ=>G (ξ,u))
      (hG.comp (measurable_id.prodMk measurable_const)) (S u) (hSm u) hr ha
      (fun ξ hξ=>by rcases hBand (ξ,u) with H|H;exact H;exact False.elim (hξ H.1))
      (fun ξ hξ=>by rcases hBand (ξ,u) with H|H;change a≤‖G (ξ,u)‖ at hξ;rw[H,norm_zero] at hξ;linarith;exact H)
    have hL1:(∫ξ,‖G (ξ,u)‖∂ω)=∫ξ,‖G (ξ,u)‖:=by simpa only[Real.rpow_one] using hEq u 1 zero_lt_one
    have hL2:(∫ξ,‖G (ξ,u)‖^2∂ω)=∫ξ,‖G (ξ,u)‖^2:=by simpa only[Real.rpow_two] using hEq u 2 two_pos
    rw[hL1,hL2,hEq u r hr0] at H
    simpa only[Real.rpow_one] using H
  have hK:0≤(max ((L^2)⁻¹) |t-s|)^(-(d:ℝ)/2):=Real.rpow_nonneg (by positivity) _
  let K:ℝ:=(max ((L^2)⁻¹) |t-s|)^(-(d:ℝ)/2)
  let V:=‖actualSpatialPairBilinear (2/L^2) (t-s) f g‖
  have h1:V/actualSpatialPairConst d≤K*(2*a*ω.real (S t))*(2*a*ω.real (S s)):=by
    have H:=actual_spatialPair_L1 (by linarith:0<L) (t-s) f g hf hg hfI hgI
    apply (div_le_iff₀ hD0).2
    refine H.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hCtl t).1 hK) (hCtl s).1
      (integral_nonneg fun _=>norm_nonneg _) (by positivity)).trans ?_)
    exact le_mul_of_one_le_right (by positivity) hD
  have h2:V/actualSpatialPairConst d≤(2*a*(ω.real (S t))^(1/2:ℝ))*(2*a*(ω.real (S s))^(1/2:ℝ)):=by
    have H:=actual_spatialPair_L2 (by positivity:0<2/L^2) (t-s) f g hf hg hfI hgI
      (by simpa only[Real.rpow_two] using actual_bounded_row_power_integrable (by positivity:0≤2*a) G hG hG2 hSupp t two_pos)
      (by simpa only[Real.rpow_two] using actual_bounded_row_power_integrable (by positivity:0≤2*a) G hG hG2 hSupp s two_pos)
    apply (div_le_iff₀ hD0).2
    refine H.trans ?_
    rw[show (2*a*(ω.real (S t))^(1/2:ℝ))*(2*a*(ω.real (S s))^(1/2:ℝ))*actualSpatialPairConst d=
      actualSpatialPairConst d*(2*a*(ω.real (S t))^(1/2:ℝ))*(2*a*(ω.real (S s))^(1/2:ℝ)) by ring]
    gcongr
    · exact (hCtl t).2.1
    · exact (hCtl s).2.1
  have H:=actual_dyadic_band_bilinear_scalar hr hr2 hK ha ha ENNReal.toReal_nonneg ENNReal.toReal_nonneg h1 h2
  have hθ: (-(d:ℝ)/2)*(2/r-1)= -2/q:=by
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    dsimp[r,q,paraboloidCriticalExponent]
    field_simp [hdR.ne'] <;> ring
  have hTime:t-s∈Icc (-2*R) (2*R):=by constructor<;>linarith [ht.1,ht.2,hs.1,hs.2]
  have hKpow:K^(2/r-1)=(max ((L^2)⁻¹) |t-s|)^(-2/q):=by
    dsimp[K];rw[←Real.rpow_mul (by positivity),hθ]
  rw[actual_bounded_row_power_real (by positivity:0≤2*a) G hG hG2 hSupp t hr0,
    actual_bounded_row_power_real (by positivity:0≤2*a) G hG hG2 hSupp s hr0,
    criticalTimeKernel,indicator_of_mem hTime]
  dsimp[q,r] at *
  rw[←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have HH:V≤4*K^(2/(paraboloidCriticalExponent d/(paraboloidCriticalExponent d-1))-1)*
      (∫ξ,‖G (ξ,t)‖^(paraboloidCriticalExponent d/(paraboloidCriticalExponent d-1)))^(1/(paraboloidCriticalExponent d/(paraboloidCriticalExponent d-1)))*
      (∫ξ,‖G (ξ,s)‖^(paraboloidCriticalExponent d/(paraboloidCriticalExponent d-1)))^(1/(paraboloidCriticalExponent d/(paraboloidCriticalExponent d-1)))*actualSpatialPairConst d:=by
    apply (div_le_iff₀ hD0).1
    exact H.trans (by gcongr;exact (hCtl t).2.2;exact (hCtl s).2.2)
  exact HH.trans_eq (by rw[hKpow];ring)

end
end R545.Actual
