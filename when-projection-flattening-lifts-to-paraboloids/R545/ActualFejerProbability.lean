module
public import R545.ActualFejerError
public import R545.ActualFejerScaleChoice
public import R543.ActualGroupedMeasure

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 7000000

def fejerCutoffBump (d:ℕ):ContDiffBump (0:EVec d):=
  ⟨1,2,by norm_num,by norm_num⟩
def fixedFejerCutoff (d:ℕ):SchwartzMap (EVec d) ℝ:=
  (fejerCutoffBump d).hasCompactSupport.toSchwartzMap (fejerCutoffBump d).contDiff

theorem fixedFejerCutoff_apply (d:ℕ)(x:EVec d):fixedFejerCutoff d x=fejerCutoffBump d x:=rfl
theorem fixedFejerCutoff_nonneg (d:ℕ)(x:EVec d):0≤fixedFejerCutoff d x:=
  (fejerCutoffBump d).nonneg
theorem fixedFejerCutoff_supported (d:ℕ)(x:EVec d)(hx:x∉closedBall 0 2):fixedFejerCutoff d x=0:=by
  rw[fixedFejerCutoff_apply]
  exact (fejerCutoffBump d).zero_of_le_dist (by
    have hh:2<dist x 0:=lt_of_not_ge hx
    simpa[fejerCutoffBump,dist_comm] using hh.le)
theorem fixedFejerCutoff_one (d:ℕ)(x:EVec d)(hx:x∈closedBall 0 1):fixedFejerCutoff d x=1:=by
  rw[fixedFejerCutoff_apply]
  exact (fejerCutoffBump d).one_of_mem_closedBall hx

def fixedFejerMass (d:ℕ):ℝ:=∫x,gaussianRealCutoff (fixedFejerCutoff d) x

theorem fixedFejerMass_pos (d:ℕ):0<fixedFejerMass d:=by
  let S:=closedBall (0:EVec d) 1
  have hI:Integrable ((S).indicator (fun _=>Real.exp (-Real.pi):EVec d→ℝ)):=by
    rw[integrable_indicator_iff measurableSet_closedBall]
    letI:IsFiniteMeasure (volume.restrict S):=⟨by
      rw[Measure.restrict_apply MeasurableSet.univ,univ_inter]
      exact measure_closedBall_lt_top⟩
    exact integrable_const _
  have hP(x:EVec d):(S.indicator (fun _=>Real.exp (-Real.pi)) x)≤
      gaussianRealCutoff (fixedFejerCutoff d) x:=by
    by_cases hx:x∈S
    · rw[indicator_of_mem hx,gaussianRealCutoff,fixedFejerCutoff_one d x hx,one_mul]
      have hh:‖x‖≤1:=by simpa[S,mem_closedBall,dist_zero_right] using hx
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (show 0≤1-‖x‖^2 by nlinarith [norm_nonneg x])])
    · rw[indicator_of_notMem hx,gaussianRealCutoff];exact mul_nonneg (fixedFejerCutoff_nonneg d x) (Real.exp_nonneg _)
  have hpos:(0:ℝ)<(∫x,S.indicator (fun _=>Real.exp (-Real.pi)) x):=by
    rw[integral_indicator measurableSet_closedBall,integral_const,smul_eq_mul]
    have hh:0<(volume:Measure (EVec d)).real S:=ENNReal.toReal_pos
      (measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
    exact mul_pos (by simpa [Measure.real,Measure.restrict_apply MeasurableSet.univ] using hh) (Real.exp_pos _)
  exact hpos.trans_le (integral_mono hI (gaussianRealCutoff_integrable _) hP)

def normalFejerLaw {d:ℕ}(M:ℕ)(N:ℝ):Measure (EVec d):=
  (fejerMeasure (fixedFejerCutoff d) M N univ)⁻¹•fejerMeasure (fixedFejerCutoff d) M N

theorem normalFejerLaw_supported {d:ℕ}(M:ℕ)(N:ℝ):
    normalFejerLaw (d:=d) M N (closedBall 0 2)ᶜ=0:=by
  rw[normalFejerLaw,Measure.smul_apply,smul_eq_mul,
    fejerMeasure_supported _ _ _ _ measurableSet_closedBall (fixedFejerCutoff_supported d),mul_zero]

theorem fejerMeasure_mass_error {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(ha:∀x,0≤a x)
    {M:ℕ}(hM:0<M)(N:ℝ){e:ℝ}
    (hErr:‖fourierMeasure ((fejerMeasure a M N).map (paraboloidMap (d:=d))) (graphAppend 0 (N*(0:ℝ)))-
      (fejerDiagonalCount M 0:ℂ)/(M:ℂ)*actualChirpFourier a 0 0‖≤e):
    |(fejerMeasure a M N).real univ-∫x,gaussianRealCutoff a x|≤e:=by
  letI:=fejerMeasure_finite a M N
  have hMu:0<(M:ℂ).re:=by simpa using hM
  have hMapMass:((fejerMeasure a M N).map (paraboloidMap (d:=d))).real univ=
      (fejerMeasure a M N).real univ:=by
    unfold Measure.real
    rw[Measure.map_apply (paraboloidMap_continuous d).measurable MeasurableSet.univ,preimage_univ]
  rw[mul_zero,graphAppend_zero,fourierMeasure,smul_zero,charFun_zero,hMapMass,
      fejerDiagonalCount,actual_fejer_zero_diagonal_card,
      div_self (by exact_mod_cast hM.ne'),one_mul,actualChirpFourier_zero,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hErr
  exact hErr

theorem normalFejerLaw_probability_of_error {d:ℕ}{M:ℕ}(hM:0<M)(N:ℝ)
    (hErr:|(fejerMeasure (fixedFejerCutoff d) M N).real univ-fixedFejerMass d|≤fixedFejerMass d/8):
    IsProbabilityMeasure (normalFejerLaw (d:=d) M N)∧
      fixedFejerMass d/2≤(fejerMeasure (fixedFejerCutoff d) M N).real univ∧
      (fejerMeasure (fixedFejerCutoff d) M N).real univ≤2*fixedFejerMass d:=by
  letI:=fejerMeasure_finite (fixedFejerCutoff d) M N
  let μ:=fejerMeasure (fixedFejerCutoff d) M N
  have hI:=fixedFejerMass_pos d
  have hLo:fixedFejerMass d/2≤μ.real univ:=by linarith [(abs_le.mp hErr).1]
  have hHi:μ.real univ≤2*fixedFejerMass d:=by linarith[(abs_le.mp hErr).2]
  refine ⟨⟨?_⟩,hLo,hHi⟩
  have hm:0<μ.real univ:=(by positivity : 0<fixedFejerMass d/2).trans_le hLo
  have hm':μ univ≠0:=fun hz=>by unfold Measure.real at hm;rw[hz,ENNReal.toReal_zero] at hm;linarith
  rw[normalFejerLaw,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hm' (measure_ne_top μ _)]

/-- Uniform weighted base decay and real peak lower bound for an actual
finite normalized chirp block, provided its explicitly controlled
off-diagonal error is at most one eighth of the fixed positive mass. -/
theorem actual_normalFejerLaw_good {d:ℕ}{M:ℕ}(hM:0<M)(N:ℝ){α C:ℝ}(hC:0<C)
    (hZero:∀ξ:EVec d,(1+‖ξ‖)^α*‖actualChirpFourier (fixedFejerCutoff d) 0 ξ‖≤C)
    (hErr:∀l≤M,∀ξ:EVec d,(1+‖ξ‖)^α*
      ‖fourierMeasure ((fejerMeasure (fixedFejerCutoff d) M N).map (paraboloidMap (d:=d))) (graphAppend ξ (N*l))-
      (fejerDiagonalCount M l:ℂ)/(M:ℂ)*actualChirpFourier (fixedFejerCutoff d) 0 ξ‖≤fixedFejerMass d/8):
    IsProbabilityMeasure (normalFejerLaw (d:=d) M N) ∧
      (∀ξ:EVec d,(1+‖ξ‖)^α*‖fourierMeasure (normalFejerLaw (d:=d) M N) ξ‖≤
        2*(C+fixedFejerMass d/8)/(fixedFejerMass d)) ∧
      (∀l:ℕ,2*l≤M→(fourierMeasure ((normalFejerLaw (d:=d) M N).map (paraboloidMap (d:=d)))
        (graphAppend 0 (N*l))).re≥1/8):=by
  letI:=fejerMeasure_finite (fixedFejerCutoff d) M N
  let μ:=fejerMeasure (fixedFejerCutoff d) M N
  let I:=fixedFejerMass d
  have hI:0<I:=fixedFejerMass_pos d
  have H0:=hErr 0 (by omega) (0:EVec d)
  simp only[norm_zero,add_zero,Real.one_rpow,one_mul] at H0
  have hMass:=fejerMeasure_mass_error (fixedFejerCutoff d) (fixedFejerCutoff_nonneg d) hM N (e:=I/8) (by simpa only[Nat.cast_zero] using H0)
  obtain ⟨hProb,hLo,hHi⟩:=normalFejerLaw_probability_of_error hM N hMass
  have hMu:0<μ.real univ:=(half_pos hI).trans_le hLo
  refine ⟨hProb,?_,?_⟩
  · intro ξ
    have hh:=hErr 0 (by omega) ξ
    have hEq:fourierMeasure (μ.map (paraboloidMap (d:=d))) (graphAppend ξ (N*(0:ℝ)))=fourierMeasure μ ξ:=by
      rw[mul_zero,actual_fejer_lift_transform _ (fixedFejerCutoff_nonneg d),actual_fejer_base_transform _ (fixedFejerCutoff_nonneg d)]
      simp
    simp only[Nat.cast_zero] at hh
    dsimp[μ] at hEq
    rw[hEq,fejerDiagonalCount,actual_fejer_zero_diagonal_card,div_self (by exact_mod_cast hM.ne'),one_mul] at hh
    have hBound:(1+‖ξ‖)^α*‖fourierMeasure μ ξ‖≤C+I/8:=by
      have htri:=norm_add_le (fourierMeasure μ ξ-actualChirpFourier (fixedFejerCutoff d) 0 ξ)
        (actualChirpFourier (fixedFejerCutoff d) 0 ξ)
      rw[sub_add_cancel] at htri
      refine (mul_le_mul_of_nonneg_left htri (by positivity)).trans ?_
      rw[mul_add]
      linarith[hZero ξ]
    rw[normalFejerLaw,fourierMeasure_smul,norm_mul,Complex.norm_real,ENNReal.toReal_inv,
      Real.norm_of_nonneg (by positivity)]
    rw[←mul_assoc,mul_comm ((1+‖ξ‖)^α),mul_assoc]
    have hInv:(μ.real univ)⁻¹≤2/I:=by
      have h:=inv_anti₀ (half_pos hI) hLo
      convert h using 1 <;> field_simp[hI.ne']
    exact (mul_le_mul hInv hBound (by positivity) (by positivity)).trans_eq (by ring)
  · intro l hl
    have hlM:l≤M:=by omega
    have hh:=hErr l hlM (0:EVec d)
    simp only[norm_zero,add_zero,Real.one_rpow,one_mul,actualChirpFourier_zero] at hh
    let T:=fourierMeasure (μ.map (paraboloidMap (d:=d))) (graphAppend 0 (N*l))
    let D:ℝ:=fejerDiagonalCount M l
    have hD:((M-l:ℕ):ℝ)≤D:=by
      dsimp[D,fejerDiagonalCount]
      exact_mod_cast actual_fejer_diagonal_card_lower hlM
    have hDhalf:(M:ℝ)/2≤D:=by
      rw[Nat.cast_sub hlM] at hD
      have hh:(2:ℝ)*(l:ℝ)≤M:=by exact_mod_cast hl
      linarith
    have hErrRe:|T.re-(D/(M:ℝ))*I|≤I/8:=by
      have hnorm:=Complex.abs_re_le_norm (T-(D:ℂ)/(M:ℂ)*(I:ℂ))
      convert hnorm.trans hh using 1
      · simp[Complex.div_re,Complex.mul_re,D]
        field_simp[show (M:ℝ)≠0 by exact_mod_cast hM.ne'] <;> ring
    have hMr:0<(M:ℝ):=by exact_mod_cast hM
    have hCoef:1/2≤D/(M:ℝ):=(le_div_iff₀ hMr).mpr (by linarith)
    have hPeak:I/4≤T.re:=by
      linarith [ (abs_le.mp hErrRe).1, mul_le_mul_of_nonneg_right hCoef hI.le ]
    rw[normalFejerLaw,Measure.map_smul,fourierMeasure_smul,ENNReal.toReal_inv]
    simp only[Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change (1/8:ℝ)≤(μ.real univ)⁻¹*T.re
    rw[←div_eq_inv_mul]
    exact (le_div_iff₀ hMu).mpr (by linarith)
    exact (paraboloidMap_continuous d).measurable.aemeasurable

end
end R545.Actual
