module
public import R545.ActualParaboloidFarMoment
public import R545.ActualParaboloidSmoothingPhase
public import R545.ActualCriticalDensityInterface

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000


theorem actual_ball_smoothing_real_measure_eq {d:ℕ}(ν:Measure (EVec d))[IsFiniteMeasure ν]
    {h:ℝ}(hh:0 < h):actualPositiveDensity (ballSmoothRealDensity ν h)=ballSmoothedMeasure ν h:=by
  unfold actualPositiveDensity ballSmoothedMeasure
  congr 1
  funext x
  rw[ballSmoothRealDensity,ENNReal.ofReal_toReal (actual_ball_smoothing_density_finite ν hh x)]

theorem actual_ball_smoothing_restrict_support {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    {L h:ℝ}(hL:1 ≤ L)(hh:0 < h)(hh1:h ≤ 1)(x:EVec d)(hx:x∉closedBall 0 (2*L)):
    ballSmoothRealDensity (μ.restrict (closedBall 0 L)) h x=0:=by
  have hx':2*L<‖x‖:=lt_of_not_ge (fun h=>hx (by simpa[mem_closedBall,dist_zero_right] using h))
  have hDisj:closedBall x h∩closedBall (0:EVec d) L=∅:=by
    apply Set.eq_empty_iff_forall_notMem.2
    intro y hy
    have hy1:dist y x ≤ h:=hy.1
    have hy2:‖y‖≤ L:=by simpa[mem_closedBall,dist_zero_right] using hy.2
    have H:=dist_triangle x y 0
    rw[dist_comm x y,dist_zero_right,dist_zero_right] at H
    linarith
  rw[ballSmoothRealDensity,ballSmoothDensity,Measure.restrict_apply measurableSet_closedBall,hDisj,measure_empty,mul_zero,ENNReal.toReal_zero]

theorem actual_ball_smoothing_real_L2 {d:ℕ}(ν:Measure (EVec d))[IsFiniteMeasure ν]
    {h A:ℝ}(hh:0 < h)(hA:0 ≤ A)
    (hE:(∫⁻x,(ballSmoothDensity ν h x)^2)≤ ENNReal.ofReal A):
    Integrable (fun x=>ballSmoothRealDensity ν h x ^ 2) ∧
      (∫x,ballSmoothRealDensity ν h x ^ 2)≤ A:=by
  have hFin:(∫⁻x,(ballSmoothDensity ν h x)^2)<∞:=hE.trans_lt ENNReal.ofReal_lt_top
  have hMem:=actual_ballSmoothRealDensity_memLp2 ν hh hFin
  have hI:Integrable (fun x=>ballSmoothRealDensity ν h x ^ 2):=by
    have H2:Integrable (fun x=>‖ballSmoothRealDensity ν h x‖^(2:ℝ)):=
      (integrable_norm_rpow_iff (ballSmoothRealDensity_measurable ν h).aestronglyMeasurable (p:=2) (by norm_num) (by simp)).2 hMem
    simpa only[Real.rpow_two,Real.norm_eq_abs,sq_abs] using H2
  have hEq:ENNReal.ofReal (∫x,ballSmoothRealDensity ν h x^2)=∫⁻x,(ballSmoothDensity ν h x)^2:=by
    rw[ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>sq_nonneg _)]
    apply lintegral_congr;intro x
    rw[ENNReal.ofReal_pow (ballSmoothRealDensity_nonneg ν h x),ballSmoothRealDensity,
      ENNReal.ofReal_toReal (actual_ball_smoothing_density_finite ν hh x)]
  refine ⟨hI,(ENNReal.ofReal_le_ofReal_iff hA).1 ?_⟩
  rw[hEq]
  exact hE

theorem actual_ball_smoothing_real_mass {d:ℕ}(ν:Measure (EVec d))[IsFiniteMeasure ν]
    {h:ℝ}(hh:0 < h):(∫x,ballSmoothRealDensity ν h x)=ν.real univ:=by
  have hI:=ballSmoothRealDensity_integrable ν hh
  have hEq:ENNReal.ofReal (∫x,ballSmoothRealDensity ν h x)=ν univ:=by
    rw[ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (ballSmoothRealDensity_nonneg ν h))]
    have H:=actual_ball_smoothing_mass ν hh
    rw[ballSmoothedMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at H
    rw[←H]
    apply lintegral_congr;intro x
    rw[ballSmoothRealDensity,ENNReal.ofReal_toReal (actual_ball_smoothing_density_finite ν hh x)]
  calc
    _=(ENNReal.ofReal (∫x,ballSmoothRealDensity ν h x)).toReal:=
      (ENNReal.toReal_ofReal (integral_nonneg (ballSmoothRealDensity_nonneg ν h))).symm
    _=_:=congrArg ENNReal.toReal hEq

/-- Final analytic assembly of the original fixed-q endpoint from a
genuine finite-time critical density estimate. No ANC hypothesis is used.
The far law, compact smoothing, physical phase error, and all scaling
are actual independent pieces. -/
theorem actual_full_second_moment_endpoint_of_critical {d:ℕ}(hd:0 < d)
    (hCrit:ActualCriticalDensityBound d)(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (hM:fullProjectionSecondMoment μ):
    ∀ε:ℝ,0<ε → ∃C:ℝ,0 ≤ C ∧ ∀R:ℝ,1 ≤ R → 
      actualOpenRealMoment (μ.map (paraboloidMap (d:=d))) (paraboloidCriticalExponent d) R ≤ C*R^ε:=by
  intro ε hε
  let q:=paraboloidCriticalExponent d
  let a:=paraboloidLargePower d
  have hd0:0<(d:ℝ):=by exact_mod_cast hd
  have hq:2 < q:=by
    dsimp[q,paraboloidCriticalExponent]
    have H:0 < 4/(d:ℝ):=by positivity
    linarith
  have ha:0 < a:=by dsimp[a,paraboloidLargePower];positivity
  let η:=ε/(4*(1+a))
  let β:=min 1 (ε/(4*q*(1+a)))
  have hη:0<η:=by dsimp[η];positivity
  have hβ:0<β:=lt_min zero_lt_one (by dsimp[q];positivity)
  have hβ1:β≤1:=min_le_left _ _
  obtain ⟨B,hB,HB⟩:=hCrit η hη
  obtain ⟨M,hM0,HM⟩:=actual_ball_smoothing_L2 hd μ hM hβ hβ1
  obtain ⟨D,hD,HD⟩:=actual_paraboloid_far_moment hd μ hM
  let P:=B*(1+M^(q/2)*10^(β*q))
  let U:=ballVolumeFactor (d+1)*(16*Real.pi/100)^q
  let C:ℝ:=3^q*(D+P+U)
  have hP:0 ≤ P:=by dsimp[P];positivity
  have hU:0 ≤ U:=by dsimp[U];have h:=ballVolumeFactor_pos (d+1);positivity
  refine ⟨C,by dsimp[C];positivity,fun R hR=>?_⟩
  have hRp:0 < R:=by linarith
  let L:=R^a
  let h:ℝ:=(10*R*L)^(-2:ℝ)
  have hL:1 ≤ L:=Real.one_le_rpow hR ha.le
  have hRL:1 ≤ R*L:=by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hL)]
  have h10:0 < 10*R*L:=by positivity
  have hh:0 < h:=Real.rpow_pos_of_pos h10 _
  have hh1:h ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith:1≤10*R*L) (by norm_num)
  let ν:=μ.restrict (closedBall 0 L)
  let νfar:=μ.restrict (closedBall 0 L)ᶜ
  letI:IsFiniteMeasure ν:=inferInstance
  letI:IsFiniteMeasure νfar:=inferInstance
  let σ:=μ.map (paraboloidMap (d:=d))
  let σnear:=ν.map (paraboloidMap (d:=d))
  let σfar:=νfar.map (paraboloidMap (d:=d))
  let f:=ballSmoothRealDensity ν h
  let σsmooth:=(actualPositiveDensity f).map (paraboloidMap (d:=d))
  have hMap:Measurable (paraboloidMap (d:=d)):=(paraboloidMap_continuous d).measurable
  have hνle:ν≤μ:=Measure.restrict_le_self
  have hνfarle:νfar≤μ:=Measure.restrict_le_self
  have hSplit:σ=σnear+σfar:=by
    dsimp[σ,σnear,σfar,ν,νfar]
    rw[←Measure.map_add _ _ hMap,Measure.restrict_add_restrict_compl measurableSet_closedBall]
  have hFar:actualOpenRealMoment σfar q R ≤ D:=by
    apply HD R hR νfar Measure.restrict_le_self _ q hq.le
    filter_upwards[ae_restrict_mem measurableSet_closedBall.compl (μ:=μ)] with x hx
    exact (lt_of_not_ge (show ¬‖x‖≤ L from by simpa[mem_closedBall,dist_zero_right] using hx)).le
  have hf:Measurable f:=ballSmoothRealDensity_measurable ν h
  have hf0(x:EVec d):0 ≤ f x:=ballSmoothRealDensity_nonneg ν h x
  have hfI:Integrable f:=ballSmoothRealDensity_integrable ν hh
  have hMenergy:=HM h hh hh1 ν Measure.restrict_le_self
  obtain ⟨hf2,hfBudget⟩:=actual_ball_smoothing_real_L2 ν hh (show 0 ≤ M*h^(-β) by positivity) hMenergy
  have hfMass:(∫x,f x)≤1:=by
    change (∫x,ballSmoothRealDensity ν h x)≤1
    rw[actual_ball_smoothing_real_mass ν hh]
    exact finite_measure_mass_real_le_one ν ((hνle univ).trans_eq measure_univ)
  have hfsupp:∀ᵐx∂volume,x∉closedBall 0 (2*L) → f x=0:=
    Eventually.of_forall fun x hx=>actual_ball_smoothing_restrict_support μ hL hh hh1 x hx
  have hNear:=HB R L hR hL f hf hf0 hfI hf2 hfMass hfsupp
  have hSmooth:actualOpenRealMoment σsmooth q R ≤ P*R^ε:=by
    have hpow:(∫x,f x^2)^(q/2)≤(M*h^(-β))^(q/2):=
      Real.rpow_le_rpow (integral_nonneg (fun x=>sq_nonneg _)) hfBudget (by linarith)
    have hExp:(η+β*q)*(1+a)≤ε:=by
      have hB':β≤ε/(4*q*(1+a)):=min_le_right _ _
      have hQ:0 < q:=by linarith
      have hA:0 < 1+a:=by linarith
      have hB'' := (le_div_iff₀ (by positivity:0 < 4*q*(1+a))).1 hB'
      have hEta:η*(1+a)=ε/4:=by dsimp[η];field_simp[show 1+a≠0 by linarith]
      calc
        _=η*(1+a)+β*(4*q*(1+a))/4:=by ring
        _≤ε/4+ε/4:=by rw[hEta];linarith
        _≤ε:=by linarith
    have hPow:(M*h^(-β))^(q/2)=M^(q/2)*10^(β*q)*(R*L)^(β*q):=by
      rw[Real.mul_rpow hM0 (by positivity),←Real.rpow_mul hh.le]
      dsimp[h]
      rw[←Real.rpow_mul h10.le,
        show (-2:ℝ)*(-β*(q/2))=β*q by ring,
        show 10*R*L=10*(R*L) by ring,Real.mul_rpow (by norm_num) (by positivity)]
      ring
    have hRLpow:1≤(R*L)^(β*q):=Real.one_le_rpow hRL (by positivity)
    calc
      _≤ B*(R*L)^η*(1+(M*h^(-β))^(q/2)):=hNear.trans (by gcongr)
      _≤ B*(R*L)^η*((1+M^(q/2)*10^(β*q))*(R*L)^(β*q)):=by
        rw[hPow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          1+M^(q/2)*10^(β*q)*(R*L)^(β*q) ≤
              (R*L)^(β*q)+M^(q/2)*10^(β*q)*(R*L)^(β*q):=
            add_le_add_left hRLpow _
          _=_:=by ring
      _=P*(R*L)^(η+β*q):=by dsimp[P];rw[Real.rpow_add (by positivity)];ring
      _=P*R^((1+a)*(η+β*q)):=by
        dsimp[L];have H:R*R^a=R^(1+a):=by rw[Real.rpow_add hRp,Real.rpow_one]
        rw[H,←Real.rpow_mul hRp.le]
      _≤ _:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by simpa[mul_comm] using hExp)) hP
  have hApprox(ξ:EVec (d+1))(hξ:ξ∈ball 0 R):
      ‖fourierMeasure σsmooth ξ-fourierMeasure σnear ξ‖≤16*Real.pi*R*L*h:=by
    dsimp only[σsmooth,f]
    rw[actual_ball_smoothing_real_measure_eq ν hh]
    have hSupp:∀ᵐx∂ν,‖x‖≤ L:=by
      filter_upwards[ae_restrict_mem (μ:=μ) measurableSet_closedBall] with x hx
      simpa[mem_closedBall,dist_zero_right] using hx
    have hξ':‖ξ‖≤ R:=(by simpa[mem_ball,dist_zero_right] using hξ : ‖ξ‖<R).le
    exact actual_paraboloid_smoothed_fourier_approx ν ((hνle univ).trans_eq measure_univ)
      hL hh hh1 hR hSupp ξ hξ' 
  have hErr: (volume (ball (0:EVec (d+1)) R)).toReal*(16*Real.pi*R*L*h)^q ≤ U:=by
    -- exact scalar exponent calculation in ambient d+1.
    rw[EuclideanSpace.volume_ball,Fintype.card_fin,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hRp.le]
    change R^(d+1)*(ENNReal.ofReal (ballVolumeFactor (d+1))).toReal*(16*Real.pi*R*L*h)^q ≤ U
    rw[ENNReal.toReal_ofReal (ballVolumeFactor_pos (d+1)).le]
    have hE:16*Real.pi*R*L*h=(16*Real.pi/100)/(R*L):=by
      dsimp[h];rw[Real.rpow_neg h10.le,Real.rpow_two];field_simp[hRp.ne',show L≠0 by linarith] <;> ring
    rw[hE,Real.div_rpow (by positivity) (by positivity),←Real.rpow_natCast,show ((d+1:ℕ):ℝ)=(d+1:ℝ) by push_cast;rfl]
    dsimp[L,U]
    have hRL':R*R^a=R^(1+a):=by rw[Real.rpow_add hRp,Real.rpow_one]
    rw[hRL',←Real.rpow_mul hRp.le]
    have hExp':(d+1:ℝ)-(1+a)*q ≤ 0:=by
      dsimp[a,paraboloidLargePower];nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) (show 0 ≤ 1+4*(d+2:ℝ) by positivity)]
    have H: R^((d+1:ℝ)-(1+a)*q)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hR hExp'
    rw[Real.rpow_sub hRp] at H
    calc
      _=(ballVolumeFactor (d+1)*(16*Real.pi/100)^q)*(R^(d+1:ℝ)/R^((1+a)*q)):=by ring
      _≤ _:=mul_le_of_le_one_right hU H
  have hPoint(ξ:EVec (d+1))(hξ:ξ∈ball 0 R):
      ‖fourierMeasure σ ξ‖^q ≤ 3^q*(‖fourierMeasure σfar ξ‖^q+‖fourierMeasure σsmooth ξ‖^q+
        (16*Real.pi*R*L*h)^q):=by
    let x:=‖fourierMeasure σfar ξ‖
    let y:=‖fourierMeasure σsmooth ξ‖
    let z:=16*Real.pi*R*L*h
    have hTri1:‖fourierMeasure σnear ξ‖≤ y+z:=by
      have H:=norm_sub_le (fourierMeasure σsmooth ξ) (fourierMeasure σsmooth ξ-fourierMeasure σnear ξ)
      rw[sub_sub_cancel] at H
      exact H.trans (add_le_add le_rfl (hApprox ξ hξ))
    have hTri:‖fourierMeasure σ ξ‖≤ x+y+z:=by
      rw[hSplit,fourierMeasure_add]
      exact (norm_add_le _ _).trans (by dsimp[x,y,z] at hTri1 ⊢;linarith)
    let w:=max x (max y z)
    have hMax:x+y+z ≤ 3*w:=by dsimp[w];linarith [le_max_left x (max y z),le_trans (le_max_left y z) (le_max_right x (max y z)),le_trans (le_max_right y z) (le_max_right x (max y z))]
    have hw:0 ≤ w:= (norm_nonneg _).trans (le_max_left _ _)
    refine (Real.rpow_le_rpow (norm_nonneg _) (hTri.trans hMax) (by linarith)).trans ?_
    rw[Real.mul_rpow (by norm_num) hw]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hx:0 ≤ x:=norm_nonneg _
    have hy:0 ≤ y:=norm_nonneg _
    have hz:0 ≤ z:=by dsimp[z];positivity
    have hxp:=Real.rpow_nonneg hx q
    have hyp:=Real.rpow_nonneg hy q
    have hzp:=Real.rpow_nonneg hz q
    change (max x (max y z))^q ≤ x^q+y^q+z^q
    rcases le_total x (max y z) with H|H
    · rw[max_eq_right H]
      rcases le_total y z with Hy|Hy
      · rw[max_eq_right Hy];linarith
      · rw[max_eq_left Hy];linarith
    · rw[max_eq_left H];linarith
  have hSσ:σ univ ≤ 1:=by dsimp only[σ];rw[Measure.map_apply hMap MeasurableSet.univ,preimage_univ,measure_univ]
  have hSfar:σfar univ ≤ 1:=by
    dsimp only[σfar]
    rw[Measure.map_apply hMap MeasurableSet.univ,preimage_univ]
    exact (hνfarle univ).trans_eq measure_univ
  have hSsmooth:σsmooth univ ≤ 1:=by
    dsimp only[σsmooth,f]
    rw[Measure.map_apply hMap MeasurableSet.univ,preimage_univ,actual_ball_smoothing_real_measure_eq ν hh,actual_ball_smoothing_mass ν hh]
    exact (hνle univ).trans_eq measure_univ
  let ω:=volume.restrict (ball (0:EVec (d+1)) R)
  letI:IsFiniteMeasure ω:=⟨by dsimp only[ω];rw[Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_ball_lt_top⟩
  have hI(τ:Measure (EVec (d+1)))[IsFiniteMeasure τ](hτ:τ univ ≤ 1):
      Integrable (fun ξ=>‖fourierMeasure τ ξ‖^q) ω:=
    (actual_subprob_real_moment_integrable τ hτ (by linarith) 0 R).mono_set ball_subset_closedBall
  letI:IsFiniteMeasure (actualPositiveDensity f):=actualPositiveDensity_finite f hfI hf0
  have hTot:actualOpenRealMoment σ q R ≤ 3^q*(actualOpenRealMoment σfar q R+actualOpenRealMoment σsmooth q R+
      (volume (ball (0:EVec (d+1)) R)).toReal*(16*Real.pi*R*L*h)^q):=by
    change (∫ξ,‖fourierMeasure σ ξ‖^q∂ω)≤ _
    calc
      _≤ ∫ξ,3^q*(‖fourierMeasure σfar ξ‖^q+‖fourierMeasure σsmooth ξ‖^q+(16*Real.pi*R*L*h)^q)∂ω:=by
        have hSumInt : Integrable (fun ξ:EVec (d+1)=>
            ‖fourierMeasure σfar ξ‖^q+‖fourierMeasure σsmooth ξ‖^q+(16*Real.pi*R*L*h)^q) ω :=
          ((hI σfar hSfar).add (hI σsmooth hSsmooth)).add (integrable_const _)
        apply integral_mono_ae (hI σ hSσ) (hSumInt.const_mul (3^q))
        filter_upwards[ae_restrict_mem (μ:=volume) measurableSet_ball] with ξ hξ
        exact hPoint ξ hξ
      _ = _ := by
        have hA : Integrable (fun ξ:EVec (d+1)=>
            ‖fourierMeasure σfar ξ‖^q+‖fourierMeasure σsmooth ξ‖^q) ω :=
          (hI σfar hSfar).add (hI σsmooth hSsmooth)
        have hB' : Integrable (fun _ : EVec (d+1)=>(16*Real.pi*R*L*h)^q) ω :=
          integrable_const _
        rw[integral_const_mul,integral_add hA hB',integral_add (hI σfar hSfar) (hI σsmooth hSsmooth),
          integral_const,smul_eq_mul]
        simp[actualOpenRealMoment,ω,Measure.real,Measure.restrict_apply MeasurableSet.univ]
  have hRε:1 ≤ R^ε:=Real.one_le_rpow hR hε.le
  refine hTot.trans ?_
  calc
    _≤3^q*(D+P*R^ε+U):=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hFar hSmooth) hErr) (by positivity)
    _≤3^q*(D*R^ε+P*R^ε+U*R^ε):=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (le_mul_of_one_le_right hD hRε) le_rfl)
          (le_mul_of_one_le_right hU hRε)) (by positivity)
    _=C*R^ε:=by dsimp[C];ring

end
end R545.Actual
