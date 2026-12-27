module

public import R17.JointFineHelpers
public import R17.WhitneyDeepBall
public import R17.ActualWeakGradient

/-! ## R17.JointFineConcentration -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2700000
variable {d:ℕ}[Nonempty (Fin d)] {a A:ℝ}(P:JointConcentrationData (d:=d) a A)

/-- Local mass concentration vanishes at input-variation almost every
point: use actual Lebesgue differentiation and a persistent strict
detachment sample, then the actual Whitney charge and weak estimate. -/
theorem JointConcentrationData.fine_budget (hd:2≤d)(ha:0<a)(hA:a≤A):
    ∀ᵐx∂P.inputMass,∀ε:ℝ,0<ε→∀δ:ℝ,0<δ→∃r:ℝ,0<r∧r<δ∧
      ∀ᶠj:ℕ in atTop,P.errorMass j (closedBall x r)≤ENNReal.ofReal ε*volume (closedBall x r):=by
  obtain ⟨C,hC,L,hL,HC⟩:=actual_whitney_strict_gap_charge_ae hd a A ha hA
  have hAp:0<A:=ha.trans_le hA
  filter_upwards [P.input_strict_ae ha,P.inputMass_ac.ae_le (actualStrongApprox_lebesgue_ae P.hg.locallyIntegrable),
    P.inputMass_ac.ae_le (actualStrongApprox_lebesgue_ae P.hF.1.norm.locallyIntegrable)] with x hStrict hLg hLF
  intro ε hε δ hδ
  obtain ⟨θ,ρ,hθ,hρ,hGap⟩:=P.strict_gap_neighborhood ha x hLg hStrict
  let D:ℝ:=((3:ℝ)^d*(L+A+2)^d)/θ
  have hD:0<D:=by unfold D;positivity
  let κ:ℝ:=min (1/4) (ε/(8*(C+1)*(‖P.F x‖+2)))
  have hκ:0<κ:=by unfold κ;positivity
  have hκ1:κ<1:=(min_le_left _ _).trans_lt (by norm_num)
  have hκBudget:C*(‖P.F x‖*κ+2*κ)≤ε/2:=by
    have H:κ*(8*(C+1)*(‖P.F x‖+2))≤ε:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have H':0≤κ*(‖P.F x‖+2):=by positivity
    nlinarith [mul_nonneg (show 0≤κ by positivity) (show 0≤‖P.F x‖+2 by positivity)]
  let ζ:ℝ:=κ/(2*(D+1))
  have hζ:0<ζ:=by unfold ζ;positivity
  have hDζ:D*(2*ζ)≤κ:=by
    unfold ζ
    have H:0<D+1:=by positivity
    have he:2*(κ/(2*(D+1)))=κ/(D+1):=by field_simp <;> ring
    rw [he,mul_div]
    apply (div_le_iff₀ H).mpr
    nlinarith
  have hgSmall:=local_cube_error_small P.hg.locallyIntegrable x hLg hζ
  have hFSmall:=local_cube_error_small P.hF.1.norm.locallyIntegrable x hLF hκ
  have hRsmall:Ioo (0:ℝ) (min ρ δ)∈𝓝[>] 0:=by
    rw [show Ioo (0:ℝ) (min ρ δ)=Iio (min ρ δ)∩Ioi 0 by ext y; simp [and_comm]]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hρ hδ))) self_mem_nhdsWithin
  obtain ⟨R,hgR,hFR,hR⟩:=(hgSmall.and (hFSmall.and hRsmall)).exists
  have hR0:0<R:=hR.1
  have hRρ:R<ρ:=hR.2.trans_le (min_le_left _ _)
  have hRδ:R<δ:=hR.2.trans_le (min_le_right _ _)
  let B:=closedBall x (R/2)
  let Q:=openCube x R
  let V:=volume B
  let v:=V.toReal
  have hV0:0<V:=by unfold V B;rw [Measure.addHaar_closedBall_eq_addHaar_ball];exact measure_ball_pos volume _ (by positivity)
  have hVt:V≠⊤:=measure_closedBall_lt_top.ne
  have hv:0<v:=ENNReal.toReal_pos hV0.ne' hVt
  have hvEq:ENNReal.ofReal v=V:=ENNReal.ofReal_toReal hVt
  have hQ:MeasurableSet Q:=openCube_measurable _ _
  have hBsub:B⊆Q:=closedBall_half_subset_openCube x hR0
  have hVolLe:V≤volume (ball (0:X d) R):=by
    unfold V B
    rw [Measure.addHaar_closedBall_eq_addHaar_ball,volume_ball_scale x (by positivity:0<R/2),←volume_ball_scale (0:X d) (by positivity:0<R/2)]
    exact measure_mono (ball_subset_ball (by linarith))
  obtain ⟨k,hk⟩:=(R136.dyadicRadius_tends.eventually (Iio_mem_nhds (show 0<R/(1+A) by positivity))).exists
  let t:=R136.dyadicRadius k
  have ht:0<t:=R136.dyadicRadius_pos k
  have htR:(1+A)*t≤R:=by rw [mul_comm];exact ((lt_div_iff₀ (by positivity:0<1+A)).mp hk).le
  refine ⟨R/2,by positivity,by linarith,?_⟩
  filter_upwards [hGap R hR0 hRρ,
    P.hgT.eventually (Iio_mem_nhds (show 0<ζ*v by positivity)),
    P.inputMass_stable (κ*v) (by positivity),
    P.error_split_eventually ha k (closedCube x R) (closedCube_isCompact x hR0.le) (η:=ε*v/2) (by positivity)] with j hGapj hgj hSt hSplit
  let O:=whitneyExceptional (P.gj j) x R (P.g x) θ L A
  have hO:IsOpen O:=whitneyExceptional_open _ _ _ _ _ _ _
  have hjLocal:(∫y in openCube x (3*R),|P.gj j y-P.g x|)≤2*ζ*v:=by
    have hI:=localIntegrable_cube (datum_sub_const_locallyIntegrable (P.hgj j).locallyIntegrable (P.g x)) x (3*R)
    have hJ:=localIntegrable_cube (datum_sub_const_locallyIntegrable P.hg.locallyIntegrable (P.g x)) x (3*R)
    have hIJ:Integrable (fun y=>|P.gj j y-P.g y|) volume:=((P.hgj j).sub P.hg).abs
    have HH:(∫y in openCube x (3*R),|P.gj j y-P.g x|)≤
        ∫y in openCube x (3*R),|P.gj j y-P.g y|+|P.g y-P.g x|:=by
      apply integral_mono hI.abs (hIJ.integrableOn.add hJ.abs)
      intro y
      have H:=abs_add_le (P.gj j y-P.g y) (P.g y-P.g x)
      rwa [sub_add_sub_cancel] at H
    have he:(∫y in openCube x (3*R),|P.gj j y-P.g y|+|P.g y-P.g x|)=
        (∫y in openCube x (3*R),|P.gj j y-P.g y|)+(∫y in openCube x (3*R),|P.g y-P.g x|):=
      integral_add hIJ.integrableOn hJ.abs
    rw [he] at HH
    have hq: (∫y in openCube x (3*R),|P.gj j y-P.g y|)≤∫y,|P.gj j y-P.g y|:=
      setIntegral_le_integral hIJ (Eventually.of_forall fun _=>abs_nonneg _)
    change (∫y in openCube x (3*R),|P.g y-P.g x|)≤ζ*v at hgR
    linarith
  have hOV:volume O≤ENNReal.ofReal κ*V:=by
    have HH:=whitneyExceptional_volume_bound (P.hgj j).locallyIntegrable x R (P.g x) hθ hL hAp.le
    change volume O≤ENNReal.ofReal D*ENNReal.ofReal _ at HH
    calc
      _≤ENNReal.ofReal D*ENNReal.ofReal _:=HH
      _≤ENNReal.ofReal D*ENNReal.ofReal (2*ζ*v):=mul_le_mul_right (ENNReal.ofReal_le_ofReal hjLocal) _
      _≤ENNReal.ofReal κ*V:=by
        rw [←hvEq,←ENNReal.ofReal_mul hD.le,←ENNReal.ofReal_mul hκ.le]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right hDζ hv.le])
  have hOVstrict:volume O<volume (ball (0:X d) R):=by
    apply lt_of_lt_of_le (hOV.trans_lt ?_) hVolLe
    have H:ENNReal.ofReal κ*V<(1:ℝ≥0∞)*V:=(ENNReal.mul_lt_mul_left hV0.ne' hVt) (by simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num:0<(1:ℝ))).mpr hκ1)
    simpa using H
  let E:=O∩openCube x (3*R)
  have hE:MeasurableSet E:=hO.measurableSet.inter (openCube_measurable _ _)
  have hInput:P.inputMass E≤ENNReal.ofReal (‖P.F x‖*κ*v+κ*v):=by
    rw [P.inputMass_apply hE]
    have hP:∀y,ENNReal.ofReal ‖P.F y‖≤ENNReal.ofReal ‖P.F x‖+ENNReal.ofReal |‖P.F y‖-‖P.F x‖|:=by
      intro y
      rw [←ENNReal.ofReal_add (norm_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (‖P.F y‖-‖P.F x‖)])
    have hInt:IntegrableOn (fun y=>|‖P.F y‖-‖P.F x‖|) (openCube x (3*R)) volume:=
      (localIntegrable_cube (datum_sub_const_locallyIntegrable P.hF.1.norm.locallyIntegrable _) x _).abs
    have hIntE:IntegrableOn (fun y=>|‖P.F y‖-‖P.F x‖|) E volume:=hInt.mono_set inter_subset_right
    calc
      _≤∫⁻y in E,ENNReal.ofReal ‖P.F x‖+ENNReal.ofReal |‖P.F y‖-‖P.F x‖|:=lintegral_mono hP
      _=ENNReal.ofReal ‖P.F x‖*volume E+ENNReal.ofReal (∫y in E,|‖P.F y‖-‖P.F x‖|):=by
        rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,
          ←ofReal_integral_eq_lintegral_ofReal hIntE (Eventually.of_forall fun _=>abs_nonneg _)]
      _≤ENNReal.ofReal ‖P.F x‖*(ENNReal.ofReal κ*V)+ENNReal.ofReal (κ*v):=by
        have H: (∫y in E,|‖P.F y‖-‖P.F x‖|)≤∫y in openCube x (3*R),|‖P.F y‖-‖P.F x‖|:=
          setIntegral_mono_set hInt (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun _ hy=>hy.2)
        exact add_le_add (mul_le_mul_right ((measure_mono inter_subset_left).trans hOV) _)
          (ENNReal.ofReal_le_ofReal (H.trans hFR))
      _=_:=by
        rw [←hvEq,←mul_assoc,←ENNReal.ofReal_mul (norm_nonneg _),←ENNReal.ofReal_mul (by positivity),
          ←ENNReal.ofReal_add (by positivity) (by positivity)]
  have hInj:P.inputMassj j E≤ENNReal.ofReal (‖P.F x‖*κ*v+2*κ*v):=by
    refine (hSt E).trans ?_
    rw [show ‖P.F x‖*κ*v+2*κ*v=(‖P.F x‖*κ*v+κ*v)+κ*v by ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add_left hInput _
  have hW:=HC (P.αj j) (P.haj j) (P.hAj j) (P.gj j) (P.hgj j) (P.hNj j)
    (P.inputPolarj j) (P.Hj j) (P.hmHj j) (P.outputPolarj j) (P.hUlocj j)
    (fun S hS=>P.outputMassj_apply j hS) (P.actual_selection ha j) x R hR0 t ht htR
    (P.g x) θ hθ hGapj hOVstrict
  change P.outputMassj j (Q∩P.smallerSet j k)≤ENNReal.ofReal C*P.inputMassj j E at hW
  have hSplitQ:=hSplit Q hQ (openCube_subset_closedCube x R)
  change P.errorMass j B≤ENNReal.ofReal ε*V
  calc
    _≤P.errorMass j Q:=measure_mono hBsub
    _≤P.outputMassj j (Q∩P.smallerSet j k)+ENNReal.ofReal (ε*v/2):=hSplitQ
    _≤ENNReal.ofReal C*P.inputMassj j E+ENNReal.ofReal (ε*v/2):=add_le_add_left hW _
    _≤ENNReal.ofReal C*ENNReal.ofReal (‖P.F x‖*κ*v+2*κ*v)+ENNReal.ofReal (ε*v/2):=
      add_le_add_left (mul_le_mul_right hInj _) _
    _≤ENNReal.ofReal ε*V:=by
      rw [←hvEq,←ENNReal.ofReal_mul hC.le,←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul hε.le]
      apply ENNReal.ofReal_le_ofReal
      have H:=mul_le_mul_of_nonneg_right hκBudget hv.le
      nlinarith
end
end R17

end

/-! ## R17.JointGradientConcentrationFinal -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {d:ℕ}[Nonempty (Fin d)] {a A:ℝ}(P:JointConcentrationData (d:=d) a A)

lemma finite_measure_tail_tendsto (μ:Measure (X d))[IsFiniteMeasure μ]:
    Tendsto (fun n:ℕ=>μ {x| (n:ℝ)<‖x‖}) atTop (𝓝 0):=by
  let E:=fun n:ℕ=>{x:X d|(n:ℝ)<‖x‖}
  have hE:Antitone E:=by
    intro m n hmn x hx
    change (m:ℝ)<‖x‖
    exact lt_of_le_of_lt (by exact_mod_cast hmn: (m:ℝ)≤(n:ℝ)) hx
  have hM:∀n,MeasurableSet (E n):=fun n=>measurableSet_lt measurable_const continuous_norm.measurable
  have hInter:(⋂n,E n)=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n,hn⟩:=exists_nat_gt ‖x‖
    exact (not_lt_of_gt hn) (mem_iInter.mp hx n)
  have hT:=tendsto_measure_iInter_atTop (μ:=μ) (fun n=>(hM n).nullMeasurableSet) hE ⟨0,measure_ne_top _ _⟩
  rwa [hInter,measure_empty] at hT

lemma JointConcentrationData.input_integral_uniform:
    ∃M:ℝ,0≤M ∧∀j,(∫x,P.gj j x)≤M:=by
  obtain ⟨B,hB⟩:=P.hgT.bddAbove_range
  let M:=max B 0+(∫x,P.g x)
  refine ⟨M,add_nonneg (le_max_right _ _) (integral_nonneg P.hN),?_⟩
  intro j
  have H:(∫x,P.gj j x)≤∫x,|P.gj j x-P.g x|+P.g x:=by
    apply integral_mono (P.hgj j) (((P.hgj j).sub P.hg).abs.add P.hg)
    intro x
    change P.gj j x≤|P.gj j x-P.g x|+P.g x
    linarith [le_abs_self (P.gj j x-P.g x)]
  have he:(∫x,|P.gj j x-P.g x|+P.g x)=(∫x,|P.gj j x-P.g x|)+(∫x,P.g x):=
    integral_add ((P.hgj j).sub P.hg).abs P.hg
  rw [he] at H
  exact H.trans (add_le_add_left ((hB (mem_range_self j)).trans (le_max_left _ _)) _)

lemma JointConcentrationData.errorMass_le_outputs(j:ℕ):
    P.errorMass j≤P.outputMassj j+P.outputPolar.mass:=by
  change volume.withDensity (fun x=>ENNReal.ofReal ‖P.Hj j x-P.H x‖)≤
    volume.withDensity (fun x=>ENNReal.ofReal ‖P.Hj j x‖)+volume.withDensity (fun x=>ENNReal.ofReal ‖P.H x‖)
  rw [←withDensity_add_left ((P.hmHj j).norm.ennreal_ofReal)]
  apply withDensity_mono
  apply Eventually.of_forall
  intro x
  change ENNReal.ofReal ‖P.Hj j x-P.H x‖≤ENNReal.ofReal ‖P.Hj j x‖+ENNReal.ofReal ‖P.H x‖
  rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)

/-- Genuine joint strong L1 gradient convergence from actual a.e.
convergence: local Whitney concentration plus the true optimal-radius
tail estimate yields full-space convergence, all apertures in [a,A]. -/
theorem JointConcentrationData.actual_gradient_L1 (hd:2≤d)(ha:0<a)(hA:a≤A):
    Tendsto (fun j=>∫x,‖P.Hj j x-P.H x‖ ∂volume) atTop (𝓝 0):=by
  letI:=P.inputMass_finite
  letI:IsFiniteMeasure P.outputPolar.mass:=⟨P.outputPolar.finite⟩
  obtain ⟨D,hD,HD⟩:=P.compact_budget hd ha hA
  have hLocal:=deterministic_local_concentration P.inputMass P.inputMass_ac P.errorMass hD.le HD (P.fine_budget hd ha hA)
  obtain ⟨C,hC,HC⟩:=actual_tail_gradient_estimate hd a A ha hA
  obtain ⟨M,hM,hMt⟩:=P.input_integral_uniform
  have hGlobal:Tendsto (fun j=>P.errorMass j univ) atTop (𝓝 0):=by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    by_cases hTop:ε=⊤
    · exact Eventually.of_forall fun j=>hTop ▸ le_top
    let η:ℝ:=ε.toReal/(8*(C+1))
    have hεR:0<ε.toReal:=ENNReal.toReal_pos hε.ne' hTop
    have hη:0<η:=by unfold η;positivity
    obtain ⟨n,hn1,hn2⟩:=(((ENNReal.tendsto_nhds_zero.mp (finite_measure_tail_tendsto P.inputMass)) _
        (ENNReal.ofReal_pos.mpr hη)).and
      ((ENNReal.tendsto_nhds_zero.mp (finite_measure_tail_tendsto P.outputPolar.mass)) _
        (ENNReal.ofReal_pos.mpr hη))).exists
    let R:ℝ:=2*((n:ℝ)+1)+M/η+1
    have hR:0<R:=by unfold R;positivity
    have hnR:(n:ℝ)≤R/2:=by unfold R;linarith [div_nonneg hM hη.le]
    have hMR:M/R≤η:=by
      apply (div_le_iff₀ hR).mpr
      have h:(M/η)*η=M:=div_mul_cancel₀ _ hη.ne'
      unfold R
      nlinarith [mul_nonneg hη.le (show 0≤(n:ℝ) by positivity)]
    let K:=closedBall (0:X d) R
    let E:Set (X d):={x|R<‖x‖}
    have hK:IsCompact K:=isCompact_closedBall _ _
    have hE:MeasurableSet E:=measurableSet_lt measurable_const continuous_norm.measurable
    have hCov:K∪E=univ:=by
      ext x
      simp only [mem_union,mem_univ,iff_true,K,E,mem_closedBall,dist_zero_right,mem_setOf_eq]
      exact le_or_gt _ _
    have hTele:=ENNReal.tendsto_nhds_zero.mp (hLocal K hK) (ENNReal.ofReal (ε.toReal/2))
      (ENNReal.ofReal_pos.mpr (by positivity))
    filter_upwards [hTele,P.inputMass_stable η hη] with j hj hSt
    have hInput:P.inputMassj j {x|R/2<‖x‖}≤ENNReal.ofReal η+ENNReal.ofReal η:=
      (hSt _).trans (add_le_add_left ((measure_mono (fun x hx=>hnR.trans_lt hx)).trans hn1) _)
    have hOut:P.outputMassj j E≤ENNReal.ofReal C*(ENNReal.ofReal η+(ENNReal.ofReal η+ENNReal.ofReal η)):=by
      have H:=HC (P.αj j) (P.haj j) (P.hAj j) (P.gj j) (P.hgj j) (P.hNj j) (P.inputPolarj j)
        (P.Hj j) (P.hmHj j) (P.outputPolarj j) (P.hUlocj j)
        (fun S hS=>P.outputMassj_apply j hS) (P.actual_selection ha j) R hR
      exact H.trans (mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal
        ((div_le_div_of_nonneg_right (hMt j) hR.le).trans hMR)) hInput) _)
    have hOld:P.outputPolar.mass E≤ENNReal.ofReal η:=
      (measure_mono (fun x hx=>hnR.trans_lt (lt_of_le_of_lt (by linarith:R/2≤R) hx))).trans hn2
    have hErr:P.errorMass j E≤ENNReal.ofReal C*(ENNReal.ofReal η+(ENNReal.ofReal η+ENNReal.ofReal η))+ENNReal.ofReal η:=
      (P.errorMass_le_outputs j E).trans (by rw [Measure.add_apply];exact add_le_add hOut hOld)
    calc
      _=P.errorMass j (K∪E):=by rw [hCov]
      _≤P.errorMass j K+P.errorMass j E:=measure_union_le K E
      _≤ENNReal.ofReal (ε.toReal/2)+(ENNReal.ofReal C*(ENNReal.ofReal η+(ENNReal.ofReal η+ENNReal.ofReal η))+ENNReal.ofReal η):=add_le_add hj hErr
      _≤ENNReal.ofReal ε.toReal:=by
        rw [←ENNReal.ofReal_add hη.le hη.le,←ENNReal.ofReal_add hη.le (by positivity),
          ←ENNReal.ofReal_mul hC.le,←ENNReal.ofReal_add (by positivity) hη.le,←ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hh:η*(8*(C+1))=ε.toReal:=by unfold η;field_simp
        nlinarith [mul_nonneg hC.le hη.le]
      _=ε:=ENNReal.ofReal_toReal hTop
  have hT:=ENNReal.continuousAt_toReal (by simp:(0:ℝ≥0∞)≠⊤) |>.tendsto.comp hGlobal
  have hEq(j:ℕ):(P.errorMass j univ).toReal=∫x,‖P.Hj j x-P.H x‖:=by
    have hI:Integrable (fun x=>‖P.Hj j x-P.H x‖) volume:=((P.hHj j).1.sub P.hH.1).norm
    rw [P.errorMass_apply j MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>norm_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)]
  simpa only [Function.comp_def,hEq,ENNReal.toReal_zero] using hT
end
end R17

end

/-! ## R17.ActualJointContinuity -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Literal Lebesgue L^q norm in moment form. For q>0 this equals
(eLpNorm f (ofReal q) volume).toReal for integrable q-th powers. -/
def actualLqNorm (q:ℝ)(f:X d→ℝ):ℝ:=(qMoment q f).toReal^(1/q)

theorem actual_joint_W11_compact_apertures (hd:2≤d){a A:ℝ}(ha:0<a)(hA:a≤A)
    {u:X d→ℝ}{F H:X d→X d}(hu:Integrable u volume)(hF:WeakGradient u F)
    {α:ℝ}(haα:a≤α)(hαA:α≤A)(αs:ℕ→ℝ)(hαs:∀n,a≤αs n∧αs n≤A)(hαT:Tendsto αs atTop (𝓝 α))
    (us:ℕ→X d→ℝ)(Fs Hs:ℕ→X d→X d)(hus:∀n,Integrable (us n) volume)
    (hFs:∀n,WeakGradient (us n) (Fs n))
    (hUloc:LocallyIntegrable (actualMaxReal α (fun y=>|u y|)) volume)
    (hH:WeakGradient (actualMaxReal α (fun y=>|u y|)) H)
    (hUsloc:∀n,LocallyIntegrable (actualMaxReal (αs n) (fun y=>|us n y|)) volume)
    (hHs:∀n,WeakGradient (actualMaxReal (αs n) (fun y=>|us n y|)) (Hs n))
    (huT:Tendsto (fun n=>∫y,|us n y-u y|) atTop (𝓝 0))
    (hFT:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0)):
    Tendsto (fun n=>actualLqNorm (bvSobolevExponent d) (fun x=>
      actualMaxReal (αs n) (fun y=>|us n y|) x-actualMaxReal α (fun y=>|u y|) x)+
      ∫x,‖Hs n x-H x‖) atTop (𝓝 0):=by
  have hGrad:=actual_joint_signed_gradient_limit hd ha hA (fun P=>P.actual_gradient_L1 hd ha hA)
    hu hF haα hαA αs hαs hαT us Fs Hs hus hFs hUloc hH hUsloc hHs huT hFT
  obtain ⟨G,hGAC,hG⟩:=actual_W11_input_polar F hF.1 hF.2
  choose D hDAC hD using (fun n=>actual_W11_input_polar (fun x=>Fs n x-F x) ((hFs n).sub (hus n).locallyIntegrable hu.locallyIntegrable hF).1
    ((hFs n).sub (hus n).locallyIntegrable hu.locallyIntegrable hF).2)
  have hDT:Tendsto (fun n=>(D n).mass univ) atTop (𝓝 0):=by
    have hF':Tendsto (fun n=>ENNReal.ofReal (∫x,‖Fs n x-F x‖)) atTop (𝓝 0):=by
      simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hFT
    have hE(n:ℕ):(D n).mass univ=ENNReal.ofReal (∫x,‖Fs n x-F x‖):=by
      rw [←hD n,ENNReal.ofReal_toReal (D n).finite.ne]
    simpa only [←hE] using hF'
  have hValue:=joint_value_BV hd ha haα hαA αs hαs hαT u us hu G hus D hDT
  let p:=bvSobolevExponent d
  have hp:0<p:=lt_trans zero_lt_one (bvSobolevExponent_gt_one hd)
  have hReal:Tendsto (fun n=>(qMoment p (fun x=>actualMaxReal (αs n) (fun y=>|us n y|) x-
      actualMaxReal α (fun y=>|u y|) x)).toReal) atTop (𝓝 0):=by
    have H := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hValue
    change Tendsto (fun n=>(qMoment p (fun x=>actualMaxReal (αs n) (fun y=>|us n y|) x-
      actualMaxReal α (fun y=>|u y|) x)).toReal) atTop (𝓝 ((0:ℝ≥0∞).toReal)) at H
    rw [ENNReal.toReal_zero] at H
    exact H
  have hQ:Tendsto (fun n=>actualLqNorm p (fun x=>actualMaxReal (αs n) (fun y=>|us n y|) x-
      actualMaxReal α (fun y=>|u y|) x)) atTop (𝓝 0):=by
    unfold actualLqNorm
    have HT:=hReal.rpow_const (p:=1/p) (Or.inr (one_div_nonneg.mpr hp.le))
    rw [Real.zero_rpow (one_div_ne_zero hp.ne')] at HT
    exact HT
  simpa only [zero_add] using hQ.add hGrad

/-- Original Theorem 1.2 with arbitrary positive aperture sequence, no
global bound assumed: convergence to a positive limit supplies an
eventual compact range, and altering only that finite prefix preserves
the exact conclusion. -/
theorem actual_joint_W11 (hd:2≤d)
    {u:X d→ℝ}{F H:X d→X d}(hu:Integrable u volume)(hF:WeakGradient u F)
    {α:ℝ}(hα:0<α)(αs:ℕ→ℝ)(hαs:∀n,0<αs n)(hαT:Tendsto αs atTop (𝓝 α))
    (us:ℕ→X d→ℝ)(Fs Hs:ℕ→X d→X d)(hus:∀n,Integrable (us n) volume)
    (hFs:∀n,WeakGradient (us n) (Fs n))
    (hUloc:LocallyIntegrable (actualMaxReal α (fun y=>|u y|)) volume)
    (hH:WeakGradient (actualMaxReal α (fun y=>|u y|)) H)
    (hUsloc:∀n,LocallyIntegrable (actualMaxReal (αs n) (fun y=>|us n y|)) volume)
    (hHs:∀n,WeakGradient (actualMaxReal (αs n) (fun y=>|us n y|)) (Hs n))
    (huT:Tendsto (fun n=>∫y,|us n y-u y|) atTop (𝓝 0))
    (hFT:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0)):
    Tendsto (fun n=>actualLqNorm (bvSobolevExponent d) (fun x=>
      actualMaxReal (αs n) (fun y=>|us n y|) x-actualMaxReal α (fun y=>|u y|) x)+
      ∫x,‖Hs n x-H x‖) atTop (𝓝 0):=by
  let a:=α/2
  let A:=2*α
  have ha:0<a:=half_pos hα
  have haα:a≤α:=by dsimp [a];linarith
  have hαA:α≤A:=by dsimp [A];linarith
  let P:ℕ→Prop:=fun n=>a≤αs n∧αs n≤A
  have hP:∀ᶠ n in atTop,P n:=hαT.eventually (Icc_mem_nhds (by dsimp [a];linarith) (by dsimp [A];linarith))
  let β:=fun n=>if P n then αs n else α
  let vs:=fun n=>if P n then us n else u
  let Vs:=fun n=>if P n then Fs n else F
  let Ws:=fun n=>if P n then Hs n else H
  have hβ:∀n,a≤β n∧β n≤A:=by intro n;unfold β;split_ifs with h;exact h;exact ⟨haα,hαA⟩
  have hβT:Tendsto β atTop (𝓝 α):=hαT.congr' (hP.mono fun n hn=>by simp [β,hn])
  have hvs:∀n,Integrable (vs n) volume:=by intro n;unfold vs;split_ifs;exact hus n;exact hu
  have hVs:∀n,WeakGradient (vs n) (Vs n):=by intro n;unfold vs Vs;split_ifs;exact hFs n;exact hF
  have hWloc:∀n,LocallyIntegrable (actualMaxReal (β n) (fun y=>|vs n y|)) volume:=by
    intro n;unfold β vs;split_ifs;exact hUsloc n;exact hUloc
  have hWs:∀n,WeakGradient (actualMaxReal (β n) (fun y=>|vs n y|)) (Ws n):=by
    intro n;unfold β vs Ws;split_ifs;exact hHs n;exact hH
  have hvT:Tendsto (fun n=>∫y,|vs n y-u y|) atTop (𝓝 0):=huT.congr' (hP.mono fun n hn=>by simp [vs,hn])
  have hVT:Tendsto (fun n=>∫y,‖Vs n y-F y‖) atTop (𝓝 0):=hFT.congr' (hP.mono fun n hn=>by simp [Vs,hn])
  have h:=actual_joint_W11_compact_apertures hd ha (haα.trans hαA) hu hF haα hαA β hβ hβT
    vs Vs Ws hvs hVs hUloc hH hWloc hWs hvT hVT
  exact h.congr' (hP.mono fun n hn=>by simp [β,vs,Ws,hn])

end
end R17

end

/-! ## R17.ActualValueNormFinite -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}[Nonempty (Fin d)]
theorem actual_W11_max_value_finite (hd:2≤d){u:X d→ℝ}{F:X d→X d}
    (hu:Integrable u volume)(hF:WeakGradient u F){α:ℝ}(hα:0≤α):
    qMoment (bvSobolevExponent d) (actualMaxReal α (fun y=>|u y|))<⊤:=by
  let v:=hu.1.mk u
  have he:u=ᵐ[(volume:Measure (X d))]v:=hu.1.ae_eq_mk
  have hv:Integrable v volume:=hu.congr he
  have hm:Measurable v:=hu.1.stronglyMeasurable_mk.measurable
  obtain ⟨G,_,_⟩:=actual_W11_input_polar F hF.1 hF.2
  let G':=polarGradient_ae_congr G he
  obtain ⟨D,_⟩:=actualBV_absolute_polar_budget hv.locallyIntegrable G'
  let p:=bvSobolevExponent d
  have hp:1<p:=bvSobolevExponent_gt_one hd
  have hQ:qMoment p (fun y=>|v y|)<⊤:=(actual_BV_sobolev_moment_exact hd hv.abs (fun _=>abs_nonneg _) D).trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (bvSobolevConstant_finite d)) (ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hp).le D.finite.ne))
  have hEq:actualMaxReal α (fun y=>|u y|)=actualMaxReal α (fun y=>|v y|):=by
    unfold actualMaxReal
    funext x
    exact congrArg ENNReal.toReal (congrFun (posMax_ae_congr_all (he.fun_comp fun z=>ENNReal.ofReal |z|) α) x)
  rw [hEq]
  have hB:=actual_maximal_strong_rpow hm.abs hv.abs (fun _=>abs_nonneg _) hα hp
  have hQ': (∫⁻x,ENNReal.ofReal (|v x|^p))<⊤:=by
    simpa only [qMoment,abs_abs] using hQ
  change qMoment p (actualMaxReal α (fun y=>|v y|))<⊤
  unfold qMoment
  have h0(x:X d):0≤actualMaxReal α (fun y=>|v y|) x:=ENNReal.toReal_nonneg
  simp_rw [abs_of_nonneg (h0 _)]
  exact hB.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ')

theorem actual_W11_max_difference_finite (hd:2≤d){u v:X d→ℝ}{F H:X d→X d}
    (hu:Integrable u volume)(hv:Integrable v volume)(hF:WeakGradient u F)(hH:WeakGradient v H)
    {α β:ℝ}(hα:0≤α)(hβ:0≤β):
    qMoment (bvSobolevExponent d) (fun x=>actualMaxReal α (fun y=>|u y|) x-
      actualMaxReal β (fun y=>|v y|) x)<⊤:=by
  let p:=bvSobolevExponent d
  have hp:0<p:=zero_lt_one.trans (bvSobolevExponent_gt_one hd)
  have hU:=actual_W11_max_value_finite hd hu hF hα
  have hV:=actual_W11_max_value_finite hd hv hH hβ
  have hM:=qMoment_triangle hp (actualMaxReal_measurable hα (fun y=>|u y|)) (g:=fun x=>-actualMaxReal β (fun y=>|v y|) x)
  have hN:qMoment p (fun x=>-actualMaxReal β (fun y=>|v y|) x)=qMoment p (actualMaxReal β (fun y=>|v y|)):=by
    unfold qMoment;simp only [abs_neg]
  rw [hN] at hM
  exact hM.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
    (ENNReal.add_lt_top.mpr ⟨hU,hV⟩))
end
end R17

end

/-! ## R17.OriginalTheorems -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2400000

/-- The actual Theorem 1.2 in existence form: no output gradient,
regularity, or convergence premise is imported from the user. All output
gradients are constructed by the proved Theorem 1.1. -/
theorem original_theorem_1_2 (n:ℕ)(hd:2≤n+1)
    (u:X (n+1)→ℝ)(F:X (n+1)→X (n+1))(hu:Integrable u volume)(hF:WeakGradient u F)
    (α:ℝ)(hα:0<α)(αs:ℕ→ℝ)(hαs:∀j,0<αs j)(hαT:Tendsto αs atTop (𝓝 α))
    (us:ℕ→X (n+1)→ℝ)(Fs:ℕ→X (n+1)→X (n+1))
    (hus:∀j,Integrable (us j) volume)(hFs:∀j,WeakGradient (us j) (Fs j))
    (huT:Tendsto (fun j=>∫y,|us j y-u y|) atTop (𝓝 0))
    (hFT:Tendsto (fun j=>∫y,‖Fs j y-F y‖) atTop (𝓝 0)):
    let U:=actualMaxReal α (fun y=>|u y|)
    let Uj:=fun j=>actualMaxReal (αs j) (fun y=>|us j y|)
    LocallyIntegrable U volume ∧ (∀j,LocallyIntegrable (Uj j) volume) ∧
    ∃ H:X (n+1)→X (n+1),∃ Hj:ℕ→X (n+1)→X (n+1),
      WeakGradient U H ∧ (∀j,WeakGradient (Uj j) (Hj j)) ∧
      (∀j,qMoment (bvSobolevExponent (n+1)) (fun x=>Uj j x-U x)<⊤) ∧
      Tendsto (fun j=>actualLqNorm (bvSobolevExponent (n+1)) (fun x=>Uj j x-U x)+
        ∫x,‖Hj j x-H x‖) atTop (𝓝 0):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  have hn:1≤n:=by omega
  have hP(β:ℝ)(hβ:0<β)(v:X (n+1)→ℝ)(hv:Integrable v volume)
      (V:X (n+1)→X (n+1))(hV:WeakGradient v V):
      LocallyIntegrable (actualMaxReal β (fun y=>|v y|)) volume ∧
      ∃ W:X (n+1)→X (n+1),WeakGradient (actualMaxReal β (fun y=>|v y|)) W:=by
    obtain ⟨C,hC,H⟩:=actual_ball_W11_endpoint n hn β β hβ le_rfl
    obtain ⟨hl,W,hWi,_,hW⟩:=H β le_rfl le_rfl v hv V hV.1 hV.2
    exact ⟨hl,W,hWi,hW⟩
  obtain ⟨hl,H,hH⟩:=hP α hα u hu F hF
  have hPj(j:ℕ):LocallyIntegrable (actualMaxReal (αs j) (fun y=>|us j y|)) volume ∧
      ∃W:X (n+1)→X (n+1),WeakGradient (actualMaxReal (αs j) (fun y=>|us j y|)) W:=
    hP (αs j) (hαs j) (us j) (hus j) (Fs j) (hFs j)
  choose Hj hHj using (fun j=>(hPj j).2)
  exact ⟨hl,fun j=>(hPj j).1,H,Hj,hH,hHj,
    fun j=>actual_W11_max_difference_finite hd (hus j) hu (hFs j) hF (hαs j).le hα.le,
    actual_joint_W11 hd hu hF hα αs hαs hαT us Fs Hj hus hFs hl hH (fun j=>(hPj j).1) hHj huT hFT⟩

end
end R17

end
