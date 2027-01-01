module
public import R587.ActualRankTwoSpectralCutoffs
@[expose] public section
noncomputable section
namespace R587
open scoped InnerProductSpace Topology
open Filter Set MeasureTheory

theorem radialCutIndicator_sq (c x:ℝ):radialCutIndicator c x^2=radialCutIndicator c x:=by
  unfold radialCutIndicator
  split <;> norm_num

theorem radialCutoff_defect_sq (c:ℝ):
    Tendsto (fun n:ℕ=>∫ x:gppwSpectrumInterval,
      ((radialCutoff c n x)^2-radialCutoff c n x)^2 ∂gppwKestenMeasure) atTop (𝓝 0):=by
  have H:=tendsto_integral_of_dominated_convergence (μ:=gppwKestenMeasure)
    (F:=fun n (x:gppwSpectrumInterval)=>((radialCutoff c n x)^2-radialCutoff c n x)^2)
    (f:=fun _=>0) (fun _=>1)
    (fun n=>((((radialCutoff_cont c n).comp continuous_subtypeVal).pow 2).sub
      ((radialCutoff_cont c n).comp continuous_subtypeVal) |>.pow 2).measurable.aestronglyMeasurable)
    (integrable_const _)
    (fun n=>Eventually.of_forall (fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hx:=radialCutoff_range c n x
      have h₁:radialCutoff c n x^2≤radialCutoff c n x:=by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
      have h₂:-(1:ℝ)≤radialCutoff c n x^2-radialCutoff c n x:=by nlinarith [sq_nonneg (radialCutoff c n x),hx.2]
      nlinarith [mul_nonneg (by linarith : 0≤1+((radialCutoff c n x)^2-radialCutoff c n x))
        (by linarith : 0≤1-((radialCutoff c n x)^2-radialCutoff c n x))]))
    (Eventually.of_forall (fun x=>by
      have h:=radialCutoff_tendsto c x
      simpa [radialCutIndicator_sq] using ((h.pow 2).sub h).pow 2))
  simpa using H

theorem radialCutoff_trace_limit (c:ℝ):
    Tendsto (fun n:ℕ=>(groupVectorTrace (radialCutoffOp c n)).re) atTop
      (𝓝 (∫ x:gppwSpectrumInterval,radialCutIndicator c x ∂gppwKestenMeasure)):=by
  simp_rw [radialCutoffOp,gppw_trace_from_moments gppwKestenMeasure gppwKesten_moments]
  exact tendsto_integral_of_dominated_convergence (fun _=>1)
    (fun n=>(radialCutoffMap c n).continuous.measurable.aestronglyMeasurable)
    (integrable_const _)
    (fun n=>Eventually.of_forall (fun x=>by
      change ‖radialCutoff c n x‖≤1
      rw [Real.norm_eq_abs,abs_of_nonneg (radialCutoff_range c n x).1]
      exact (radialCutoff_range c n x).2))
    (Eventually.of_forall (fun x=>radialCutoff_tendsto c x))

/-- Actual spectral projection in the rank-two group von Neumann
algebra, constructed by strong convergence of bounded continuous
spectral operators. Its trace is the precise cutoff mass. -/
theorem exists_radialSpectralProjection (c:ℝ):
    ∃Q:GPPWOp,Q∈groupVN FreeRankTwo ∧ IsSelfAdjoint Q ∧ Q*Q=Q ∧ ‖Q‖≤1 ∧
      (∀x,Tendsto (fun n=>radialCutoffOp c n x) atTop (𝓝 (Q x))) ∧
      (groupVectorTrace Q).re=∫ x:gppwSpectrumInterval,radialCutIndicator c x ∂gppwKestenMeasure:=by
  obtain ⟨v,hv⟩:=cauchySeq_tendsto_of_complete (radialCutoff_column_cauchy c)
  obtain ⟨Q,hQ,hQnorm,hstrong,hcol⟩:=exists_strongColumn_limit (radialCutoffOp c)
    (radialCutoffOp_mem c) 1 (by norm_num) (radialCutoffOp_norm c) v hv
  have hself:IsSelfAdjoint Q:=by
    unfold IsSelfAdjoint
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    have h₁:Tendsto (fun n=>⟪radialCutoffOp c n y,x⟫_ℂ) atTop (𝓝 ⟪Q y,x⟫_ℂ):=
      (hstrong y).inner tendsto_const_nhds
    have h₂:Tendsto (fun n=>⟪y,radialCutoffOp c n x⟫_ℂ) atTop (𝓝 ⟪y,Q x⟫_ℂ):=
      tendsto_const_nhds.inner (hstrong x)
    have he:∀n,⟪radialCutoffOp c n y,x⟫_ℂ=⟪y,radialCutoffOp c n x⟫_ℂ:=by
      intro n
      rw [←ContinuousLinearMap.adjoint_inner_right]
      rw [show ContinuousLinearMap.adjoint (radialCutoffOp c n)=radialCutoffOp c n from radialCutoffOp_selfadjoint c n]
    simp_rw [he] at h₁
    change ⟪y,ContinuousLinearMap.adjoint Q x⟫_ℂ=⟪y,Q x⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact tendsto_nhds_unique h₁ h₂
  have hmult:Tendsto (fun n=>(radialCutoffOp c n * radialCutoffOp c n) deltaIdentity) atTop (𝓝 ((Q*Q) deltaIdentity)):=
    actual_strong_mul atTop _ _ Q Q (show (0:ℝ)≤1 by norm_num) (Eventually.of_forall (radialCutoffOp_norm c)) hstrong hstrong deltaIdentity
  have hdef:=hmult.sub (hstrong deltaIdentity)
  have hz:Tendsto (fun n=>‖(radialCutoffOp c n * radialCutoffOp c n) deltaIdentity-radialCutoffOp c n deltaIdentity‖^2) atTop (𝓝 0):=by
    have he (n:ℕ):‖(radialCutoffOp c n * radialCutoffOp c n) deltaIdentity-radialCutoffOp c n deltaIdentity‖^2=
        ∫ x:gppwSpectrumInterval,((radialCutoff c n x)^2-radialCutoff c n x)^2 ∂gppwKestenMeasure:=by
      change ‖(gppwCFC (radialCutoffMap c n)*gppwCFC (radialCutoffMap c n)) deltaIdentity-
        gppwCFC (radialCutoffMap c n) deltaIdentity‖^2=_
      rw [←map_mul,rankTwo_CFC_difference_sq]
      simp [radialCutoffMap,pow_two]
    simpa only [he] using radialCutoff_defect_sq c
  have H:=tendsto_nhds_unique (hdef.norm.pow 2) hz
  have H0: (Q*Q-Q) deltaIdentity=0:=by
    apply norm_eq_zero.mp
    change ‖(Q*Q) deltaIdentity-Q deltaIdentity‖=0
    nlinarith [norm_nonneg ((Q*Q) deltaIdentity-Q deltaIdentity)]
  have hid:Q*Q=Q:=by
    apply sub_eq_zero.mp
    apply groupVN_faithful (Q*Q-Q) (sub_mem (mul_mem hQ hQ) hQ)
    rw [groupVectorTrace_star_mul,H0]
    simp
  have htrace:Tendsto (fun n=>(groupVectorTrace (radialCutoffOp c n)).re) atTop (𝓝 (groupVectorTrace Q).re):=by
    unfold groupVectorTrace
    exact Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner (hstrong deltaIdentity))
  exact ⟨Q,hQ,hself,hid,hQnorm,hstrong,tendsto_nhds_unique htrace (radialCutoff_trace_limit c)⟩

end R587
