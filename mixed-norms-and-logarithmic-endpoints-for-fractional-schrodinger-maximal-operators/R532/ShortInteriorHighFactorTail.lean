module
public import R532.ShortInteriorHighSlopeControl

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorHighFactor_one (δ γ A:ℝ):shortInteriorHighFactor δ γ A 1=1:=by
  unfold shortInteriorHighFactor
  rw [Real.one_rpow,mul_one,div_self (shortInteriorLog_pos A).ne',Real.one_rpow,mul_one]

theorem shortInteriorHighFactor_hasDeriv (δ γ A:ℝ){u:ℝ}(hu:0<u):
    HasDerivAt (shortInteriorHighFactor δ γ A) (deriv (shortInteriorHighFactor δ γ A) u) u:=
  (((shortInteriorHighFactor_smooth δ γ A).differentiableOn (by simp) u hu).differentiableAt
    (isOpen_Ioi.mem_nhds hu)).hasDerivAt

theorem shortInteriorHighFactor_antitone {δ γ A:ℝ}
    (hS:∀u≥1,shortInteriorHighSlope δ γ A u≤0):
    AntitoneOn (shortInteriorHighFactor δ γ A) (Ici 1):=by
  have hD(u:ℝ)(hu:1≤u):HasDerivAt (shortInteriorHighFactor δ γ A) (deriv (shortInteriorHighFactor δ γ A) u) u:=
    shortInteriorHighFactor_hasDeriv δ γ A (by linarith)
  apply antitoneOn_of_deriv_nonpos (convex_Ici (1:ℝ))
  · exact (shortInteriorHighFactor_smooth δ γ A).continuousOn.mono (fun u hu=>show 0<u from lt_of_lt_of_le zero_lt_one hu)
  · intro u hu
    rw [interior_Ici] at hu
    exact (hD u hu.le).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hu0:0<u:=zero_lt_one.trans (show 1<u from hu)
    have H:=shortInteriorHighFactor_deriv hu0 δ γ (A:=A)
    have H':u*deriv (shortInteriorHighFactor δ γ A) u≤0:=H.le.trans (mul_nonpos_of_nonneg_of_nonpos
      (shortInteriorHighFactor_pos hu0 δ γ).le (hS u hu.le))
    exact nonpos_of_mul_nonpos_right H' hu0 -- orientation corrected below

theorem shortInteriorHighFactor_decay {δ γ A:ℝ}(hδ:0<δ)
    (hS:∀u≥1,shortInteriorHighSlope δ γ A u≤ -δ/2):
    Tendsto (shortInteriorHighFactor δ γ A) atTop (𝓝 0):=by
  let f:=shortInteriorHighFactor δ γ A
  let g:=fun u:ℝ=>u^(δ/2)*f u
  have hG:ContDiffOn ℝ 1 g (Ioi 0):=
    ((contDiffOn_fun_id.rpow_const_of_ne (fun u hu=>(show 0<u from hu).ne')).mul
      ((shortInteriorHighFactor_smooth δ γ A).of_le (by simp)))
  have hM:AntitoneOn g (Ici 1):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact hG.continuousOn.mono (fun u hu=>show 0<u from lt_of_lt_of_le zero_lt_one hu)
    · intro u hu
      rw [interior_Ici] at hu
      have hu0:0<u:=zero_lt_one.trans (show 1<u from hu)
      exact ((hG.differentiableOn (by norm_num) u hu0).differentiableAt (isOpen_Ioi.mem_nhds hu0)).differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu0:0<u:=zero_lt_one.trans (show 1<u from hu)
      have Hd:=(((hasDerivAt_id u).rpow_const (p:=δ/2) (Or.inl hu0.ne')).mul (shortInteriorHighFactor_hasDeriv δ γ A hu0)).deriv
      change deriv g u=_ at Hd
      rw [Hd]
      simp only [id_eq,one_mul]
      have H:deriv f u=f u*shortInteriorHighSlope δ γ A u/u:=(eq_div_iff hu0.ne').2 (by rw [mul_comm];exact shortInteriorHighFactor_deriv hu0 δ γ)
      rw [H,show δ/2-1=δ/2+(-1) by ring,Real.rpow_add hu0,Real.rpow_neg_one]
      have hF:0≤f u:=(shortInteriorHighFactor_pos hu0 _ _).le
      calc
        _=(u^(δ/2)*f u/u)*(δ/2+shortInteriorHighSlope δ γ A u):=by ring
        _≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hS u hu.le])
  have hP:∀ᶠ u:ℝ in atTop,0≤f u ∧ f u≤u^(- (δ/2)):=by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    have hu0:0<u:=lt_of_lt_of_le zero_lt_one hu
    have H:=hM (show (1:ℝ)∈Ici 1 by simp) (show u∈Ici 1 from hu) hu
    have hG1:g 1=1:=by unfold g f;rw [Real.one_rpow,one_mul,shortInteriorHighFactor_one]
    rw [hG1] at H
    refine ⟨(shortInteriorHighFactor_pos hu0 _ _).le,?_⟩
    rw [Real.rpow_neg hu0.le,←one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hu0 _)).2
    exact (show f u*u^(δ/2)=g u by unfold g;ring).le.trans H
  exact squeeze_zero' (hP.mono fun _ h=>h.1) (hP.mono fun _ h=>h.2) (tendsto_rpow_neg_atTop (by positivity))

theorem shortInteriorHighFactor_critical_limit {A γ:ℝ}(hA:0<A)(hγ:0≤γ):
    Tendsto (shortInteriorHighFactor 0 γ A) atTop (𝓝 (if γ=0 then 1 else 0)):=by
  by_cases h:γ=0
  · subst γ
    have hE:shortInteriorHighFactor 0 0 A=fun _:ℝ=>1:=by funext; simp [shortInteriorHighFactor]
    rw [hE,if_pos rfl]
    exact tendsto_const_nhds
  · rw [if_neg h]
    have hγ0:0<γ:=lt_of_le_of_ne hγ (Ne.symm h)
    have hL:Tendsto (fun u=>shortInteriorLog (A*u)/shortInteriorLog A) atTop atTop:=
      ((actualLogLevel_atTop 1).comp (tendsto_id.const_mul_atTop hA)).atTop_div_const (shortInteriorLog_pos A)
    have H:=(tendsto_rpow_neg_atTop hγ0).comp hL
    unfold shortInteriorHighFactor
    simpa only [neg_zero,Real.rpow_zero,one_mul,Function.comp_def] using H

end
end R532
