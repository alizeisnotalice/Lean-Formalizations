module
public import R532.ShortInteriorHighFactorTail

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorHighLimit (δ γ:ℝ):ℝ:=if δ=0∧γ=0 then 1 else 0

theorem shortInteriorHighLimit_bounds (δ γ:ℝ):0≤shortInteriorHighLimit δ γ∧shortInteriorHighLimit δ γ≤1:=by
  unfold shortInteriorHighLimit
  split <;> norm_num

theorem shortInteriorHighFactor_tail_budget {δ γ:ℝ}(h:0<δ∨δ=0∧0≤γ):
    ∃C>0,∀ᶠ A:ℝ in atTop,1≤A ∧
      Tendsto (shortInteriorHighFactor δ γ A) atTop (𝓝 (shortInteriorHighLimit δ γ)) ∧
      Tendsto (fun u=>u*deriv (shortInteriorHighFactor δ γ A) u) atTop (𝓝 0) ∧
      (∀u≥1,0<shortInteriorHighFactor δ γ A u ∧ shortInteriorHighFactor δ γ A u≤1 ∧
        |deriv (shortInteriorHighFactor δ γ A) u|≤C/u ∧
        u*|deriv (deriv (shortInteriorHighFactor δ γ A)) u|≤C*|deriv (shortInteriorHighFactor δ γ A) u|) ∧
      IntegrableOn (deriv (shortInteriorHighFactor δ γ A)) (Ioi 1) ∧
      (∫u in Ioi 1,|deriv (shortInteriorHighFactor δ γ A) u|)≤1:=by
  obtain ⟨C,hC,hBound⟩:=shortInteriorHighSlope_control h
  refine ⟨2*C+1,by positivity,?_⟩
  filter_upwards [hBound] with A hA
  obtain ⟨hA,hS⟩:=hA
  have hA0:0<A:=by linarith
  let f:=shortInteriorHighFactor δ γ A
  let L:=shortInteriorHighSlope δ γ A
  have hMono:=shortInteriorHighFactor_antitone (fun u hu=>(hS u hu).1)
  have hfb:∀u≥1,0<f u∧f u≤1:=by
    intro u hu
    refine ⟨shortInteriorHighFactor_pos (by linarith) _ _,?_⟩
    have H:=hMono (show (1:ℝ)∈Ici 1 by simp) (show u∈Ici 1 from hu) hu
    rw [shortInteriorHighFactor_one] at H
    exact H
  have hD:∀u≥1,deriv f u≤0:=by
    intro u hu
    have hu0:0<u:=by linarith
    have H:=shortInteriorHighFactor_deriv hu0 δ γ (A:=A)
    exact nonpos_of_mul_nonpos_right (H.le.trans (mul_nonpos_of_nonneg_of_nonpos (hfb u hu).1.le (hS u hu).1)) hu0
  have hF: Tendsto f atTop (𝓝 (shortInteriorHighLimit δ γ)):=by
    rcases h with hd|⟨hδ,hγ⟩
    · have H:=shortInteriorHighFactor_decay hd (fun u hu=>(hS u hu).2.2.2 hd) (A:=A) (γ:=γ)
      simpa [shortInteriorHighLimit,hd.ne'] using H
    · subst δ
      simpa [shortInteriorHighLimit] using shortInteriorHighFactor_critical_limit hA0 hγ
  have hfd0:Tendsto (fun u=>u*deriv f u) atTop (𝓝 0):=by
    by_cases hCrit:δ=0∧γ=0
    · obtain ⟨rfl,rfl⟩:=hCrit
      have he:f=fun _:ℝ=>1:=by funext; simp [f,shortInteriorHighFactor]
      simp only [he,deriv_const,mul_zero,tendsto_const_nhds]
    · have hF0:Tendsto f atTop (𝓝 0):=by simpa [shortInteriorHighLimit,hCrit] using hF
      have hB:Tendsto (fun u=>C*f u) atTop (𝓝 0):=by simpa using hF0.const_mul C
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ hB
      filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
      rw [Real.norm_eq_abs,shortInteriorHighFactor_deriv (by linarith:0<u)]
      rw [abs_mul,abs_of_pos (hfb u hu).1]
      exact (mul_le_mul_of_nonneg_left (hS u hu).2.1 (hfb u hu).1.le).trans_eq (mul_comm _ _)
  have hD2:∀u≥1, |deriv f u|≤(2*C+1)/u ∧ u*|deriv (deriv f) u|≤(2*C+1)*|deriv f u|:=by
    intro u hu
    have hu0:0<u:=by linarith
    have hL:=hS u hu
    have hFpos:0<f u:=(hfb u hu).1
    have hAbs:u*|deriv f u|=f u*|L u|:=by
      have H:=congrArg abs (shortInteriorHighFactor_deriv hu0 δ γ (A:=A))
      change |u*deriv f u|=|f u*L u| at H
      simpa only [abs_mul,abs_of_pos hu0,abs_of_pos hFpos] using H
    refine ⟨(le_div_iff₀ hu0).2 ?_,?_⟩
    · rw [mul_comm,hAbs]
      nlinarith [mul_le_mul (hfb u hu).2 hL.2.1 (abs_nonneg _) zero_le_one]
    · have H:=congrArg abs (shortInteriorHighFactor_deriv2 hu0 δ γ (A:=A))
      rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos hFpos] at H
      have hB:|L u^2-L u+u*deriv L u|≤(2*C+1)*|L u|:=by
        refine (abs_add_le _ _).trans ?_
        refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
        rw [abs_pow,abs_mul,abs_of_pos hu0]
        have hSq:|L u|^2≤C*|L u|:=by nlinarith [mul_le_mul_of_nonneg_right hL.2.1 (abs_nonneg (L u))]
        have hUd:u*|deriv L u|≤C*|L u|:=hL.2.2.1
        linarith
      apply (le_of_mul_le_mul_left _ hu0)
      calc
        _=u^2*|deriv (deriv f) u|:=by ring
        _=f u*|L u^2-L u+u*deriv L u|:=H
        _≤f u*((2*C+1)*|L u|):=mul_le_mul_of_nonneg_left hB hFpos.le
        _=u*((2*C+1)*|deriv f u|):=by rw [←mul_left_comm (2*C+1) (f u),←hAbs];ring
  have hDeriv:∀u∈Ici 1,HasDerivAt f (deriv f u) u:=fun u hu=>shortInteriorHighFactor_hasDeriv _ _ _ (lt_of_lt_of_le zero_lt_one hu)
  have hInt:=integrableOn_Ioi_deriv_of_nonpos' hDeriv (fun u hu=>hD u (show 1<u from hu).le) hF
  have hIntegral:=integral_Ioi_of_hasDerivAt_of_nonpos' hDeriv (fun u hu=>hD u (show 1<u from hu).le) hF
  rw [show f 1=1 from shortInteriorHighFactor_one δ γ A] at hIntegral
  have hAbsInt:(∫u in Ioi 1,|deriv f u|)=1-shortInteriorHighLimit δ γ:=by
    calc
      _=∫u in Ioi 1,-deriv f u:=by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
        exact abs_of_nonpos (hD u (show 1<u from hu).le)
      _=_:=by rw [integral_neg,hIntegral];ring
  exact ⟨hA,hF,hfd0,fun u hu=>⟨(hfb u hu).1,(hfb u hu).2,(hD2 u hu).1,(hD2 u hu).2⟩,hInt, hAbsInt.le.trans (by linarith [(shortInteriorHighLimit_bounds δ γ).1])⟩

end
end R532
