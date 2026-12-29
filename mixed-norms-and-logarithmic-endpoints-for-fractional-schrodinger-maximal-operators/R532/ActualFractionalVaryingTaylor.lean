module
public import R532.ActualStationaryVarying
public import R532.ActualFractionalStationary

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFractional_stationary_lagrange (α:ℝ){x:ℝ}(hx:x≠0):
    ∃ y:ℝ,y∈uIoo 0 x ∧
      actualFractionalStationaryPhase α x-actualFractionalStationaryPhase α 0=
        deriv (deriv (actualFractionalStationaryPhase α)) y*x^2/2:=by
  let f:=actualFractionalStationaryPhase α
  have hf:ContDiff ℝ 2 f:=actualFractionalStationaryPhase_smooth α
  have hDiff:UniqueDiffOn ℝ (uIcc (0:ℝ) x):=uniqueDiffOn_uIcc (Ne.symm hx)
  obtain ⟨y,hy,hT⟩:=taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) (f:=f) (x₀:=0) (x:=x)
    (Ne.symm hx) hf.contDiffOn
  have h0:derivWithin f (uIcc 0 x) 0=0:=by
    rw [((hf.differentiable (by norm_num) 0).hasDerivAt.hasDerivWithinAt.derivWithin (hDiff 0 left_mem_uIcc))]
    exact actualFractionalStationaryPhase_first α
  have hP:taylorWithinEval f 1 (uIcc 0 x) 0 x=f 0:=by
    rw [show (1:ℕ)=0+1 by rfl,taylorWithinEval_succ,taylor_within_zero_eval,
      iteratedDerivWithin_one,h0]
    simp
  rw [hP] at hT
  refine ⟨y,hy,?_⟩
  change f x-f 0=_
  simpa [iteratedDeriv_succ,iteratedDeriv_one] using hT

/-- True varying-α local Taylor asymptotic, not a parameterwise use of a
pointwise stationary phase theorem. Lagrange's theorem supplies a genuine
intermediate point converging to zero. -/
theorem actualFractional_stationary_varying_phase {α₀:ℝ}(α:ℝ→ℝ)(hα:Tendsto α atTop (𝓝 α₀))
    (z:ℝ):
    Tendsto (fun L:ℝ=>L^2*(actualFractionalStationaryPhase (α L) (z/L)-
      actualFractionalStationaryPhase (α L) 0)) atTop (𝓝 (-(α₀*(1-α₀)/2)*z^2)):=by
  by_cases hz:z=0
  · subst z;simp
  have hY:∀ᶠL in atTop, ∃ y:ℝ,y∈uIoo 0 (z/L)∧
      actualFractionalStationaryPhase (α L) (z/L)-actualFractionalStationaryPhase (α L) 0=
        deriv (deriv (actualFractionalStationaryPhase (α L))) y*(z/L)^2/2:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    exact actualFractional_stationary_lagrange (α L) (div_ne_zero hz hL.ne')
  let P (L y:ℝ):Prop:=y∈uIoo 0 (z/L)∧
    actualFractionalStationaryPhase (α L) (z/L)-actualFractionalStationaryPhase (α L) 0=
      deriv (deriv (actualFractionalStationaryPhase (α L))) y*(z/L)^2/2
  let y:ℝ→ℝ:=fun L=>if h:∃ y,P L y then Classical.choose h else 0
  have hy:∀ᶠL in atTop,P L (y L):=by
    filter_upwards [hY] with L hL
    have H:∃ y,P L y:=hL
    change P L (if h:∃ y,P L y then Classical.choose h else 0)
    rw [dif_pos H]
    exact Classical.choose_spec H
  have hYlim:Tendsto y atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have H: Tendsto (fun L:ℝ=>|z/L|) atTop (𝓝 0):=by
      simpa only [Real.norm_eq_abs,abs_zero] using (actualStationary_scale_zero z).norm
    apply squeeze_zero' (Eventually.of_forall (fun L=>norm_nonneg _)) _ H
    filter_upwards [hy] with L hL
    have hh:(y L)∈uIoo 0 (z/L):=hL.1
    simp only [uIoo,mem_Ioo] at hh
    rw [Real.norm_eq_abs]
    have hl:-|z/L|≤min 0 (z/L):=le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)
    have hu:max 0 (z/L)≤|z/L|:=max_le (abs_nonneg _) (le_abs_self _)
    exact abs_le.mpr ⟨hl.trans hh.1.le,hh.2.le.trans hu⟩
  have h1:Tendsto (fun L:ℝ=>1+y L) atTop (𝓝 1):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add hYlim
  have ha2:Tendsto (fun L:ℝ=>α L-2) atTop (𝓝 (α₀-2)):=hα.sub_const 2
  have hR:Tendsto (fun L:ℝ=>(1+y L)^(α L-2)) atTop (𝓝 (1:ℝ)):=by
    simpa using h1.rpow ha2 (Or.inl one_ne_zero)
  have hA:Tendsto (fun L:ℝ=>α L*(α L-1)*(1+y L)^(α L-2)*z^2/2) atTop
      (𝓝 (α₀*(α₀-1)*z^2/2)):=by simpa only [mul_one] using (((hα.mul (hα.sub_const 1)).mul hR).mul_const (z^2)).div_const 2
  have hEq:α₀*(α₀-1)*z^2/2= -(α₀*(1-α₀)/2)*z^2:=by ring
  rw [hEq] at hA
  apply hA.congr'
  filter_upwards [hy,eventually_gt_atTop (0:ℝ),hYlim.eventually (Ioo_mem_nhds (show (-1/2:ℝ)<0 by norm_num) (show (0:ℝ)<1/2 by norm_num))] with L hL hL0 hYL
  have hYa:|y L|<1/2:=abs_lt.mpr ⟨by linarith [hYL.1],hYL.2⟩
  have H:=hL.2
  rw [actualFractionalStationaryPhase_second (α L) hYa] at H
  rw [H]
  field_simp [hL0.ne'] <;> ring

theorem actualFractional_stationary_varying_curvature {a b:ℝ}(ha:0<a)(hb:b<1)
    {α:ℝ}(hαa:a≤α)(hαb:α≤b){x:ℝ}(hx:x∈Icc (-1/4:ℝ) (1/4)):
    deriv (deriv (actualFractionalStationaryPhase α)) x≤ -(a*(1-b)*(5/4:ℝ)^(-2:ℝ)):=by
  have hA:0<α:=ha.trans_le hαa
  have hB:α<1:=hαb.trans_lt hb
  have hX:|x|<1/2:=abs_lt.mpr (by constructor <;> linarith [hx.1,hx.2])
  rw [actualFractionalStationaryPhase_second α hX]
  have h1:0<1+x:=by linarith [hx.1]
  have h2:1+x≤5/4:=by linarith [hx.2]
  have hPow:(5/4:ℝ)^(-2:ℝ)≤(1+x)^(α-2):=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos h1 h2 (by linarith))
  have hCoef:a*(1-b)≤α*(1-α):=mul_le_mul hαa (by linarith) (sub_nonneg.mpr hb.le) hA.le
  have H:=mul_le_mul hCoef hPow (Real.rpow_nonneg (by norm_num : (0:ℝ)≤5/4) _) (by positivity : 0≤α*(1-α))
  linarith only [H]

end
end R532
