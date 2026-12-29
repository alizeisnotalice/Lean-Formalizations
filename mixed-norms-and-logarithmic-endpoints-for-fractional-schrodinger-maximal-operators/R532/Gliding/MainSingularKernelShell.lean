module
public import R532.Gliding.MainSingularLogShell

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem mainSingularDensity_measurable (β:ℝ):Measurable (shortSmallLogDensity β):=by
  have H:Measurable (fun z:ℝ=>actualLogLevel 1 (1/z)):=
    (actualLogLevel_smooth 1).continuous.measurable.comp (measurable_const.div measurable_id)
  exact measurable_id.inv.mul (shortNonneg_rpow_measurable H (fun z=>(actualLogLevel_pos 1 _).le) _)

theorem mainSingular_kernel_lower {α s γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(hγ:0≤γ)
    {R:ℝ}(hR:0<R):
    ∃t:ℝ,|t|≤1 ∧ ∃r₀:ℝ,0<r₀ ∧ r₀≤R ∧ Real.exp 1≤1/r₀ ∧ ∃c>0,
      ∀r∈Ioc (0:ℝ) r₀,c*r^(-actualKernelKappa α s)/(actualLogLevel 1 (1/r))^γ≤‖actualFractionalKernel α s γ 0 0 t r‖:=by
  let D:=min R ((Real.exp 1)⁻¹)
  have hD:0<D:=lt_min hR (inv_pos.mpr (Real.exp_pos 1))
  have hInv:Real.exp 1≤1/D:=by
    have H:=one_div_le_one_div_of_le hD (min_le_right R ((Real.exp 1)⁻¹))
    simpa only [one_div,inv_inv] using H
  by_cases h:s<1/2
  · obtain ⟨c,hc,hL⟩:=shortStationary_positive_lower hα hα1 hs h hγ
    obtain ⟨A₀,hA₀⟩:=eventually_atTop.mp hL
    let A:=max 1 A₀
    have hA:1≤A:=le_max_left _ _
    have hA0:0<A:=zero_lt_one.trans_le hA
    let t:=A^(-α)
    let R':=min D (A^(-(2:ℝ)))
    have hR':0<R':=lt_min hD (Real.rpow_pos_of_pos hA0 _)
    refine ⟨t,?_,R',hR',(min_le_left _ _).trans (min_le_left _ _),hInv.trans (one_div_le_one_div_of_le hR' (min_le_left _ _)),c*A^(-α*shortTimeTheta α s),by positivity,?_⟩
    · unfold t
      rw [abs_of_pos (Real.rpow_pos_of_pos hA0 _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
    · intro r hr
      exact hA₀ A (le_max_right _ _) r hr.1 (hr.2.trans (min_le_right _ _))
  · obtain ⟨c,hc,r₁,hr₁,hL⟩:=shortZeroKernel_lower hα hα1 hs hs1 γ
    let R':=min D (r₁/2)
    have hR':0<R':=lt_min hD (by positivity)
    refine ⟨0,by norm_num,R',hR',(min_le_left _ _).trans (min_le_left _ _),hInv.trans (one_div_le_one_div_of_le hR' (min_le_left _ _)),c,hc,?_⟩
    have hθ:shortTimeTheta α s=0:=by unfold shortTimeTheta;rw [max_eq_right (by linarith [le_of_not_gt h]),zero_div]
    have hκ:actualKernelKappa α s=1-s:=by rw [shortTimeKernelKappa hα hα1,hθ,mul_zero,add_zero]
    intro r hr
    rw [hκ,show -(1-s)=s-1 by ring]
    exact hL r ⟨hr.1,hr.2.trans_lt ((min_le_right _ _).trans_lt (by linarith))⟩

theorem mainSingular_kernel_power {α s γ b c z:ℝ}(hb:0<b)(hc:0<c)(hz:0<z)(hκ:actualKernelKappa α s=1/b):
    (c*z^(-actualKernelKappa α s)/(actualLogLevel 1 (1/z))^γ)^b=c^b*shortSmallLogDensity (b*γ) z:=by
  have H:=shortNear_model_power (α:=α) (s:=s) (γ:=γ) (A:=1) zero_lt_one hz hb hκ
  simp only [Real.one_rpow,one_mul] at H
  rw [mul_div_assoc,Real.mul_rpow hc.le (div_nonneg (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg (actualLogLevel_pos 1 _).le _)),H]

/-- Genuine fixed time (depending only on the parameters and the output
neighborhood), with unbounded L^b mass on shells approaching the origin. -/
theorem mainSingular_kernel_shell_large {α s γ b:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hγ:0≤γ)(hb:0<b)(hβ:b*γ≤1)(hκ:actualKernelKappa α s=1/b){R:ℝ}(hR:0<R):
    ∃t:ℝ,|t|≤1 ∧ ∃r₀:ℝ,0<r₀ ∧ r₀≤R ∧
      ∀M:ℝ,0<M→∃r:ℝ,0<r ∧ r<r₀ ∧
        ENNReal.ofReal M≤∫⁻ z in Ioc r r₀,‖actualFractionalKernel α s γ 0 0 t z‖ₑ^b:=by
  obtain ⟨t,ht,r₀,hr₀,hrR,hN,c,hc,hLow⟩:=mainSingular_kernel_lower hα hα1 hs hs1 hγ hR
  refine ⟨t,ht,r₀,hr₀,hrR,?_⟩
  intro M hM
  have hcb:0<c^b:=Real.rpow_pos_of_pos hc _
  obtain ⟨r,hr,hr1,hD⟩:=mainSingularDensity_shell_large hβ hr₀ hN (M/c^b) (div_pos hM hcb)
  refine ⟨r,hr,hr1,?_⟩
  let μ:=volume.restrict (Ioc r r₀)
  calc
    _=ENNReal.ofReal (c^b)*ENNReal.ofReal (M/c^b):=by rw [←ENNReal.ofReal_mul hcb.le,mul_div_cancel₀];exact hcb.ne'
    _≤ENNReal.ofReal (c^b)*(∫⁻ z,ENNReal.ofReal (shortSmallLogDensity (b*γ) z) ∂μ):=mul_le_mul_of_nonneg_left hD (by positivity)
    _=(∫⁻ z,ENNReal.ofReal (c^b)*ENNReal.ofReal (shortSmallLogDensity (b*γ) z) ∂μ):=by
      have hMm:Measurable (fun z:ℝ=>ENNReal.ofReal (shortSmallLogDensity (b*γ) z)):=ENNReal.continuous_ofReal.measurable.comp (mainSingularDensity_measurable _)
      exact (lintegral_const_mul _ hMm).symm
    _≤_:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
      have hz0:=hr.trans hz.1
      have H:=Real.rpow_le_rpow (div_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hz0.le _)) (Real.rpow_nonneg (actualLogLevel_pos 1 _).le _))
        (hLow z ⟨hz0,hz.2⟩) hb.le
      rw [mainSingular_kernel_power hb hc hz0 hκ] at H
      rw [←ENNReal.ofReal_mul hcb.le,←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hb.le]
      exact ENNReal.ofReal_le_ofReal H

end
end R532
