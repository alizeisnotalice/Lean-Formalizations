module
public import Gap.Recovery.Section10.PhaseDyadicAnnulus
public import Gap.Recovery.AnnulusWeakConvergence
public import Gap.Recovery.WeakPrimitiveAnnularJet

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace

set_option maxHeartbeats 2000000 in
theorem phase_weighted_gradient_cost_continuous {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)(p:RoundDensityBounds ρ)
    {V:Amb n→ℝ}(hV:Measurable V){M:ℝ}(hM:0<M)(hVB:∀x,‖x‖=Real.sqrt n→V x∈Icc 0 M)
    {w:ℕ→Lp (Amb n) 2 (round n)}{u:Lp (Amb n) 2 (round n)}(hwu:Tendsto w atTop (𝓝 u)):
    Tendsto (fun m:ℕ=>∫⁻x,ENNReal.ofReal (V x*⟪A x (w m x),w m x⟫_ℝ)∂weighted ρ) atTop
      (𝓝 (∫⁻x,ENNReal.ofReal (V x*⟪A x (u x),u x⟫_ℝ)∂weighted ρ)):=by
  have hL:Tendsto (fun m=>∫x,‖w m x-u x‖^2∂round n) atTop (𝓝 0):=by
    have hN:= (hwu.sub (tendsto_const_nhds (x:=u))).norm.pow 2
    simp only [sub_self,norm_zero,zero_pow (by norm_num: (2:ℕ)≠0)] at hN
    have he(m:ℕ):(∫x,‖w m x-u x‖^2∂round n)=‖w m-u‖^2:=
      (lp_norm_sq_eq_of_ae _ _ (Lp.coeFn_sub (w m) u)).symm
    simpa only [he] using hN
  let τ:=weighted ρ
  let Q:Amb n→End n:=fun x=>(V x/M)•A x
  have hQ:AEStronglyMeasurable Q τ:=(hV.div_const M).aestronglyMeasurable.smul pair.2.1.continuous.aestronglyMeasurable
  have hQn:∀ᵐx∂τ,‖Q x‖≤1:=by
    filter_upwards [pair.2.2.1.2.1] with x hx
    rw [show Q x=(V x/M)•A x from rfl,norm_smul,Real.norm_of_nonneg (div_nonneg (hVB x hx).1 hM.le)]
    exact (mul_le_mul_of_nonneg_left (Smoothing.admissible_norm_le (pair.2.2.2 x hx).2.1)
      (div_nonneg (hVB x hx).1 hM.le)).trans (by rw [mul_one];exact (div_le_one hM).mpr (hVB x hx).2)
  have hm m:MemLp (w m) 2 τ:=(Lp.memLp (w m)).of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hu:MemLp u 2 τ:=(Lp.memLp u).of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hWt:=sq_integral_tendsto_weighted p (fun m=>Lp.memLp (w m)) (Lp.memLp u) hL
  have hLim:=tendsto_boundedOperator_quadratic hQ hQn hm hu hWt
  have hInt (F:Amb n→Amb n)(hF:MemLp F 2 τ):
      Integrable (fun x=>V x*⟪A x (F x),F x⟫_ℝ) τ:=by
    have hi:= (abs_integral_boundedOperator_inner_le hQ hQn hF hF).1
    have hEq:(fun x=>V x*⟪A x (F x),F x⟫_ℝ)=fun x=>M*⟪Q x (F x),F x⟫_ℝ:=by
      funext x
      unfold Q
      change V x*⟪A x (F x),F x⟫_ℝ = M*⟪(V x/M)•A x (F x),F x⟫_ℝ
      rw [real_inner_smul_left]
      field_simp [hM.ne']
    rw [hEq]
    exact hi.const_mul M
  have hPos(F:Amb n→Amb n):0≤ᵐ[τ] fun x=>V x*⟪A x (F x),F x⟫_ℝ:=by
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with x hx hp
    exact mul_nonneg (hVB x hx).1 (hp.2.2.1 _)
  have hEq(F:Amb n→Amb n)(hF:MemLp F 2 τ):
      (∫⁻x,ENNReal.ofReal (V x*⟪A x (F x),F x⟫_ℝ)∂τ)=
        ENNReal.ofReal (M*(∫x,⟪Q x (F x),F x⟫_ℝ∂τ)):=by
    rw [←ofReal_integral_eq_lintegral_ofReal (hInt F hF) (hPos F),←integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by
      change V x*⟪A x (F x),F x⟫_ℝ =M*⟪(V x/M)•A x (F x),F x⟫_ℝ
      rw [real_inner_smul_left]
      field_simp [hM.ne']
  have he(m:ℕ): (∫⁻x,ENNReal.ofReal (V x*⟪A x (w m x),w m x⟫_ℝ)∂τ)=ENNReal.ofReal (M*(∫x,⟪Q x (w m x),w m x⟫_ℝ∂τ)):=hEq (w m) (hm m)
  have hF: (fun m=>∫⁻x,ENNReal.ofReal (V x*⟪A x (w m x),w m x⟫_ℝ)∂τ) = fun m=>ENNReal.ofReal (M*(∫x,⟪Q x (w m x),w m x⟫_ℝ∂τ)):=funext he
  change Tendsto (fun m=>∫⁻x,ENNReal.ofReal (V x*⟪A x (w m x),w m x⟫_ℝ)∂τ) atTop (𝓝 (∫⁻x,ENNReal.ofReal (V x*⟪A x (u x),u x⟫_ℝ)∂τ))
  rw [hF,hEq u hu]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hLim.const_mul M)
end YauGap.Recovery
