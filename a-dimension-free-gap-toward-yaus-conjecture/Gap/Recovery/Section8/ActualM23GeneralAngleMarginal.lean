module
public import Gap.Recovery.Section8.ActualM23GeneralSources
public import Gap.Recovery.Section10.ActualCommonM21AngleMarginal
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval
set_option maxHeartbeats 2000000 in
theorem actual_M23_general_angle_marginal {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    {W:Amb n→ℝ}(hW:Measurable W){g:ℝ→Amb n→ℝ}(hg:Measurable (Function.uncurry g))
    {b t M:ℝ}(hb:0<b)(ht:0<t)(hM:0≤M)
    (hWB:∀ᵐx∂weighted ρ,W x∈Icc 0 M)
    (hgB:∀ᵐx∂weighted ρ,g t x∈Icc 0 M):
    (∫⁻x,ENNReal.ofReal (W x*commonM21AnnulusAngle (A:=A) (ρ:=ρ) g b t x)∂weighted ρ)=
      ∫⁻β in Ioc (b/2) b,ENNReal.ofReal (commonM21AngleKernel (A:=A) (ρ:=ρ) W g β t):=by
  let τ:=weighted ρ
  let f(x:Amb n):=min (max (W x) 0) M
  let v(u:ℝ)(x:Amb n):=min (max (g u x) 0) M
  have hf:Measurable f:=(hW.max measurable_const).min measurable_const
  have hv:Measurable (Function.uncurry v):=(hg.max measurable_const).min measurable_const
  have hfB:∀x,‖x‖=Real.sqrt n→f x∈Icc 0 M:=fun x _=>⟨le_min (le_max_right _ _) hM,min_le_right _ _⟩
  have hvB:∀x,‖x‖=Real.sqrt n→v t x∈Icc 0 M:=fun x _=>⟨le_min (le_max_right _ _) hM,min_le_right _ _⟩
  have hfe:W=ᵐ[τ]f:=hWB.mono fun x hx=>by unfold f;rw [max_eq_left hx.1,min_eq_left hx.2]
  have hve:g t=ᵐ[τ]v t:=hgB.mono fun x hx=>by unfold v;rw [max_eq_left hx.1,min_eq_left hx.2]
  have hq(x:Amb n):commonM21AnnulusAngle (A:=A) (ρ:=ρ) g b t x=commonM21AnnulusAngle (A:=A) (ρ:=ρ) v b t x:=by
    unfold commonM21AnnulusAngle
    apply integral_congr_ae
    apply ae_of_all
    intro β
    unfold commonM21AnglePoint
    exact integral_congr_ae (hve.mono fun y hy=>by dsimp only;rw [hy])
  have hL:(∫⁻x,ENNReal.ofReal (W x*commonM21AnnulusAngle (A:=A) (ρ:=ρ) g b t x)∂τ)=
      ∫⁻x,ENNReal.ofReal (f x*commonM21AnnulusAngle (A:=A) (ρ:=ρ) v b t x)∂τ:=
    lintegral_congr_ae (hfe.mono fun x hx=>by dsimp only;rw [hx,hq])
  rw [hL,actual_common_M21_angle_marginal hn pair hf hv hb ht hM hfB hvB]
  apply lintegral_congr
  intro β
  congr 1
  unfold commonM21AngleKernel
  apply integral_congr_ae
  filter_upwards [hfe] with x hx
  rw [hx]
  congr 1
  exact integral_congr_ae (hve.mono fun y hy=>by dsimp only;rw [hy])
end YauGap.Recovery
