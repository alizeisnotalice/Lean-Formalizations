module
public import Gap.Recovery.ActualPhaseP31IntegratedScalar
public import Gap.Geometry.CommonScalarPrimitiveEnergy
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

set_option maxHeartbeats 2000000 in
theorem actual_P31_common_integrated_scalar_budget
    (W:ActualP31CommonJet B f)(W₀:Amb n→ℝ)(hW:Charge W₀)(hWL:W₀=ᵐ[weighted ρ]X.weight)
    (hLaw:raw (ρ*W₀)=X.law)
    (hf:Measurable f)(hF:∀x,|f x|≤1)(hSupp:∀x∉Icc c C,f x=0)
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1):
    let U:=∫t,actualP31CommonGraph W h t∂logTime T
    let D:=massConstant C*residence c C
    (∀ᵐx∂round n,roundH2Value U x∈Icc 0 (D*h^gainExponent))∧
    s*‖roundH2Gradient U‖^2≤D*commonBandLength c C*h^gainExponent*(X.law univ).toReal:=by
  intro U D
  let g(t:ℝ)(x:Amb n):=W₀ x*(f (X.scale t x/s))^2
  have hg:Measurable (Function.uncurry g):=
    (hW.meas.comp measurable_snd).mul ((hf.comp ((X.scale_joint_measurable B.hs.le).div_const s)).pow_const 2)
  have hPos:∀t∈Ioc 0 T,∀x,‖x‖=Real.sqrt n→0≤g t x:=by
    intro t ht x hx
    exact mul_nonneg (hW.pos x hx) (sq_nonneg _)
  have hLe:∀t∈Ioc 0 T,∀x,‖x‖=Real.sqrt n→g t x≤(centralBand c C s X.scale t).indicator W₀ x:=by
    intro t ht x hx
    by_cases hb:x∈centralBand c C s X.scale t
    · rw [indicator_of_mem hb]
      exact mul_le_of_le_one_right (hW.pos x hx)
        (by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF (X.scale t x/s)) 2)
    · rw [indicator_of_notMem hb]
      have hv:X.scale t x/s∉Icc c C:=by
        intro hv
        exact hb ⟨(le_div_iff₀ B.hs).mp hv.1,(div_le_iff₀ B.hs).mp hv.2⟩
      simp [g,hSupp _ hv]
  have he(t:ℝ)(ht:t∈Ioc 0 T):W.val t=ᵐ[weighted ρ]g t:=by
    filter_upwards [W.val_eq t ht,hWL] with x hx hX
    rw [hx]
    change X.weight x*(f (X.scale t x/s))^2=W₀ x*(f (X.scale t x/s))^2
    rw [hX]
  have hEq:commonScalarHeatPrimitive n (weighted ρ) W.val h T=
      commonScalarHeatPrimitive n (weighted ρ) g h T:=by
    funext x
    unfold commonScalarHeatPrimitive
    apply integral_congr_ae
    filter_upwards [ae_time T] with t ht
    unfold Transport.integrateHeat
    congr 1
    funext v
    apply integral_congr_ae
    filter_upwards [he t ht] with y hy
    rw [hy]
  obtain ⟨hBound,z,hz,hEn⟩:=common_scalar_primitive_energy X B hh hW hLaw hg hPos hLe
  have hRead:=actual_P31_integrated_graph_value B hF W hh hT
  rw [hEq] at hRead
  have hU:roundH2Value U=roundH2Value z:=Lp.ext (hRead.trans hz.symm)
  have hUz:U=z:=roundH2Value_injective hn hU
  refine ⟨?_,?_⟩
  · filter_upwards [hRead,round_support n] with x hx hxs
    rw [hx]
    exact hBound x hxs
  · rw [hUz]
    exact hEn
end YauGap.Recovery
