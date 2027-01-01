module
public import Gap.Recovery.Section10.ActualPhaseP32BaseStress
public import Gap.Recovery.RoundPrimitiveRegularization
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}


theorem phaseScaledGraph_value_bound {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
    {h t:ℝ}(ht:0≤h*t)(i:ℕ):
    ∀ᵐ x∂round (I k).dim,|roundH2Value (phaseScaledGraph (P:=P) hφ hφB h i t) x|≤
      (r.s k)⁻¹*((h*t)*(p k).upper):=by
  let n:=(I k).dim
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let U:Amb n→ℝ:=fun x=>(I k).ρ x*phaseOscillating (P:=P) φ i t x
  let F:RoundL2 n:=(selected_phase_oscillating_source_memLp (P:=P) hφ hφB i t).toLp U
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let x₀:Amb n:=Real.sqrt n • e 0
  have hx₀:‖x₀‖=Real.sqrt n:=by
    unfold x₀
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),e.orthonormal.norm_eq_one,mul_one]
  have hM:0≤(p k).upper:=(p k).lower_pos.le.trans (((p k).lower_le _ hx₀).trans ((p k).le_upper _ hx₀))
  have hF:∀ᵐx∂round n,|F x|≤(p k).upper:=by
    filter_upwards [(selected_phase_oscillating_source_memLp (P:=P) hφ hφB i t).coeFn_toLp,round_support n] with x hX hx
    change F x=U x at hX
    rw [hX]
    unfold U
    rw [abs_mul,abs_of_nonneg ((I k).pair.2.2.2 x hx).1.le]
    exact (mul_le_mul ((p k).le_upper x hx) (phaseOscillating_bound (P:=P) hφB i t x)
      (abs_nonneg _) hM).trans_eq (mul_one _)
  have hRep:roundHeatL2Primitive hn ht F=ᵐ[round n] fun x=>∫v in 0..h*t,heatApply (Heat.kernel n) v F x:=
    roundHeatOperator_intervalIntegrable_ae hn (actual_heat_kernel hn) (actual_roundHeat_jointContinuous hn) F hM hF le_rfl ht
  have he:roundH2Value (phaseScaledGraph (P:=P) hφ hφB h i t)=(r.s k)⁻¹ • roundHeatL2Primitive hn ht F:=
    (phaseScaledGraph_eq (P:=P) hφ hφB ht i).1
  rw [he]
  filter_upwards [Lp.coeFn_smul ((r.s k)⁻¹) (roundHeatL2Primitive hn ht F),hRep,round_support n,hF] with x hx he hS hFx
  rw [hx,Pi.smul_apply,he,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (r.scale_pos k).le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (r.scale_pos k).le)
  rw [←Real.norm_eq_abs]
  have hBound:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=h*t) (C:=(p k).upper)
    (f:=fun v=>heatApply (Heat.kernel n) v F x) (fun v hv=>by
      rw [uIoc_of_le ht] at hv
      rw [Real.norm_eq_abs]
      exact round_heatKernel_apply_abs_le_ae (actual_heat_kernel hn) F _ hF hv.1 hS)
  exact hBound.trans_eq (by rw [sub_zero,abs_of_nonneg ht,mul_comm])
end YauGap.Recovery
