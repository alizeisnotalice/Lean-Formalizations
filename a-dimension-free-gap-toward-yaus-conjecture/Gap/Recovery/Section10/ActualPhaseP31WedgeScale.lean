module
public import Gap.Recovery.Section10.ActualPhaseP31WedgeLimit
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

theorem phase_bracket_spatial_const_mul {n:ℕ}(indices:Finset ℕ)(weight:ℕ→ℝ≥0∞)(T:ℝ)(μ:Measure (Amb n))
    {a:ℝ≥0∞}(ha:a≠⊤)(U:ℕ→ℝ→Amb n→ℝ≥0∞):
    recoveryBracket indices weight T (fun i t=>∫⁻x,a*U i t x∂μ)=
    a*recoveryBracket indices weight T (fun i t=>∫⁻x,U i t x∂μ):=by
  unfold recoveryBracket
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [lintegral_const_mul' _ _ ha]
  ac_rfl

set_option maxHeartbeats 1000000 in
theorem phase_P31_wedge_scale {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)(h:ℝ)
    (Y:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim):
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (r.s k*‖bivector (Y i t x) (roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t) x)‖^2)∂round (I k).dim)=
    ENNReal.ofReal ((r.s k)⁻¹)*recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (‖bivector (Y i t x) (roundH2Gradient (phaseUnscaledGraph (P:=P) hφ hφB h i t) x)‖^2)∂round (I k).dim):=by
  let s:=r.s k
  have hs:0<s:=r.scale_pos k
  let U i t:=roundH2Gradient (phaseUnscaledGraph (P:=P) hφ hφB h i t)
  let F i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t)
  rw [←phase_bracket_spatial_const_mul _ _ _ _ ENNReal.ofReal_ne_top]
  unfold recoveryBracket
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr
  intro t
  apply lintegral_congr_ae
  have hCoe:F i t=s⁻¹ • U i t:=by unfold F phaseScaledGraph;rw [map_smul]
  have he:F i t=ᵐ[round (I k).dim] fun x=>s⁻¹ • U i t x:=by
    rw [hCoe];exact Lp.coeFn_smul _ _
  filter_upwards [he] with x hx
  change ENNReal.ofReal (s*‖bivector (Y i t x) (F i t x)‖^2)=ENNReal.ofReal s⁻¹*ENNReal.ofReal (‖bivector (Y i t x) (U i t x)‖^2)
  rw [hx,←ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
  congr 1
  simp_rw [bivector_norm_sq_gram,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le),real_inner_smul_right]
  field_simp [hs.ne']
end YauGap.Recovery
