module
public import Gap.Recovery.ActualAnnulusWeakClosed
public import Gap.Recovery.ActualPhaseBorelAngularDomination
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 2500000

/-- The original normalized angular average in M40 is dominated by
the same uniform real angular row bound, not a separately selected
short time. -/
theorem phase_annular_average_le {l s K:ℝ}(hl:0<l)(hs:0<s)(hK:0≤K)
    (f:ℝ→ℝ)(hf:∀t∈Ioc (l/2) l,0≤f t∧s⁻¹*f t≤K):
    (2/(s*l))*(∫t in l/2..l,f t)≤K:=by
  have hll:l/2≤l:=by linarith only [hl]
  rw [intervalIntegral.integral_of_le hll]
  let μ:=volume.restrict (Ioc (l/2) l)
  have hC:Integrable (fun _:ℝ=>s*K) μ:=integrable_const _
  have hAE:∀ᵐt∂μ,t∈Ioc (l/2) l:=ae_restrict_mem measurableSet_Ioc
  have hi:(∫t,f t∂μ)≤∫_t,s*K∂μ:=integral_mono_of_nonneg
    (hAE.mono fun t ht=>(hf t ht).1) hC (hAE.mono fun t ht=>by
      have h: s*(s⁻¹*f t)≤s*K:=mul_le_mul_of_nonneg_left (hf t ht).2 hs.le
      rwa [←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul] at h)
  have hd:(∫_t,s*K∂μ)=((l/2)*(s*K)):=by
    rw [integral_const]
    unfold μ
    simp only [MeasureTheory.Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hll),smul_eq_mul]
    ring
  rw [hd] at hi
  exact (mul_le_mul_of_nonneg_left hi (by positivity:0≤2/(s*l))).trans_eq (by field_simp [hs.ne',hl.ne'])

theorem phase_positive_angular_nonneg {n:ℕ}(hn:0<n){ρ V:Amb n→ℝ}{A:Amb n→End n}
    (pair:SmoothPair ρ A)(hV:∀x,‖x‖=Real.sqrt n→0≤V x){t:ℝ}:
    0≤RoundNormal.angularI n hn ρ A t (V∘radial n) (V∘radial n):=by
  unfold RoundNormal.angularI
  apply integral_nonneg
  intro q
  exact mul_nonneg (mul_nonneg (hV _ (norm_radial q.1)) (hV _ (norm_radial _)))
    (round_rotationTangentAngle_nonneg hn pair q)

end YauGap.Recovery
