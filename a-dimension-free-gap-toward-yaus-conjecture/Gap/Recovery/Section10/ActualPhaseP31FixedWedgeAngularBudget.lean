module
public import Gap.Recovery.Section10.ActualPhaseP31WedgeAngularBudget
public import Gap.Recovery.ActualPhaseP31CommonProfile
public import Gap.Core.Comparison.CommonWedge
public import Gap.Recovery.Section10.PhaseWedgeJoint
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}{p:∀k,RoundDensityBounds (I k).ρ}
  {L:NNReal}{Nmin:ℕ→ℕ}{j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

set_option maxHeartbeats 2400000 in
theorem phase_P31_fixed_wedge_budget (hK:0<K)(hj:j∈Finset.Icc 2 J)
    (W:ℕ→Amb (I k).dim→ℝ)(hW:∀i∈P.indices,Charge (W i))
    (hWL:∀i∈P.indices,W i=ᵐ[weighted (I k).ρ](P.Q i).weight)
    (hLaw:∀i∈P.indices,raw ((I k).ρ*W i)=(P.Q i).law)
    (Bwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
    (Y:ℕ→Amb (I k).dim→Amb (I k).dim)(hY:∀i∈P.indices,Measurable (Y i))
    (hTan:∀i∈P.indices,∀ᵐx∂round (I k).dim,⟪Y i x,x⟫_ℝ=0)
    {K₀ K₁:ℝ}(hK₀:0≤K₀)(hK₁:0≤K₁)
    (hProj:∀β∈Ioc (0:ℝ) 1,recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (directionCost (zero_lt_two.trans_le (I k).dim_ge) (β*t) (I k).ρ (I k).A (W i*actualPhaseCenterBump (P.Q i) t) x (Y i x))∂round (I k).dim)≤ENNReal.ofReal K₀)
    (hGrad:ENNReal.ofReal (r.s k)*(∑i∈P.indices,P.list.weight i*(∫⁻x,ENNReal.ofReal (‖Y i x‖^2)∂round (I k).dim))≤ENNReal.ofReal K₁):
    ∀β∈Ioc (0:ℝ) 1,recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (wedgeDensity (I k).dim (β*t) (I k).ρ (I k).A (P.sec10Psi i t) x (Y i x))∂round (I k).dim)≤
      ENNReal.ofReal ((2*K₀+3072*restrictedCoeff 1 64*residence (1/256) 64*K₁)/(c j*(3/16:ℝ)^4)):=by
  let n:=(I k).dim
  let s:=r.s k
  let d:=c j*(3/16:ℝ)^4
  let R:=3072*restrictedCoeff 1 64*residence (1/256) 64
  have hd:0<d:=mul_pos (hc j) (by norm_num)
  have hs:0<s:=r.scale_pos k
  have hRes:=residence_nonneg (by norm_num:0<(1/256:ℝ)) (by norm_num:(1/256:ℝ)≤64)
  have hR:0≤R:=by unfold R restrictedCoeff;positivity
  intro β hβ
  let A i:=spatial (round n) T (fun t x=>wedgeDensity n (β*t) (I k).ρ (I k).A (W i*actualPhaseCenterBump (P.Q i) t) x (Y i x))
  let B i:=spatial (round n) T (fun t x=>directionCost (zero_lt_two.trans_le (I k).dim_ge) (β*t) (I k).ρ (I k).A (W i*actualPhaseCenterBump (P.Q i) t) x (Y i x))
  let G i:=∫⁻x,ENNReal.ofReal (‖Y i x‖^2)∂round n
  let Z i:=spatial (round n) T (fun t x=>wedgeDensity n (β*t) (I k).ρ (I k).A (P.sec10Psi i t) x (Y i x))
  have hA(i:ℕ)(hi:i∈P.indices):A i≤2*B i+ENNReal.ofReal (R*s)*G i:=
    by
      have he:=fixed_wedge (P.Q i) (actualPhaseCenterBump_mask (P.Q i) (Bwide i hi)) hβ (hW i hi) (hLaw i hi) (hY i hi) (hTan i hi)
      refine he.trans (add_le_add le_rfl (mul_le_mul' ?_ le_rfl))
      apply ENNReal.ofReal_le_ofReal
      unfold errorProfile R
      have hr:β^gainExponent≤1:=Real.rpow_le_one hβ.1.le hβ.2 (by unfold gainExponent;norm_num)
      have hC:0≤3072*restrictedCoeff 1 64*s:=by unfold restrictedCoeff;positivity
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hr) hRes).trans_eq (by ring)
  have hZ(i:ℕ)(hi:i∈P.indices):Z i≤ENNReal.ofReal d⁻¹*A i:=by
    unfold Z A spatial
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [Comparison.ae_time T] with t ht
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [round_support n] with x hx
    have he:=phase_P31_psi_wedge_dom P hK hj i hi (hW i hi) (hWL i hi) t (mul_pos hβ.1 ht.1) x hx (Y i x)
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hd.le)).trans' (by rw [←mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]))
  unfold recoveryBracket
  refine (Finset.sum_le_sum fun i hi=>mul_le_mul' le_rfl ((hZ i hi).trans (mul_le_mul' le_rfl (hA i hi)))).trans ?_
  have hE:(∑i∈P.indices,P.list.weight i*(ENNReal.ofReal d⁻¹*(2*B i+ENNReal.ofReal (R*s)*G i)))=
    ENNReal.ofReal d⁻¹*(2*(∑i∈P.indices,P.list.weight i*B i)+ENNReal.ofReal R*(ENNReal.ofReal s*(∑i∈P.indices,P.list.weight i*G i))):=by
    rw [ENNReal.ofReal_mul hR]
    simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hE]
  refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (hProj β hβ)) (mul_le_mul' le_rfl hGrad))).trans_eq ?_
  rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_mul hR,←ENNReal.ofReal_add (by positivity) (mul_nonneg hR hK₁),←ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
  congr 1;unfold R d;ring
end YauGap.Recovery
