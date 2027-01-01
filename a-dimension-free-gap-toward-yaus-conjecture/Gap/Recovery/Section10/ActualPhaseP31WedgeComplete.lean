module
public import Gap.Recovery.Section10.ActualPhaseP31WedgeScale
public import Gap.Recovery.Section10.ActualPhaseP31FiniteWedgeSplit
public import Gap.Recovery.Section10.ActualPhaseP29NormalFinite
public import Gap.Recovery.Section10.PhaseNormCostBracketGeometric
public import Gap.Angular.ActualAngleComparison
public import Gap.Recovery.Section10.PhaseWedgeTensorMeas
public import Gap.Recovery.Section10.ActualPhaseOscillatingJet
public import Gap.Recovery.Section10.ActualPhaseP29NormalRow
public import Gap.Recovery.ActualPhaseP31AnnulusWedge
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
set_option maxHeartbeats 3000000 in
theorem actual_P31_wedge_from_projection_transport (j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ D≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(L:NNReal)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}(hJ:j≤J)
      (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (hTU:∀i∈P.indices,2*T≤(P.Q i).U)
      (hSmall:((16:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)*T^48≤1)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)
      {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)
      (Y:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(hY:∀i∈P.indices,Measurable (Function.uncurry (Y i)))
      (hTan:∀i∈P.indices,∀ᵐt∂logTime T,∀ᵐx∂round (I k).dim,⟪Y i t x,x⟫_ℝ=0)
      {h:ℝ}(hh:h∈Ioc (0:ℝ) 1){M H:ℝ}(hM:0≤M)(hH:0≤H)
      (hAngle:∀β∈Ioc (0:ℝ) 1,recoveryBracket P.indices P.list.weight T
        (fun i t=>∫⁻x,ENNReal.ofReal (wedgeDensity (I k).dim (β*t) (I k).ρ (I k).A (P.sec10Psi i t) x (Y i t x))∂round (I k).dim)≤ENNReal.ofReal M),
      let n:=(I k).dim;let s:=r.s k
      let W m i t x:=∫v in shortDyadicFraction h m*t..h*t,
        fixedSpaceHeat n v (killingCurrent (weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t))) x
      (∀m:ℕ,recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
        (s*‖Y i t x‖^2*‖s⁻¹ • W m i t x‖^2)∂round n)≤ENNReal.ofReal H) →
      recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
        (s*‖bivector (Y i t x) (roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t) x)‖^2)∂round n)≤
        ENNReal.ofReal (2*(H+D*h^(49/100:ℝ)*M)):=by
  obtain ⟨D,hD,hNorm⟩:=actual_P31_wedge_normal_finite j hj c hc hK
  refine ⟨D,hD,?_⟩
  intro I B r p L Nmin J k T α hJ P hTU hSmall δ C hδ S φ hφ hφB Y hY hTan h hh M H hM hH hAngle n s W hTransport
  have hs:0<s:=r.scale_pos k
  have hA:0≤D*s*h^(49/100:ℝ)*M:=mul_nonneg (mul_nonneg (mul_nonneg hD hs.le) (Real.rpow_nonneg hh.1.le _)) hM
  have hW(m:ℕ):recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (‖Y i t x‖^2*‖W m i t x‖^2)∂round n)≤ENNReal.ofReal (s*H):=by
    have hT:=hTransport m
    have he:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (s*‖Y i t x‖^2*‖s⁻¹ • W m i t x‖^2)∂round n)=
      ENNReal.ofReal s⁻¹*recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (‖Y i t x‖^2*‖W m i t x‖^2)∂round n):=by
      rw [←phase_bracket_spatial_const_mul _ _ _ _ ENNReal.ofReal_ne_top]
      unfold recoveryBracket
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      apply lintegral_congr
      intro t
      apply lintegral_congr
      intro x
      rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
      congr 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le)]
      field_simp [hs.ne']
    rw [he] at hT
    have hT':=mul_le_mul' (le_refl (ENNReal.ofReal s)) hT
    rw [←mul_assoc,←ENNReal.ofReal_mul hs.le,mul_inv_cancel₀ hs.ne',ENNReal.ofReal_one,one_mul,
      ←ENNReal.ofReal_mul hs.le] at hT'
    exact hT'
  have hFin(m:ℕ):recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (‖bivector (Y i t x) (gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,
        heatApply (kernel n) v (fun z=>(I k).ρ z*ActualPhaseP18Data.phaseOscillating (P:=P) φ i t z) y) x)‖^2)∂round n)≤
        2*(ENNReal.ofReal (s*H)+ENNReal.ofReal (D*s*h^(49/100:ℝ)*M)):=by
    exact (phase_P31_finite_wedge_split S hφ Y hY hTan hh.1 m).trans
      (mul_le_mul' le_rfl (add_le_add (hW m) (hNorm I r p L Nmin hJ P hTU hSmall hφ.continuous.measurable hφB Y hY hTan hh hM hAngle m)))
  have hLim:=actual_phase_P31_wedge_limit hφ.continuous.measurable hφB hh.1 Y hY hFin
  rw [phase_P31_wedge_scale hφ.continuous.measurable hφB h Y]
  refine (mul_le_mul' le_rfl hLim).trans_eq ?_
  rw [←ENNReal.ofReal_add (mul_nonneg hs.le hH) hA,←ENNReal.ofReal_ofNat (n:=2),
    ←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
  congr 1
  field_simp [hs.ne']
  <;> ring
end YauGap.Recovery
