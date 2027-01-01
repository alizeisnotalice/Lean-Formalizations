module
public import Gap.Recovery.Section10.ActualPhaseP30MajorantEnergy
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
theorem phase_P30_theta_coeff {F V a d B:ℝ}
    (hF:F∈Icc (0:ℝ) 1)(hV:F^2≤V)(ha:|a|≤1)(hd:|d|≤B):
    ((a*risingCutoff (1/3) (2/3) F*d)^2/V)≤27*B^2*F:=by
  let χ:=risingCutoff (1/3) (2/3) F
  have hχ:χ∈Icc (0:ℝ) 1:=⟨risingCutoff_nonneg ..,risingCutoff_le_one ..⟩
  change ((a*χ*d)^2/V)≤_
  by_cases hsmall:F≤1/3
  · rw [show χ=0 from risingCutoff_zero (by norm_num) hsmall,mul_zero,zero_mul,zero_pow (by norm_num),zero_div]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) hF.1
  have hBig:1/3<F:=lt_of_not_ge hsmall
  have hC:1≤27*V*F:=by
    have h₁:=pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)/3) hBig.le 3
    have h₂:=mul_le_mul_of_nonneg_right hV hF.1
    nlinarith
  have hv:0<V:=lt_of_lt_of_le (sq_pos_of_pos (by linarith : 0<F)) hV
  have ha2:a^2≤1:=by rw [←sq_abs a];simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hd2:d^2≤B^2:=by rw [←sq_abs d];exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hχ2:χ^2≤1:=pow_le_one₀ hχ.1 hχ.2
  apply (div_le_iff₀ hv).mpr
  calc
    _=(a^2*χ^2)*d^2:=by ring
    _≤1*B^2:=mul_le_mul (by simpa only [one_mul] using mul_le_mul ha2 hχ2 (sq_nonneg χ) (show (0:ℝ)≤1 by norm_num)) hd2 (sq_nonneg d) (by norm_num)
    _≤27*B^2*F*V:=by
      have h:=mul_le_mul_of_nonneg_right hC (sq_nonneg B)
      nlinarith

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseSecondMarkerData
variable (S:ActualPhaseSecondMarkerData P δ C hδ)
def phaseThetaD (φ:ℝ→ℝ)(ℓ:ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  (φ (P.list.f i x)*risingCutoff (1/3) (2/3) (S.F i (t,x))*
    deriv (phaseUpperCutoff ℓ) (localizedMajorValue (r:=r) (p:=p) (k:=k) i x)) •
      localizedMajorGradient (r:=r) (p:=p) (k:=k) i x
set_option maxHeartbeats 1000000 in
theorem phaseThetaD_fisher_bound {φ:ℝ→ℝ}(hφ:∀v,|φ v|≤1){ℓ A:ℝ}(hA:∀m,|deriv (phaseUpperCutoff ℓ) m|≤A)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ):
    ∀ᵐ x∂weighted (I k).ρ,
      weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseThetaD φ ℓ i t) x≤
      27*A^2*((amplitudeLevel i)⁻¹)^2*
      S.F i (t,x)*
      ⟪(I k).A x (roundH2Gradient (recoverySelectedMajorant I r p k) x),
        roundH2Gradient (recoverySelectedMajorant I r p k) x⟫_ℝ:=by
  filter_upwards [(I k).pair.2.2.1.2.2.2.1] with x hAx
  let F:=S.F i (t,x);let V:=S.enlargedValue i t x
  let a:=φ (P.list.f i x)
  let d:=deriv (phaseUpperCutoff ℓ) (localizedMajorValue (r:=r) (p:=p) (k:=k) i x)
  let h:=a*risingCutoff (1/3) (2/3) F*d
  let g:Amb (I k).dim:=roundH2Gradient (recoverySelectedMajorant I r p k) x
  let E:=⟪(I k).A x g,g⟫_ℝ
  have hE:0≤E:=hAx.2.2.1 _
  have hF:F∈Icc (0:ℝ) 1:=(S.fields i hi).2.2.2.2.1 (t,x)
  have hV:F^2≤V:=by unfold V enlargedValue;rw [←P.phasePsiRoot_sq];exact le_add_of_nonneg_left (sq_nonneg _)
  have hScalar:=phase_P30_theta_coeff hF hV (hφ (P.list.f i x)) (hA (localizedMajorValue (r:=r) (p:=p) (k:=k) i x))
  change h^2/V≤27*A^2*F at hScalar
  unfold weakFisherDensity phaseThetaD
  change ⟪(I k).A x (h • ((amplitudeLevel i)⁻¹ • g)),h • ((amplitudeLevel i)⁻¹ • g)⟫_ℝ/V≤_
  rw [smul_smul,map_smul,real_inner_smul_left,real_inner_smul_right]
  change h*((amplitudeLevel i)⁻¹)*(h*((amplitudeLevel i)⁻¹)*E)/V≤_
  have hEq:h*((amplitudeLevel i)⁻¹)*(h*((amplitudeLevel i)⁻¹)*E)/V=(h^2/V)*((amplitudeLevel i)⁻¹)^2*E:=by ring
  rw [hEq]
  have hb:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScalar (sq_nonneg ((amplitudeLevel i)⁻¹))) hE
  exact hb.trans_eq (by dsimp [F,E,g];ring)
end ActualPhaseSecondMarkerData
end YauGap.Recovery
