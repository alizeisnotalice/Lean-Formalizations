module
public import Gap.Recovery.Section10.ActualPhaseP30ThetaTail
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
theorem phase_P30_chi_coeff {F V a m ℓ D:ℝ}
    (hF:F∈Icc (0:ℝ) 1)(hV:F^2≤V)(ha:|a|≤1)
    (hD:∀y,|deriv (risingCutoff (1/3) (2/3)) y|≤D):
    ((a*(1-phaseUpperCutoff ℓ m)*deriv (risingCutoff (1/3) (2/3)) F)^2/V)≤9*D^2:=by
  let θ:=phaseUpperCutoff ℓ m
  let d:=deriv (risingCutoff (1/3) (2/3)) F
  have hθ:=phaseUpperCutoff_bound ℓ m
  change ((a*(1-θ)*d)^2/V)≤_
  by_cases hsmall:F<1/3
  · have hConst:risingCutoff (1/3) (2/3)=ᶠ[𝓝 F] fun _=>(0:ℝ):=
      (show ∀ᶠ x in 𝓝 F,x∈Iio (1/3) from Iio_mem_nhds hsmall).mono fun y hy=>risingCutoff_zero (by norm_num) hy.le
    have hd:d=0:=by unfold d;rw [hConst.deriv_eq,deriv_const]
    rw [hd,mul_zero,zero_pow (by norm_num),zero_div]
    positivity
  have hBig:1/3≤F:=le_of_not_gt hsmall
  have hC:1≤9*V:=by
    have h:=pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)/3) hBig 2
    nlinarith
  have hv:0<V:=by linarith
  have ha2:a^2≤1:=by rw [←sq_abs a];simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hd2:d^2≤D^2:=by rw [←sq_abs d];exact pow_le_pow_left₀ (abs_nonneg _) (hD F) 2
  have ht2:(1-θ)^2≤1:=pow_le_one₀ (sub_nonneg.mpr hθ.2) (by linarith [hθ.1])
  apply (div_le_iff₀ hv).mpr
  calc
    _=(a^2*(1-θ)^2)*d^2:=by ring
    _≤1*D^2:=mul_le_mul (by simpa only [one_mul] using mul_le_mul ha2 ht2 (sq_nonneg _) (show (0:ℝ)≤1 by norm_num)) hd2 (sq_nonneg d) (by norm_num)
    _≤9*D^2*V:=by
      have h:=mul_le_mul_of_nonneg_right hC (sq_nonneg D)
      nlinarith

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseSecondMarkerData
variable (S:ActualPhaseSecondMarkerData P δ C hδ)
def phaseChiD (φ:ℝ→ℝ)(ℓ:ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  (φ (P.list.f i x)*(1-phaseUpperCutoff ℓ (localizedMajorValue (r:=r) (p:=p) (k:=k) i x))*
    deriv (risingCutoff (1/3) (2/3)) (S.F i (t,x))) • S.G i (t,x)
set_option maxHeartbeats 1000000 in
theorem phaseChiD_fisher_bound {φ:ℝ→ℝ}(hφ:∀v,|φ v|≤1){ℓ D:ℝ}
    (hD:∀y,|deriv (risingCutoff (1/3) (2/3)) y|≤D)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ):
    ∀ᵐ x∂weighted (I k).ρ,
      weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseChiD φ ℓ i t) x≤
      9*D^2*⟪(I k).A x (S.G i (t,x)),S.G i (t,x)⟫_ℝ:=by
  filter_upwards [(I k).pair.2.2.1.2.2.2.1] with x hAx
  let F:=S.F i (t,x);let V:=S.enlargedValue i t x
  let a:=φ (P.list.f i x)
  let m:=localizedMajorValue (r:=r) (p:=p) (k:=k) i x
  let h:=a*(1-phaseUpperCutoff ℓ m)*deriv (risingCutoff (1/3) (2/3)) F
  let g:=S.G i (t,x)
  let E:=⟪(I k).A x g,g⟫_ℝ
  have hE:0≤E:=hAx.2.2.1 _
  have hF:F∈Icc (0:ℝ) 1:=(S.fields i hi).2.2.2.2.1 (t,x)
  have hV:F^2≤V:=by unfold V enlargedValue;rw [←P.phasePsiRoot_sq];exact le_add_of_nonneg_left (sq_nonneg _)
  have hs:=phase_P30_chi_coeff (ℓ:=ℓ) (m:=m) hF hV (hφ (P.list.f i x)) hD
  change h^2/V≤9*D^2 at hs
  unfold weakFisherDensity phaseChiD
  change ⟪(I k).A x (h • g),h • g⟫_ℝ/V≤_
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  change h*(h*E)/V≤_
  rw [show h*(h*E)/V=(h^2/V)*E by ring]
  exact mul_le_mul_of_nonneg_right hs hE
end ActualPhaseSecondMarkerData
end YauGap.Recovery
