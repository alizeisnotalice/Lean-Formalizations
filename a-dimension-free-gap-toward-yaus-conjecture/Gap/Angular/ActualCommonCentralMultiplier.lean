module

public import Gap.Angular.ActualCommonPrimitiveCaccioppoli
public import Gap.Angular.CommonCentralScalarTrace

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Limit YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The same common-weight short-heat threshold ensures the point lies on
the unsaturated part of the moving scale throughout the central band. -/
theorem common_central_ceiling (hs : 0 < s) {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1) :
    C*s ≤ scaleCeiling s t/(2^52 : ℝ) := by
  have he : 1 ≤ Real.exp (1920000 : ℝ) := Real.one_le_exp (by norm_num)
  have hD : C*(2^52:ℝ)*t^48 ≤ 1 := by
    have hE : 0 ≤ C*(2^52:ℝ)*t^48 := by positivity
    calc
      _ = (C*(2^52:ℝ)*t^48)*1 := by ring
      _ ≤ (C*(2^52:ℝ)*t^48)*Real.exp 1920000 := mul_le_mul_of_nonneg_left he hE
      _ = C*Real.exp 1920000*(2^52:ℝ)*t^48 := by ring
      _ ≤ 1 := hsmall
  unfold scaleCeiling
  rw [div_div,le_div_iff₀ (by positivity : 0 < t^48*(2^52:ℝ))]
  calc
    _ = (C*(2^52:ℝ)*t^48)*s := by ring
    _ ≤ 1*s := mul_le_mul_of_nonneg_right hD hs.le
    _ = s := one_mul s

/-- Uniform volume multiplier for the gradient of the literal normalized
common primitive, with the fixed central band and the actual common source. -/
theorem actual_common_central_primitive_multiplier
    (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {c C t : ℝ} (hc : 0 < c) (hcC : c ≤ C) (ht : 0 < t) (htU : 2*t ≤ Q.U)
    (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1)
    {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηS : ∀ x ∉ centralBand c C s Q.scale t, η x = 0) :
    let D x := s⁻¹ • scalePrimitiveGradient Q.scale t x
    let K := (2+4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2)*(24*C*Real.exp 1935000)
    (∫ x,η x^2*‖D x‖^2 ∂round n) ≤ (8*C*K+408*C^2)*scalarFirstEnergy t η := by
  let D x := s⁻¹ • scalePrimitiveGradient Q.scale t x
  let K := (2+4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2)*(24*C*Real.exp 1935000)
  let E := scalarFirstEnergy t η
  have hC : 0 ≤ C := hc.le.trans hcC
  have hCen := common_central_ceiling hs ht hC hsmall
  have hηC (x : Amb n) (hx : C*s < Q.scale t x) : η x = 0 := hηS x fun hMem ↦ hx.not_ge hMem.2
  have hEst := actual_common_primitive_central_caccioppoli Q hs ht htU hC hCen hη hηC
  change _ ≤ (8*C/s)*(∫ x,Q.weight x*η x^2 ∂weighted ρ)+408*C^2*E at hEst
  have hTrace := actual_common_central_scalar_trace Q hs hc hcC ht htU hsmall hη hηS
  change _ ≤ K*s*E at hTrace
  change _ ≤ (8*C*K+408*C^2)*E
  refine hEst.trans ((add_le_add (mul_le_mul_of_nonneg_left hTrace (by positivity : 0 ≤ 8*C/s))
    (le_refl (408*C^2*E))).trans_eq ?_)
  field_simp [hs.ne']

end YauGap.Geometry
