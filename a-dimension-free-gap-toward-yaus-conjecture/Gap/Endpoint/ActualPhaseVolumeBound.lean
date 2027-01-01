module

public import Gap.Endpoint.PrimitiveGraphWeakDual
public import Gap.Core.Components.M16

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Components
open scoped ENNReal InnerProductSpace ContDiff

/-- Local scalar component of the first estimate in (P:29).
It applies to the actual common weight and the true weak phase
source, and supplies the shifted graph equation of the same
physical heat primitive. -/
theorem actual_phase_volume_bound {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
    (S : CommonPhysicalSources hn p h s ι) {c C T t r : ℝ}
    (B : Transport.Range S c C T) (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1)
    {g : Amb n → ℝ} (hg : Source S c C t g) (h₂ : MemLp (ρ*g) 2 (round n)) :
    let L := h₂.toLp (ρ*g)
    let hl := mul_pos hr.1 ht.1
    ∃ u : RoundDomain n,
      roundH2Value u = s⁻¹ • roundHeatL2Primitive hn hl.le L ∧
      roundH2D n u = s⁻¹ • (L-roundHeatL2At hn (r*t) L) ∧
      s*‖roundH2Gradient u‖^2 ≤ 4*traceConstant C*r^(49/100 : ℝ)*cost S g := by
  let L := h₂.toLp (ρ*g)
  let hl := mul_pos hr.1 ht.1
  let D := traceConstant C*s*r^(49/100 : ℝ)*cost S g
  have hD : 0 ≤ D := mul_nonneg
    (mul_nonneg (mul_nonneg (traceConstant_nonneg (B.hc.le.trans B.hcc)) B.hs.le)
      (Real.rpow_nonneg hr.1.le _)) (cost_nonneg S B.hs.le g)
  have hEq : (L : Amb n → ℝ) =ᵐ[round n] ρ*g := h₂.coeFn_toLp
  have hDual : DualBound (r*t) L (Real.sqrt D) := by
    intro Y hY
    have hh := M16 B ht hr hg Y hY
    have he : (∫ x, L x*Y x ∂round n) = ∫ x, (ρ*g) x*Y x ∂round n :=
      integral_congr_ae (hEq.mono fun x hx => congrArg (· * Y x) hx)
    rw [he]
    exact hh
  obtain ⟨v,hV,hD',hG⟩ := weak_scalar_round_primitive_energy hn hl L hDual
  refine ⟨s⁻¹ • v,?_,?_,?_⟩
  · rw [map_smul,hV]
  · rw [map_smul,hD']
  · rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    have hG' : ‖roundH2Gradient v‖^2 ≤ 4*D :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ (r*t)⁻¹*‖roundH2Value v‖^2)).trans
        (by simpa only [Real.sq_sqrt hD] using hG)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG' (sq_nonneg (s⁻¹))) B.hs.le).trans_eq
    unfold D
    field_simp [B.hs.ne']

end YauGap.Endpoint
