module

public import Gap.Recovery.AnnulusRootApproximation

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem round_primitive_density_upper (hn : 0 < n) {ρ : Amb n → ℝ} (D : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {l : ℝ} (hl : 0 ≤ l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Endpoint.roundHeatPrimitive n l ρ x ≤ l*D.upper := by
  have hh := round_heat_primitive_mono hn hl hρ continuous_const D.le_upper hx
  have hC : Endpoint.roundHeatPrimitive n l (fun _ => D.upper) x = l*D.upper := by
    let X : RoundSupport n := ⟨x,hx⟩
    exact (roundHeatPrimitiveMap_apply_restrict hn hl continuous_const X).symm.trans (by
      have he := congrArg (fun z : C(RoundSupport n,ℝ) => z X) (roundHeatPrimitiveMap_const hn hl D.upper)
      exact he)
  rwa [hC] at hh

theorem round_primitive_heat_padded (hn : 0 < n) {ρ : Amb n → ℝ} (D : RoundDensityBounds ρ)
    (hρ : ContDiff ℝ ∞ ρ) {l t M B ε : ℝ} (hl : 0 ≤ l) (ht : 0 < t) (hM : 0 ≤ M)
    (hε : 0 ≤ ε) {v : Amb n → ℝ} (hv : MemLp (ρ*v) 2 (round n))
    (hvB : ∀ᵐ x ∂round n, |ρ x*v x| ≤ M)
    (hvJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*v) x ≤ B)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Endpoint.roundHeatPrimitive n l (ρ*(fun y => regularizedCharge D t v y+ε)) x ≤
      B+ε*(l*D.upper) := by
  let f := regularizedCharge D t v
  have hF : ContDiff ℝ ∞ f := regularizedCharge_smooth hn D hρ ht (hv.integrable (by norm_num))
  have he : ρ*(fun y => f y+ε) = (ρ*f)+ε • ρ := by
    funext z
    change ρ z*(f z+ε) = ρ z*f z+ε*ρ z
    ring
  change Endpoint.roundHeatPrimitive n l (ρ*(fun y => f y+ε)) x ≤ _
  have hProd : Continuous (ρ*f) := hρ.continuous.mul hF.continuous
  have hShift : Continuous (ε • ρ) := hρ.continuous.const_smul ε
  rw [he,round_heat_primitive_add hn hl hProd hShift hx,
    round_heat_primitive_smul]
  exact add_le_add (regularizedCharge_primitive hn D hρ hl ht hM hv hvB hvJ hx)
    (mul_le_mul_of_nonneg_left (round_primitive_density_upper hn D hρ.continuous hl hx) hε)

end YauGap.Recovery
