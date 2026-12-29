module
public import R532.ActualSPGreedyPhysicalList
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- Explicit integer parameter comparison for a real Frostman
exponent.  Effective slope resolution is enlarged if necessary,
using a controlled radius smaller than one. -/
theorem spEffectiveLayer_from_porosity (L:SPAmpLayer){s P J:ℕ}
    {δ v τ:ℝ}(hv:0<v)(hJ:0<J)(hτ:(J:ℝ)⁻¹≤ τ)
    (hScale:δ≤ v/(2:ℝ)^P)(hsP:s≤P)
    (hs:(2*L.m+6)*J+3≤ s)
    (hD:1≤ L.diameter)(hG:L.diameter*(2:ℝ)^s≤ L.separation):
    spAmpLayerGoodEffective δ v τ L:=by
  let r:ℝ:=5/(2:ℝ)^s
  have hr:0<r:=by dsimp[r];positivity
  have hs3:3≤ s:=by omega
  have hPow:5<(2:ℝ)^s:=by
    have H:(2:ℝ)^3≤(2:ℝ)^s:=pow_le_pow_right₀ (by norm_num) hs3
    norm_num at H
    linarith
  have hr1:r<1:=(div_lt_one (by positivity)).2 hPow
  have hDP:0<L.diameter:=by linarith
  have hSep:0<L.separation:=(show 0<L.diameter*(2:ℝ)^s by positivity).trans_le hG
  let D:ℝ:=(L.separation*r-1)/4
  have hRatio:4*D+1=L.separation*r:=by dsimp[D];ring
  have hDL:L.diameter≤D:=by
    have H:=mul_le_mul_of_nonneg_right hG hr.le
    have he:L.diameter*(2:ℝ)^s*r=5*L.diameter:=by dsimp[r];field_simp <;> ring
    rw [he] at H
    dsimp[D]
    linarith only [H,hD]
  have hR:(4*D+1)/L.separation=r:=by rw [hRatio,mul_div_cancel_left₀ _ hSep.ne']
  have hScale':δ≤ r*v:=by
    apply hScale.trans
    calc
      _=v*((2:ℝ)^P)⁻¹:=by rw [div_eq_mul_inv]
      _≤ v*((2:ℝ)^s)⁻¹:=mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).2 (pow_le_pow_right₀ (by norm_num) hsP)) hv.le
      _≤ r*v:=by dsimp[r];rw [div_eq_mul_inv];nlinarith only [show 0≤ v*((2:ℝ)^s)⁻¹ by positivity]
  let X:ℝ:=(2:ℝ)^(2*L.m+6)
  have hX:0<X:=by dsimp[X];positivity
  have hRJ:r≤(X^J)⁻¹:=by
    have hS:(2:ℝ)^((2*L.m+6)*J+3)≤(2:ℝ)^s:=pow_le_pow_right₀ (by norm_num) hs
    rw [pow_add,pow_mul] at hS
    change X^J*(2:ℝ)^3≤(2:ℝ)^s at hS
    norm_num at hS
    have H:5*X^J≤(2:ℝ)^s:=by nlinarith only [hS,show 0≤X^J by positivity]
    rw [←one_div]
    apply (le_div_iff₀ (show 0<X^J by positivity)).2
    dsimp[r]
    rw [div_mul_eq_mul_div]
    exact (div_le_one (by positivity)).2 H
  have hPowτ:r^τ≤X⁻¹:=by
    apply (Real.rpow_le_rpow_of_exponent_ge hr hr1.le hτ).trans
    have H:=Real.rpow_le_rpow hr.le hRJ (show 0≤(J:ℝ)⁻¹ by positivity)
    rw [Real.inv_rpow (by positivity),Real.pow_rpow_inv_natCast hX.le hJ.ne'] at H
    exact H
  have hM:X=64*(L.M:ℝ)^2:=by
    dsimp[X,SPAmpLayer.M]
    rw [pow_add,pow_mul']
    push_cast
    norm_num
    ring
  have hProb:(L.M:ℝ)^2*14*r^τ≤ 1/4:=by
    apply (mul_le_mul_of_nonneg_left hPowτ (by positivity)).trans
    rw [←div_eq_mul_inv,hM]
    have HPos:(0:ℝ)<L.M:=by exact_mod_cast L.M_pos
    have HM:0<(L.M:ℝ)^2:=by positivity
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [HM]
  refine ⟨D,by linarith,hDL,?_,?_,?_⟩
  · rw [hRatio];exact (mul_lt_mul_of_pos_left hr1 hSep).trans_eq (mul_one _)
  · rwa [hR]
  · rwa [hR]

end
end R532
