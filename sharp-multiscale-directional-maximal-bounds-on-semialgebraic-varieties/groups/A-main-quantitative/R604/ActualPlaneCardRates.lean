module
public import R604.ActualPlaneGridRates
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped ENNReal
noncomputable section
theorem actual_plane_card_rates (a b k N:ℕ) (hN:0<N) (hk:0<min k b) (h:k≤(a+1)*b)
    {p:ℝ} (hp:0<p) (hpK:p≤((min k b:ℕ):ℝ)+1):
    let j:=min k b
    let n:=a+(1+b)
    let Z:=actualPlaneSharpCarrier a b k h
    let e:=((j:ℝ)+1)/p-1
    let c:=lowerDimensionConstant n j p / (2:ℝ)^e
    let cw:=lowerDimensionConstant n j 1 / (2:ℝ)^j
    actualPlaneLowerFactor a*ENNReal.ofReal (c*(N:ℝ)^(e/j))≤worstSubsetNorm Z N (planeMaximal (a+1)) (ENNReal.ofReal p) ∧
    actualPlaneLowerFactor a*ENNReal.ofReal (cw*(N:ℝ))≤worstSubsetWeakOne Z N (planeMaximal (a+1)):=by
  intro j n Z e c cw
  obtain ⟨m,hm,hmN,hNm⟩:=exists_grid_below_card hN hk
  have hkR:0<(j:ℝ):=by exact_mod_cast hk
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have he:0≤e:=by
    dsimp [e]
    have H:1≤((j:ℝ)+1)/p:=(le_div_iff₀ hp).mpr (by rw [one_mul]; exact hpK)
    linarith
  have hE:0≤e/(j:ℝ):=div_nonneg he hkR.le
  have hNN:(N:ℝ)≤(2:ℝ)^j*(m:ℝ)^j:=by exact_mod_cast hNm
  have hPow:(N:ℝ)^(e/(j:ℝ))≤(2:ℝ)^e*(m:ℝ)^e:=by
    have H:=Real.rpow_le_rpow (by positivity:(0:ℝ)≤N) hNN hE
    rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul (by norm_num:(0:ℝ)≤2),
      ←Real.rpow_natCast_mul hmR.le] at H
    rw [show (j:ℝ)*(e/(j:ℝ))=e by field_simp] at H
    exact H
  have hc:0≤c:=by
    dsimp [c]
    exact div_nonneg (lowerDimensionConstant_pos ((by dsimp[n];omega:0<n)) hp).le (by positivity)
  have hcw:0≤cw:=by
    dsimp [cw]
    exact div_nonneg (lowerDimensionConstant_pos ((by dsimp[n];omega:0<n)) zero_lt_one).le (by positivity)
  have h1: c*(N:ℝ)^(e/j)≤lowerDimensionConstant n j p*(m:ℝ)^e:=by
    refine (mul_le_mul_of_nonneg_left hPow hc).trans_eq ?_
    dsimp [c]
    field_simp
  have h2:cw*(N:ℝ)≤lowerDimensionConstant n j 1*(m:ℝ)^j:=by
    refine (mul_le_mul_of_nonneg_left hNN hcw).trans_eq ?_
    dsimp [cw]
    field_simp
  have H:=actual_plane_grid_rates a b k m hm h hp
  exact ⟨(mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h1)).trans (H.1.trans (worstSubsetNorm_mono Z hmN _ _)),
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h2)).trans (H.2.trans (worstSubsetWeakOne_mono Z hmN _))⟩

end
end R604
