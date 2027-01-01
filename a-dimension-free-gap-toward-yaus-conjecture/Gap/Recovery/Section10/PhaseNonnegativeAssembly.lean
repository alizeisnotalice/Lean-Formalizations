module
public import Gap.Recovery.Section10.PhaseNonnegativeDyadic
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter Endpoint
open scoped ENNReal Topology
theorem phase_nonnegative_dyadic_assembly
    (P Q:ℕ→ℝ→ℕ→ℝ≥0∞){C exponent h:ℝ}(hC:0≤C)(hexp:0<exponent)(hh:0<h)
    {R:ℝ≥0∞}(hR:R≠⊤)
    (hStep:∀ j,∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,∀ᶠ k in atTop,P j δ k≤Q j δ k+P (j+1) δ k)
    (hAnn:∀ j,iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (Q j)≤ENNReal.ofReal (C*(dyadicHeatFraction h j)^exponent))
    (hRem:∀ j,iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (P j)≤R*ENNReal.ofReal ((dyadicHeatFraction h j)^exponent)):
    iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (P 0)≤ENNReal.ofReal ((C/(1-(1/2:ℝ)^exponent))*h^exponent):=by
  let q:=(1/2:ℝ)^exponent
  have hq:0≤q:=Real.rpow_nonneg (by norm_num) _
  have hqLt:q<1:=Real.rpow_lt_one (by norm_num) (by norm_num) hexp
  have hqLt':ENNReal.ofReal q<1:=by rw [←ENNReal.ofReal_one];exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hqLt
  have hCoef(j:ℕ):ENNReal.ofReal ((dyadicHeatFraction h j)^exponent)=
    ENNReal.ofReal (h^exponent)*(ENNReal.ofReal q)^j:=by
    rw [dyadicHeatFraction_rpow hh.le,ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _),ENNReal.ofReal_pow hq]
  have hA(j:ℕ):iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (Q j)≤ENNReal.ofReal (C*h^exponent)*(ENNReal.ofReal q)^j:=by
    refine (hAnn j).trans_eq ?_
    rw [ENNReal.ofReal_mul hC,hCoef,←mul_assoc,←ENNReal.ofReal_mul hC]
  have hB(j:ℕ):iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (P j)≤(R*ENNReal.ofReal (h^exponent))*(ENNReal.ofReal q)^j:=by
    exact (hRem j).trans_eq (by rw [hCoef,mul_assoc])
  have hBound:=phase_nonnegative_telescope _ P Q hqLt' (show R*ENNReal.ofReal (h^exponent)≠⊤ by finiteness) hStep hA hB
  rw [←ENNReal.ofReal_one,←ENNReal.ofReal_sub 1 hq,←ENNReal.ofReal_inv_of_pos (sub_pos.mpr hqLt),
    ←ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg hh.le _))] at hBound
  convert hBound using 1
  congr 1
  dsimp [q]
  rw [div_eq_mul_inv]
  ring
end YauGap.Recovery
