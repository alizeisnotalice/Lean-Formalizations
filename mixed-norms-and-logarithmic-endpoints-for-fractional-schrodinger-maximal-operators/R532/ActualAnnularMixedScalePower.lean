module
public import R532.ActualAnnularMixedPair

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section

theorem mixed_parabolic_power (S R m F p A:ℝ)(hS:0<S)(hR:0≤R)(hm:0≤m)(hF:0≤F):
    S^2*(m/S^2)^A*(R/S^2)^(1/2-1/p)*(F/S)^(1/p)=
      S^(1+1/p-2*A)*m^A*R^(1/2-1/p)*F^(1/p):=by
  rw[Real.div_rpow hm (sq_nonneg _),Real.div_rpow hR (sq_nonneg _),Real.div_rpow hF hS.le,
    ←Real.rpow_natCast_mul hS.le,←Real.rpow_natCast_mul hS.le]
  norm_num only [Nat.cast_ofNat]
  simp only [div_eq_mul_inv]
  simp_rw[←Real.rpow_neg hS.le]
  have H:S^2*S^(-(2*A))*S^(-(2*(1/2-1/p)))*S^(-(1/p))=S^(1+1/p-2*A):=by
    rw[←Real.rpow_two S,←Real.rpow_add hS,←Real.rpow_add hS,←Real.rpow_add hS]
    congr 1;ring
  simp only [one_div] at H ⊢
  simp only [one_mul] at H ⊢
  linear_combination H*m^A*R^((2:ℝ)⁻¹-p⁻¹)*F^(p⁻¹)

theorem mixedScale_real_mass (E:Set ℝ)(hE:MeasurableSet E)(S:ℝ)(hS:0<S):
    volume.real (AnnularGraph.rescaledSet E S)=volume.real E/S^2:=by
  unfold Measure.real
  rw[AnnularGraph.rescaledSet_mass E hE S hS,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  ring

theorem mixedScale_finite (E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)(S:ℝ)(hS:0<S):
    volume (AnnularGraph.rescaledSet E S)≠⊤:=by
  rw[AnnularGraph.rescaledSet_mass E hE S hS]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVol

end
end R532
