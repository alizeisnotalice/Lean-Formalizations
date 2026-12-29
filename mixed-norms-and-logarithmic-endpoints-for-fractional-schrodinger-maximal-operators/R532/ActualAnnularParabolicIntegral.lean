module
public import R532.ActualAnnularParabolicEvolution

@[expose] public section
namespace R532.AnnularGraph
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal
noncomputable section
variable {E:Set ℝ}

theorem rescaledSet_integral (E:Set ℝ)(hE:MeasurableSet E)(S:ℝ)(hS:0<S)(F:ℝ→ℝ):
    ∫u in rescaledSet E S,F (S^2*u)=(S^2)⁻¹*(∫u in E,F u):=by
  rw[←integral_indicator (rescaledSet_measurable E hE S)]
  have he:(rescaledSet E S).indicator (fun u=>F (S^2*u))=fun u=>E.indicator F (S^2*u):=by
    funext u
    by_cases h:S^2*u∈E <;> simp [rescaledSet,h]
  rw[he,Measure.integral_comp_mul_left,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),smul_eq_mul,
    integral_indicator hE]

theorem parabolic_graph_integral (G:AnnularGraph E)(E0:Set ℝ)(hE0:MeasurableSet E0)
    (φ:ℝ→ℝ)(χ f:ℝ→ℂ)(ν S:ℝ)(hS:8≤S)(hν:|ν|≤2)
    (hComp:G.phaseCompatible φ)(hR:1≤G.R/S^2)(hχ:∀η∉Icc (-1:ℝ) 1,χ η=0):
    ∫u in rescaledSet E0 S,‖angularEvolution (scaledPhaseReal φ ν S) χ (parabolicInput f ν S)
      ((G.parabolicScale φ ν S hS hν hComp hR).planeMap u)‖=
    (S^2)⁻¹*(∫u in E0,‖angularEvolution φ (fun ξ=>χ (S*(ξ-ν))) f (G.planeMap u)‖):=by
  simp_rw[angularEvolution_parabolic_graph G φ χ f ν S hS hν hComp hR hχ]
  exact rescaledSet_integral E0 hE0 S (by linarith) (fun u=>‖angularEvolution φ (fun ξ=>χ (S*(ξ-ν))) f (G.planeMap u)‖)

/-- Original cubic induction scale identity: h=1/S, and source
norm to the power1/3 and R^{1/6} create the actual gain h^{2ε}. -/
theorem cubic_parabolic_power (S R m F ε:ℝ)(hS:0<S)(hR:0≤R)(hm:0≤m)(hF:0≤F)(hε:0≤ε):
    S^2 * (m/S^2)^(2/3+ε) * (R/S^2)^(1/6:ℝ) * (F/S)^(1/3:ℝ)=
      S^(-2*ε)*m^(2/3+ε)*R^(1/6:ℝ)*F^(1/3:ℝ):=by
  rw[Real.div_rpow hm (sq_nonneg _),Real.div_rpow hR (sq_nonneg _),Real.div_rpow hF hS.le,
    ←Real.rpow_natCast_mul hS.le,←Real.rpow_natCast_mul hS.le]
  norm_num only [Nat.cast_ofNat]
  simp only [div_eq_mul_inv]
  simp_rw[←Real.rpow_neg hS.le]
  have H:S^2*S^(-(2*(2/3+ε)))*S^(-(2*(1/6):ℝ))*S^(-(1/3:ℝ))=S^(-2*ε):=by
    rw[←Real.rpow_two S,←Real.rpow_add hS,←Real.rpow_add hS,←Real.rpow_add hS]
    congr 1;ring
  norm_num only at H ⊢
  linear_combination H*m^(2/3+ε)*R^(1/6:ℝ)*F^(1/3:ℝ)
end
end R532.AnnularGraph
